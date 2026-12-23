import EvenExcess2.Graph.Rotation

/-!
# G3/G4 infrastructure: the cycles of a permutation

For a permutation `π` of a finite type `V`:

* `cycLen π u` : the length of the `π`-cycle through `u` (`Function.minimalPeriod`).
* `zpow_apply_eq_zpow_apply_iff` : `(π ^ i) u = (π ^ j) u ↔ (cycLen π u : ℤ) ∣ j - i`.
* `Cyc π` : the set of cycles (quotient by `SameCycle`), with `Cyc.len`.
* `sum_eq_sum_cyc` : `∑ u, g u = ∑ Z, ∑ j ∈ range Z.len, g ((π ^ j) Z.out)`.
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)

/-- Length of the `π`-cycle through `u`. -/
noncomputable def cycLen (u : V) : ℕ := Function.minimalPeriod π u

lemma isPeriodicPt_orderOf (u : V) : Function.IsPeriodicPt π (orderOf π) u := by
  show π^[orderOf π] u = u
  rw [Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one, Equiv.Perm.one_apply]

lemma cycLen_pos (u : V) : 0 < cycLen π u :=
  (isPeriodicPt_orderOf π u).minimalPeriod_pos (orderOf_pos π)

lemma cycLen_dvd_orderOf (u : V) : cycLen π u ∣ orderOf π :=
  (isPeriodicPt_orderOf π u).minimalPeriod_dvd

lemma cycLen_dvd_of_pow_eq_one {N : ℕ} (hN : π ^ N = 1) (u : V) : cycLen π u ∣ N :=
  (cycLen_dvd_orderOf π u).trans (orderOf_dvd_of_pow_eq_one hN)

lemma pow_apply_eq_self_iff (u : V) (n : ℕ) : (π ^ n) u = u ↔ cycLen π u ∣ n := by
  rw [cycLen, ← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt,
    Function.IsFixedPt, Equiv.Perm.iterate_eq_pow]

lemma zpow_apply_eq_self_iff (u : V) (n : ℤ) : (π ^ n) u = u ↔ (cycLen π u : ℤ) ∣ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, pow_apply_eq_self_iff, Int.natCast_dvd_natCast]
  · rw [zpow_neg, zpow_natCast, Int.dvd_neg, Int.natCast_dvd_natCast, ← pow_apply_eq_self_iff,
      Equiv.Perm.inv_eq_iff_eq, eq_comm]

lemma zpow_apply_eq_zpow_apply_iff (u : V) (i j : ℤ) :
    (π ^ i) u = (π ^ j) u ↔ (cycLen π u : ℤ) ∣ j - i := by
  rw [← zpow_apply_eq_self_iff]
  have h : (π ^ (j - i)) u = u ↔ (π ^ i) ((π ^ (j - i)) u) = (π ^ i) u :=
    (Equiv.injective _).eq_iff.symm
  rw [h, ← Equiv.Perm.mul_apply, ← zpow_add, show i + (j - i) = j by ring, eq_comm]

lemma zpow_add_cycLen (u : V) (i : ℤ) : (π ^ (i + cycLen π u)) u = (π ^ i) u := by
  rw [zpow_apply_eq_zpow_apply_iff]
  simp

lemma zpow_apply_eq_of_modEq (u : V) {i j : ℤ} (h : i ≡ j [ZMOD cycLen π u]) :
    (π ^ i) u = (π ^ j) u :=
  (zpow_apply_eq_zpow_apply_iff π u i j).mpr (Int.ModEq.dvd h)

lemma cycLen_zpow_apply (u : V) (n : ℤ) : cycLen π ((π ^ n) u) = cycLen π u := by
  have key : ∀ (x : V) (m : ℤ), cycLen π x ∣ cycLen π ((π ^ m) x) := by
    intro x m
    have h1 : (π ^ (cycLen π ((π ^ m) x) : ℤ)) ((π ^ m) x) = (π ^ m) x := by
      rw [zpow_apply_eq_self_iff]
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add, Equiv.Perm.mul_apply,
      (Equiv.injective _).eq_iff, zpow_apply_eq_self_iff] at h1
    exact_mod_cast h1
  apply Nat.dvd_antisymm _ (key u n)
  have := key ((π ^ n) u) (-n)
  rwa [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
    Equiv.Perm.one_apply] at this

lemma cycLen_pow_apply (u : V) (n : ℕ) : cycLen π ((π ^ n) u) = cycLen π u := by
  rw [← zpow_natCast, cycLen_zpow_apply]

lemma pow_apply_injOn (u : V) {i j : ℕ} (hi : i < cycLen π u) (hj : j < cycLen π u)
    (h : (π ^ i) u = (π ^ j) u) : i = j := by
  have := Function.iterate_injOn_Iio_minimalPeriod (f := π) (x := u) hi hj
  simp only [Equiv.Perm.iterate_eq_pow] at this
  exact this h

/-- An orbit of a permutation without fixed points or 2-cycles has length at least 3. -/
lemma three_le_cycLen (h1 : ∀ u, π u ≠ u) (h2 : ∀ u, π (π u) ≠ u) (u : V) : 3 ≤ cycLen π u := by
  have hpos := cycLen_pos π u
  by_contra h
  interval_cases hl : cycLen π u
  · apply h1 u
    have := (pow_apply_eq_self_iff π u 1).mpr (by rw [hl])
    simpa using this
  · apply h2 u
    have := (pow_apply_eq_self_iff π u 2).mpr (by rw [hl])
    simpa [pow_two] using this

/-! ### Cycles -/

/-- The cycles of `π`. -/
abbrev Cyc := Quotient (Equiv.Perm.SameCycle.setoid π)

noncomputable instance : Fintype (Cyc π) := Fintype.ofFinite _

/-- Length of a cycle. -/
noncomputable def Cyc.len (Z : Cyc π) : ℕ := cycLen π Z.out

lemma sameCycle_iff_exists_pow (z u : V) :
    π.SameCycle z u ↔ ∃ j < cycLen π z, (π ^ j) z = u := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    refine ⟨i % cycLen π z, Nat.mod_lt _ (cycLen_pos π z), ?_⟩
    rw [← hi, ← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_mod_minimalPeriod_eq
  · rintro ⟨j, -, rfl⟩
    exact ⟨j, by rw [zpow_natCast]⟩

/-- Summing over the vertices is summing over the cycles, and along each cycle. -/
lemma sum_eq_sum_cyc {M : Type*} [AddCommMonoid M] (g : V → M) :
    ∑ u, g u = ∑ Z : Cyc π, ∑ j ∈ range (Z.len π), g ((π ^ j) Z.out) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun u => (⟦u⟧ : Cyc π)) g]
  refine Finset.sum_congr rfl fun Z _ => ?_
  symm
  refine Finset.sum_nbij (fun j => (π ^ j) Z.out) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' : j < cycLen π Z.out := Finset.mem_range.mp hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_rhs => rw [← Quotient.out_eq Z]
    apply Quotient.sound
    exact ((sameCycle_iff_exists_pow π _ _).mpr ⟨j, hj', rfl⟩).symm
  · intro i hi j hj h
    exact pow_apply_injOn π Z.out (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu
    have hs : π.SameCycle Z.out u := by
      have : (⟦Z.out⟧ : Cyc π) = ⟦u⟧ := by rw [Quotient.out_eq, hu]
      exact Quotient.exact this
    obtain ⟨j, hj, rfl⟩ := (sameCycle_iff_exists_pow π _ _).mp hs
    exact ⟨j, by simpa [Cyc.len] using hj, rfl⟩
  · intro _ _
    rfl

/-- Version for a function that is constant along cycles. -/
lemma sum_eq_sum_cyc_of_invariant {M : Type*} [AddCommMonoid M] (g : V → M)
    (hg : ∀ u, g (π u) = g u) :
    ∑ u, g u = ∑ Z : Cyc π, Z.len π • g Z.out := by
  rw [sum_eq_sum_cyc π g]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have : ∀ j : ℕ, g ((π ^ j) Z.out) = g Z.out := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, hg, ih]
  simp [this]

end EvenExcess2
