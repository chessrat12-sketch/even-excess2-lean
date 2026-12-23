import EvenExcess2.Graph.Cycles

/-!
# G4: Harper's Lemma 5.1 (rotation classes of an excess cycle)

Fix an orientation `π` of the excess graph and a vertex `z₀`; put `z i = (π ^ i) z₀` (`i : ℤ`),
`ℓ = cycLen π z₀`, `f i j = [z i ~ z j]`.

* `pZ r = #{i < ℓ : z i ~ z (i + r)}`.
* `IsRot r` : `∀ i, z i ~ z (i + r)` (a rotation class); `rotSet` : the rotation classes in
  `range ℓ` (this is the canonical `S_Z`).

Main results:
* `harper51_a` : for every `μ : ℂ` with `μ ^ ℓ = 1`, `μ ^ 2 ≠ 1`:
  `∑_{r<ℓ} pZ r μ^r = ℓ ∑_{r ∈ rotSet} μ^r`
  (this is (a) for `μ = ω^t`, `2t ≠ 0`).
* `harper51_b` : `0 ∉ rotSet`, `1 ∉ rotSet`, `ℓ - 1 ∉ rotSet`, `r ∈ rotSet → ℓ - r ∈ rotSet`,
  `(rotSet).card ≤ 2`.

Proof of (a) (simpler than Harper's Fourier argument): the identity `AX = XA` says that
`c(i) = f(i+1,i+1+r) - f(i,i+r+2)` does not depend on `i`. As `f` is `{0,1}`-valued, either the
diagonals `r` and `r+2` are shifts of each other, or one is all ones and the other all zeros.
In all cases `φ(r) = pZ r - ℓ [IsRot r]` satisfies `φ(r+2) = φ(r)`, and then
`∑ φ(r) μ^r = μ² ∑ φ(r) μ^r`, so the sum vanishes when `μ² ≠ 1`.
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

open Finset SimpleGraph

/-- Shifting the summation index of an `ℓ`-periodic function on `ℤ`. -/
lemma sum_range_shift_one {M : Type*} [AddCommGroup M] {ℓ : ℕ} (F : ℤ → M)
    (hF : ∀ i, F (i + ℓ) = F i) :
    ∑ i ∈ range ℓ, F ((i : ℤ) + 1) = ∑ i ∈ range ℓ, F i := by
  have h1 := Finset.sum_range_succ' (fun i : ℕ => F i) ℓ
  have h2 := Finset.sum_range_succ (fun i : ℕ => F i) ℓ
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h1 h2
  have h3 : F (ℓ : ℤ) = F 0 := by simpa using hF 0
  rw [h1, h3] at h2
  exact add_right_cancel h2

lemma sum_range_shift {M : Type*} [AddCommGroup M] {ℓ : ℕ} (F : ℤ → M)
    (hF : ∀ i, F (i + ℓ) = F i) (n : ℕ) :
    ∑ i ∈ range ℓ, F ((i : ℤ) + n) = ∑ i ∈ range ℓ, F i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := sum_range_shift_one (fun i => F (i + n)) (fun i => by
      rw [add_right_comm, hF])
    rw [← ih, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    push_cast
    ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (π : Equiv.Perm V)

/-- `r` is a rotation class at `z₀`: `z i ~ z (i + r)` for all `i`. -/
def IsRot (z₀ : V) (r : ℤ) : Prop := ∀ i : ℤ, G.Adj ((π ^ i) z₀) ((π ^ (i + r)) z₀)

noncomputable instance (z₀ : V) : DecidablePred (IsRot G π z₀) := Classical.decPred _

/-- The canonical rotation set `S_Z ⊆ {0, …, ℓ-1}`. -/
noncomputable def rotSet (z₀ : V) : Finset ℕ :=
  (range (cycLen π z₀)).filter fun r => IsRot G π z₀ r

/-- `p_Z(r) = #{i < ℓ : z i ~ z (i + r)}`. -/
noncomputable def pZ (z₀ : V) (r : ℤ) : ℕ :=
  ((range (cycLen π z₀)).filter fun i : ℕ => G.Adj ((π ^ (i : ℤ)) z₀) ((π ^ ((i : ℤ) + r)) z₀)).card

/-- `φ(r) = p_Z(r) - ℓ [r is a rotation class]`. -/
noncomputable def phiZ (z₀ : V) (r : ℤ) : ℤ :=
  (pZ G π z₀ r : ℤ) - (cycLen π z₀ : ℤ) * (if IsRot G π z₀ r then 1 else 0)

/-- The `{0,1}` function `f(i,j)`. -/
def fA (z₀ : V) (i j : ℤ) : ℤ := if G.Adj ((π ^ i) z₀) ((π ^ j) z₀) then 1 else 0

lemma fA_cases (z₀ : V) (i j : ℤ) : fA G π z₀ i j = 0 ∨ fA G π z₀ i j = 1 := by
  unfold fA; split_ifs <;> simp

lemma fA_eq_one (z₀ : V) (i j : ℤ) : fA G π z₀ i j = 1 ↔ G.Adj ((π ^ i) z₀) ((π ^ j) z₀) := by
  unfold fA; split_ifs with h <;> simp [h]

lemma fA_periodic (z₀ : V) (i j : ℤ) :
    fA G π z₀ (i + cycLen π z₀) (j + cycLen π z₀) = fA G π z₀ i j := by
  simp only [fA, zpow_add_cycLen]

lemma pZ_eq_sum (z₀ : V) (r : ℤ) :
    (pZ G π z₀ r : ℤ) = ∑ i ∈ range (cycLen π z₀), fA G π z₀ i (i + r) := by
  rw [pZ, Finset.natCast_card_filter]
  rfl

variable {G π}

lemma isRot_add_cycLen (z₀ : V) (r : ℤ) :
    IsRot G π z₀ (r + cycLen π z₀) ↔ IsRot G π z₀ r := by
  simp only [IsRot, ← add_assoc, zpow_add_cycLen]

lemma pZ_add_cycLen (z₀ : V) (r : ℤ) : pZ G π z₀ (r + cycLen π z₀) = pZ G π z₀ r := by
  simp only [pZ, ← add_assoc, zpow_add_cycLen]

lemma phiZ_add_cycLen (z₀ : V) (r : ℤ) : phiZ G π z₀ (r + cycLen π z₀) = phiZ G π z₀ r := by
  simp only [phiZ, pZ_add_cycLen, isRot_add_cycLen]

section Recurrence

variable {k : ℕ} (hG : GirthFive G) (hreg : G.IsRegularOfDegree k)
  (hπ : IsOrientation (exGraph G) π) (z₀ : V)
include hG hreg hπ

lemma fA_rec (i j : ℤ) :
    fA G π z₀ (i - 1) j + fA G π z₀ (i + 1) j = fA G π z₀ i (j - 1) + fA G π z₀ i (j + 1) := by
  have := rotation_identity_orbit (α := ℤ) G hG hreg hπ z₀ i j
  simpa only [fA, adjMatrix_apply] using this

/-- On the diagonal `r`, `f(i+1,i+1+r) - f(i,i+r+2)` does not depend on `i`. -/
lemma fA_diag_const (r i : ℤ) :
    fA G π z₀ (i + 1) (i + 1 + r) - fA G π z₀ i (i + r + 2) =
      fA G π z₀ (0 + 1) (0 + 1 + r) - fA G π z₀ 0 (0 + r + 2) := by
  have hstep : ∀ i : ℤ, fA G π z₀ (i + 1 + 1) (i + 1 + 1 + r) - fA G π z₀ (i + 1) (i + 1 + r + 2) =
      fA G π z₀ (i + 1) (i + 1 + r) - fA G π z₀ i (i + r + 2) := by
    intro i
    have h := fA_rec hG hreg hπ z₀ (i + 1) (i + r + 2)
    rw [show i + 1 - 1 = i by ring, show i + r + 2 - 1 = i + 1 + r by ring,
      show i + r + 2 + 1 = i + 1 + r + 2 by ring] at h
    rw [show i + 1 + 1 + r = i + r + 2 by ring]
    linarith
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [hstep, ih]
  | pred n ih =>
    have h := hstep (-(n : ℤ) - 1)
    simp only [show (-(n : ℤ) - 1 + 1) = -n by ring] at h ⊢
    linarith

/-- The function `φ(r) = pZ r - ℓ [IsRot r]` is 2-periodic. -/
lemma phiZ_add_two (r : ℤ) : phiZ G π z₀ (r + 2) = phiZ G π z₀ r := by
  unfold phiZ
  have hc := fA_diag_const hG hreg hπ z₀ r
  simp only [zero_add] at hc
  have hrot : ∀ s : ℤ, IsRot G π z₀ s ↔ ∀ i, fA G π z₀ i (i + s) = 1 := by
    intro s
    simp only [IsRot, fA_eq_one]
  have hrot' : ∀ s : ℤ, IsRot G π z₀ s ↔ ∀ i, fA G π z₀ (i + 1) (i + 1 + s) = 1 := by
    intro s
    rw [hrot]
    constructor
    · intro h i; exact h (i + 1)
    · intro h i; simpa using h (i - 1)
  have hsum_r : (pZ G π z₀ r : ℤ) =
      ∑ i ∈ range (cycLen π z₀), fA G π z₀ ((i : ℤ) + 1) ((i : ℤ) + 1 + r) := by
    rw [pZ_eq_sum]
    exact (sum_range_shift_one (fun i => fA G π z₀ i (i + r))
      (fun i => by rw [add_right_comm, fA_periodic])).symm
  have hsum_r2 : (pZ G π z₀ (r + 2) : ℤ) =
      ∑ i ∈ range (cycLen π z₀), fA G π z₀ i (i + r + 2) := by
    rw [pZ_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_assoc]
  have hshift : ∀ (he : ∀ i : ℤ, fA G π z₀ (i + 1) (i + 1 + r) = fA G π z₀ i (i + r + 2)),
      (pZ G π z₀ (r + 2) : ℤ) - (cycLen π z₀ : ℤ) * (if IsRot G π z₀ (r + 2) then 1 else 0) =
      (pZ G π z₀ r : ℤ) - (cycLen π z₀ : ℤ) * (if IsRot G π z₀ r then 1 else 0) := by
    intro he
    have hiff : IsRot G π z₀ (r + 2) ↔ IsRot G π z₀ r := by
      rw [hrot (r + 2), hrot' r]
      refine forall_congr' fun i => ?_
      rw [he i, add_assoc]
    simp only [hiff]
    rw [hsum_r, hsum_r2]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (he i).symm
  rcases fA_cases G π z₀ 1 (1 + r) with h1 | h1 <;>
    rcases fA_cases G π z₀ 0 (r + 2) with h2 | h2
  · exact hshift fun i => by have := hc i; rw [h1, h2] at this; linarith
  · -- c = -1 : diagonal r is zero, diagonal r+2 is one
    have hz : ∀ i : ℤ, fA G π z₀ (i + 1) (i + 1 + r) = 0 ∧ fA G π z₀ i (i + r + 2) = 1 := by
      intro i
      have := hc i
      rw [h1, h2] at this
      rcases fA_cases G π z₀ (i + 1) (i + 1 + r) with h3 | h3 <;>
        rcases fA_cases G π z₀ i (i + r + 2) with h4 | h4 <;> simp_all
    have hR2 : IsRot G π z₀ (r + 2) := by
      rw [hrot]; intro i; rw [← add_assoc]; exact (hz i).2
    have hR : ¬ IsRot G π z₀ r := by
      rw [hrot']; intro h; have := (hz 0).1; rw [h 0] at this; exact one_ne_zero this
    rw [if_pos hR2, if_neg hR, hsum_r, hsum_r2]
    simp only [fun i => (hz i).1, fun i => (hz i).2, Finset.sum_const, Finset.card_range]
    simp
  · -- c = 1 : diagonal r is one, diagonal r+2 is zero
    have hz : ∀ i : ℤ, fA G π z₀ (i + 1) (i + 1 + r) = 1 ∧ fA G π z₀ i (i + r + 2) = 0 := by
      intro i
      have := hc i
      rw [h1, h2] at this
      rcases fA_cases G π z₀ (i + 1) (i + 1 + r) with h3 | h3 <;>
        rcases fA_cases G π z₀ i (i + r + 2) with h4 | h4 <;> simp_all
    have hR : IsRot G π z₀ r := by
      rw [hrot']; intro i; exact (hz i).1
    have hR2 : ¬ IsRot G π z₀ (r + 2) := by
      rw [hrot]; intro h; have := (hz 0).2; rw [add_assoc, h 0] at this
      exact one_ne_zero this
    rw [if_pos hR, if_neg hR2, hsum_r, hsum_r2]
    simp only [fun i => (hz i).1, fun i => (hz i).2, Finset.sum_const, Finset.card_range]
    simp
  · exact hshift fun i => by have := hc i; rw [h1, h2] at this; linarith

/-- **Harper, Lemma 5.1 (a).** For `μ ^ ℓ = 1`, `μ ^ 2 ≠ 1`:
`∑_{r<ℓ} p_Z(r) μ^r = ℓ ∑_{r ∈ S_Z} μ^r`. -/
theorem harper51_a {μ : ℂ} (hμ : μ ^ cycLen π z₀ = 1) (hμ2 : μ ^ 2 ≠ 1) :
    ∑ r ∈ range (cycLen π z₀), (pZ G π z₀ r : ℂ) * μ ^ r =
      (cycLen π z₀ : ℂ) * ∑ r ∈ rotSet G π z₀, μ ^ r := by
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (cycLen_pos π z₀).ne'] at hμ
    exact zero_ne_one hμ
  have hF : ∀ i : ℤ, (phiZ G π z₀ (i + cycLen π z₀) : ℂ) * μ ^ (i + cycLen π z₀) =
      (phiZ G π z₀ i : ℂ) * μ ^ i := by
    intro i
    rw [phiZ_add_cycLen, zpow_add₀ hμ0, zpow_natCast, hμ, mul_one]
  have hshift := sum_range_shift (fun i : ℤ => (phiZ G π z₀ i : ℂ) * μ ^ i) hF 2
  simp only [Nat.cast_ofNat, phiZ_add_two hG hreg hπ z₀, zpow_add₀ hμ0] at hshift
  have hμ2' : μ ^ (2 : ℤ) = μ ^ 2 := by norm_cast
  rw [hμ2'] at hshift
  simp only [← mul_assoc, ← Finset.sum_mul] at hshift
  have hzero : ∑ i ∈ range (cycLen π z₀), (phiZ G π z₀ i : ℂ) * μ ^ (i : ℤ) = 0 := by
    have : (∑ i ∈ range (cycLen π z₀), (phiZ G π z₀ i : ℂ) * μ ^ (i : ℤ)) * (μ ^ 2 - 1) = 0 := by
      rw [mul_sub, hshift]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hμ2
  simp only [phiZ, zpow_natCast] at hzero
  push_cast at hzero
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hzero
  rw [sub_eq_zero] at hzero
  rw [hzero, rotSet, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

end Recurrence

section PartB

variable (z₀ : V)

lemma mem_rotSet {r : ℕ} : r ∈ rotSet G π z₀ ↔ r < cycLen π z₀ ∧ IsRot G π z₀ r := by
  simp [rotSet]

lemma zero_notMem_rotSet : 0 ∉ rotSet G π z₀ := by
  rw [mem_rotSet]
  rintro ⟨-, h⟩
  have := h 0
  simp at this

lemma one_notMem_rotSet (hπ : IsOrientation (exGraph G) π) : 1 ∉ rotSet G π z₀ := by
  rw [mem_rotSet]
  rintro ⟨-, h⟩
  have h0 := h 0
  simp only [zpow_zero, Equiv.Perm.one_apply, zero_add, Nat.cast_one, zpow_one] at h0
  have hX : (exGraph G).Adj z₀ (π z₀) := (hπ.2.2 _ _).mpr (Or.inl rfl)
  exact hX.2.1 h0

lemma isRot_neg {r : ℤ} (h : IsRot G π z₀ r) : IsRot G π z₀ (-r) := by
  intro i
  have := (h (i - r)).symm
  simpa [sub_add_cancel, sub_eq_add_neg] using this

lemma sub_mem_rotSet {r : ℕ} (hr : r ∈ rotSet G π z₀) : cycLen π z₀ - r ∈ rotSet G π z₀ := by
  have h0 : r ≠ 0 := fun h => zero_notMem_rotSet z₀ (h ▸ hr)
  rw [mem_rotSet] at hr ⊢
  refine ⟨by omega, ?_⟩
  have := isRot_neg z₀ hr.2
  rw [Nat.cast_sub hr.1.le, show ((cycLen π z₀ : ℕ) : ℤ) - r = -r + cycLen π z₀ by ring,
    isRot_add_cycLen]
  exact this

lemma pred_notMem_rotSet (hπ : IsOrientation (exGraph G) π) :
    cycLen π z₀ - 1 ∉ rotSet G π z₀ := by
  intro h
  have h' := sub_mem_rotSet z₀ h
  have hpos := cycLen_pos π z₀
  rcases Nat.lt_or_ge 1 (cycLen π z₀) with hl | hl
  · rw [show cycLen π z₀ - (cycLen π z₀ - 1) = 1 by omega] at h'
    exact one_notMem_rotSet z₀ hπ h'
  · rw [show cycLen π z₀ - 1 = 0 by omega] at h
    exact zero_notMem_rotSet z₀ h

/-- Two distinct rotation classes are opposite (otherwise there is a 4-cycle). -/
lemma add_eq_of_mem_rotSet (hG : GirthFive G) {s s' : ℕ} (hs : s ∈ rotSet G π z₀)
    (hs' : s' ∈ rotSet G π z₀) (hne : s ≠ s') : s + s' = cycLen π z₀ := by
  have h0 : s ≠ 0 := fun h => zero_notMem_rotSet z₀ (h ▸ hs)
  rw [mem_rotSet] at hs hs'
  by_contra hsum
  have huv : (π ^ (0 : ℤ)) z₀ ≠ (π ^ ((s : ℤ) + s')) z₀ := by
    rw [Ne, zpow_apply_eq_zpow_apply_iff, sub_zero,
      show ((s : ℤ) + s') = ((s + s' : ℕ) : ℤ) by push_cast; rfl, Int.natCast_dvd_natCast]
    rintro ⟨c, hc⟩
    have h2 : c < 2 := by
      by_contra h
      have := Nat.mul_le_mul_left (cycLen π z₀) (not_lt.mp h)
      omega
    interval_cases c <;> omega
  have e1 := hs.2 0
  have e2 := hs'.2 (s : ℤ)
  have e3 := hs'.2 0
  have e4 := hs.2 (s' : ℤ)
  simp only [zero_add] at e1 e3
  rw [add_comm (s' : ℤ)] at e4
  have := hG.common_unique huv e1 e2 e3 e4
  rw [zpow_apply_eq_zpow_apply_iff] at this
  have h3 := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; constructor <;> omega)
  omega

/-- **Harper, Lemma 5.1 (b).** -/
theorem harper51_b (hG : GirthFive G) (hπ : IsOrientation (exGraph G) π) :
    0 ∉ rotSet G π z₀ ∧ 1 ∉ rotSet G π z₀ ∧ cycLen π z₀ - 1 ∉ rotSet G π z₀ ∧
      (∀ r ∈ rotSet G π z₀, cycLen π z₀ - r ∈ rotSet G π z₀) ∧ (rotSet G π z₀).card ≤ 2 := by
  refine ⟨zero_notMem_rotSet z₀, one_notMem_rotSet z₀ hπ, pred_notMem_rotSet z₀ hπ,
    fun r hr => sub_mem_rotSet z₀ hr, ?_⟩
  by_contra h
  push_neg at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have h1 := add_eq_of_mem_rotSet z₀ hG ha hb hab
  have h2 := add_eq_of_mem_rotSet z₀ hG ha hc hac
  omega

end PartB

end EvenExcess2
