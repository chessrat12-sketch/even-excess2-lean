import EvenExcess2.Assembly.Split
import EvenExcess2.ThmC
import EvenExcess2.P13
import EvenExcess2.P7
import EvenExcess2.ThmD

/-!
# Assembly, part 2: a prime `p ≥ 7` with `c_p ≥ 1` is impossible

* `D_p(1) = 0` gives (5.5), and Lemma 6.1 gives `p ≤ 5`.
* `D_p(1) ≠ 0`: `p` splits, and there are real `S a`. Then
  - `p = 7` : `p7_m21` / `p7_small` / `p7_large` (with `hN_bound_both`);
  - `11 ≤ p ≤ 457`, `p ≠ 13` : `thmC`;
  - `p = 13` : `two_adic_form` + `p13_not`;
  - `p ≥ 461` : `k = 6` is impossible (`p ≤ ℓ(Z) ≤ 39`), `k ≥ 8` by `thmD_core`.
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

namespace Assembly

open Polynomial Finset

lemma two_ok (p : ℕ) (hp : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 1 ∧ (2 : ZMod p) ≠ -1 := by
  have e2 : (2 : ZMod p) = ((2 : ℕ) : ZMod p) := by norm_cast
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  · intro h
    rw [e2, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by norm_cast,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro h
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      have : (3 : ZMod p) = 2 + 1 := by norm_num
      push_cast
      rw [this, h]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega

/-- Abstract large-prime step (`p ≥ 461`, `D > 0`), via Theorem D. -/
theorem large_prime_contra (p : ℕ) [Fact p.Prime] (hp : 461 ≤ p) (m : ℤ) (hm29 : 29 ≤ m)
    (hmodd : Odd m) (c : ℕ) (ρ : ZMod p → ℕ) (hsum : ∑ j, ρ j ≤ 2 * c) (D : ℤ) (hD : 0 < D)
    (S : ZMod p → ℝ)
    (hS : ∀ a ≠ 0, (D : ℂ) * S a = 2 * ((c : ℤ) : ℂ) + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = (m : ℝ) - 4 * theta p a) : False := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set b : ZMod p → ℤ := fun x => (if x = 0 then 2 * (c : ℤ) else 0) + 4 * (ρ x : ℤ) with hb
  set H : ZMod p → ℝ := fun x => (b x : ℝ) / D with hH
  have hHnn : ∀ x, 0 ≤ H x := by
    intro x
    refine div_nonneg ?_ hDr.le
    simp only [hb]
    split_ifs <;> push_cast <;> positivity
  have hmass : ∑ x ∈ univ.erase 0, H x ≤ 4 * H 0 := by
    have hx : ∀ x ∈ univ.erase (0 : ZMod p), H x = 4 * (ρ x : ℝ) / D := by
      intro x hx
      simp only [hH, hb, if_neg (Finset.ne_of_mem_erase hx)]
      push_cast
      ring
    rw [Finset.sum_congr rfl hx, ← Finset.sum_div, ← Finset.mul_sum]
    have h0 : H 0 = (2 * c + 4 * ρ 0) / D := by
      simp only [hH, hb, if_pos rfl]
      push_cast
      ring
    rw [h0, mul_div_assoc', div_le_div_iff_of_pos_right hDr]
    have h1 : ∑ x ∈ univ.erase (0 : ZMod p), (ρ x : ℝ) ≤ ∑ x, (ρ x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
    have h2 : (∑ x, (ρ x : ℝ)) ≤ 2 * c := by exact_mod_cast hsum
    have h3 : (0 : ℝ) ≤ ρ 0 := by positivity
    linarith
  have hfh : ∀ a ≠ 0, fhat H a = (S a : ℂ) := by
    intro a ha
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    apply mul_left_cancel₀ hDc
    rw [hS a ha, ← Bridge.graph_sum (c : ℤ) ρ a, fhat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hH, hb]
    split_ifs <;> push_cast <;> field_simp <;> ring
  obtain ⟨h20, h21, h2m⟩ := two_ok p (by omega)
  have hN := Bridge.hN_bound (p := p) m hmodd D (c : ℤ) hD.ne' ρ S hS hS2 2 h20 h21 h2m
  exact thmD_core p hp (m : ℝ) (by exact_mod_cast hm29) H hHnn hmass S hfh hS2 2 h20 h21 h2m hN

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {π : Equiv.Perm V}

/-- **A prime `p ≥ 7` with `c_p ≥ 1` is impossible.** -/
theorem prime_case (hG : GirthFive G) {k : ℕ} (hk : 6 ≤ k) (hev : Even k)
    (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 3)
    (hπ : IsOrientation (exGraph G) π) (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hc : 1 ≤ cL π p) : False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hk3 : 3 ≤ k := by omega
  obtain ⟨D₁, -, h1⟩ := harper54_one hG hk3 hreg hπ p (by omega)
  by_cases hD : D₁ = 0
  · have h55 := eq55_of_D_zero hG hk3 hreg hπ p (by omega)
      (by rw [← h1, hD, Int.cast_zero, zero_mul])
    have := (Sec6.lemma61 p (cL π p) hc (rhoL G π p) (sum_rhoL_le hG hπ p) h55).1
    omega
  have hsplit := split_of_D_ne_zero hG hk3 hreg hπ p (by omega) D₁ hD h1
  obtain ⟨S, hS, hS2, hsym⟩ := graph_S hG hk3 hreg hπ p (by omega) D₁ hD h1
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 4 * k - 3 := ⟨_, rfl⟩
  rw [← hm] at hsplit hS2
  have hm8 : m % 8 = 5 := by obtain ⟨j, rfl⟩ := hev; push_cast at hm; omega
  have hmodd : Odd m := ⟨2 * k - 2, by rw [hm]; ring⟩
  by_cases h7 : p = 7
  · subst h7
    by_cases hk6 : k = 6
    · subst hk6
      rw [show m = 21 by rw [hm]; norm_num] at hsplit
      exact p7_m21 hsplit
    have hk8 : 8 ≤ k := by obtain ⟨j, rfl⟩ := hev; omega
    by_cases hlt : m < 290
    · exact p7_small m (by rw [hm]; push_cast; omega) hlt hm8 hsplit
    · push_neg at hlt
      refine p7_large (m : ℝ) (by exact_mod_cast hlt) S hS2 hsym fun c hc0 hc1 hc2 => ?_
      obtain ⟨lo, hi⟩ := Bridge.hN_bound_both (p := 7) m hmodd D₁ _ hD _ S hS hS2 c hc0 hc1 hc2
      refine ⟨lo, ?_⟩
      have e : ((7 : ℕ) : ℝ) ^ 2 = 49 := by norm_num
      rw [e] at hi
      exact hi
  by_cases hsmall : p ≤ 457
  · have h11 : 11 ≤ p := by
      by_contra h
      push_neg at h
      interval_cases p <;> first | exact h7 rfl | (norm_num at hp)
    by_cases h13 : p = 13
    · subst h13
      obtain ⟨Q, -, hdvd⟩ := Bridge.two_adic_form (p := 13) (by norm_num) m hmodd D₁ _ hD _ S hS hS2
      have e : (13 - 1 : ℕ) = 12 := rfl
      rw [e] at hdvd
      exact p13_not m hm8 ⟨Q, hdvd⟩
    · exact thmC p hp h11 hsmall h13 m hsplit
  · push_neg at hsmall
    have h461 : 461 ≤ p := by
      by_contra h
      push_neg at h
      interval_cases p <;> norm_num at hp
    by_cases hk6 : k = 6
    · subst hk6
      obtain ⟨Z, hZ⟩ := exists_cyc_of_cL hc
      have hpos : 0 < Z.len π := cycLen_pos π Z.out
      have h1 := Nat.le_of_dvd hpos hZ
      have h2 : Z.len π ≤ Fintype.card V := cycLen_le_card Z.out
      rw [hcard] at h2
      omega
    have hk8 : 8 ≤ k := by obtain ⟨j, rfl⟩ := hev; omega
    have hm29 : 29 ≤ m := by rw [hm]; push_cast; omega
    have hsum := sum_rhoL_le hG hπ p
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · refine large_prime_contra p h461 m hm29 hmodd (cL π p) (rhoL G π p) hsum (-D₁)
        (by omega) (fun a => -S a) (fun a ha => ?_) (fun a ha => ?_)
      · rw [← hS a ha]; push_cast; ring
      · rw [neg_sq]; exact hS2 a ha
    · exact large_prime_contra p h461 m hm29 hmodd (cL π p) (rhoL G π p) hsum D₁ hpos S hS hS2

end Assembly

end EvenExcess2
