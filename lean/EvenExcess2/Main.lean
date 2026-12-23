import EvenExcess2.Assembly.Primes
import EvenExcess2.NT.TwentyFive
import EvenExcess2.Smooth

/-!
# Main theorem: no graph of girth five, even degree `k ≥ 6`, on `k² + 3` vertices

Chain (`m = 4k - 3`, `m ≡ 5 (mod 8)`):
1. Prop 3.6 (`prop36_even'`): an orientation `π` and `L ≥ 5`, `L ≠ 6`, with `c_L ≥ 1` and
   `D_L(1) ≠ 0`; hence `SqModCyclo L m`.
2. A prime `p ≥ 7` dividing `L` is impossible (`Assembly.prime_case`).
3. So `L = 2^a 3^b 5^e`:
   * `e ≥ 2`: `25` does not split, so (5.5) at 25, Lemma 6.2: `ρ₂₅(5) > 0`, so `ρ₅(0) > 0`;
     but 5 does not split, (5.5) at 5, Lemma 6.1: `ρ₅(0) = 0`.
   * `e = 1`, `b ≤ 1`: `L = 2^a·5` or `2^a·15` does not split (2-adic).
   * `e = 1`, `b ≥ 2`: Lemma 6.3 at 15 forces `ρ_L(j) = 0` unless `3 ∣ j`; then Sec6.bridge
     (`9 ∣ L`) gives a contradiction.
   * `e = 0`: `L = 2^a 3^b ∉ {3, 6}` does not split (`Smooth.not_sq_23smooth`).
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

open Polynomial Finset Assembly

/-- `{2,3,5}`-smooth numbers. -/
lemma smooth_decomp : ∀ L : ℕ, 0 < L → (∀ p, p.Prime → p ∣ L → p ≤ 5) →
    ∃ a b e : ℕ, L = 2 ^ a * 3 ^ b * 5 ^ e := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro hL hsm
    by_cases h1 : L = 1
    · exact ⟨0, 0, 0, by rw [h1]; norm_num⟩
    have hp := Nat.minFac_prime h1
    have hpd := Nat.minFac_dvd L
    have hp5 := hsm _ hp hpd
    have hp2 := hp.two_le
    obtain ⟨q, hq⟩ := hpd
    have hq0 : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h, mul_zero] at hq; omega
      · exact h
    have hqL : q < L := by
      rw [hq]
      exact lt_mul_left hq0 (by omega)
    obtain ⟨a, b, e, hqe⟩ := ih q hqL hq0 fun r hr hrq => hsm r hr (hq ▸ dvd_mul_of_dvd_right hrq _)
    have hcases : L.minFac = 2 ∨ L.minFac = 3 ∨ L.minFac = 5 := by
      have h4 : L.minFac ≠ 4 := fun h4 => by rw [h4] at hp; norm_num at hp
      omega
    rcases hcases with h | h | h <;> rw [h] at hq
    · exact ⟨a + 1, b, e, by rw [hq, hqe]; ring⟩
    · exact ⟨a, b + 1, e, by rw [hq, hqe]; ring⟩
    · exact ⟨a, b, e + 1, by rw [hq, hqe]; ring⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Main theorem.** There is no `k`-regular graph of girth at least five on `k² + 3` vertices
with `k ≥ 6` even. -/
theorem no_excess_two_girth_five_even (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 6 ≤ k) (hev : Even k) (hreg : G.IsRegularOfDegree k)
    (hcard : Fintype.card V = k ^ 2 + 3) (hg : 5 ≤ G.egirth) : False := by
  have hG := girthFive_of_egirth G hg
  obtain ⟨π, hπ, hC⟩ := prop36_even' hG (by omega) hev hreg hcard
  unfold Prop36Concl at hC
  obtain ⟨L, hLz, hL5, hL6, hcL, D₁, hD₁, -, h1⟩ := hC
  have hk3 : 3 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = 4 * k - 3 := ⟨_, rfl⟩
  have hm8 : m % 8 = 5 := by obtain ⟨j, rfl⟩ := hev; push_cast at hm; omega
  have hm21 : 21 ≤ m := by rw [hm]; push_cast; omega
  have hm8' : 8 < m := by omega
  have hsplitL : SqModCyclo L m := by
    rw [hm]; exact split_of_D_ne_zero hG hk3 hreg hπ L (by omega) D₁ hD₁ h1
  -- 2. primes `p ≥ 7`
  by_cases hbig : ∃ p, p.Prime ∧ 7 ≤ p ∧ p ∣ L
  · obtain ⟨p, hp, hp7, hpL⟩ := hbig
    exact prime_case hG hk hev hreg hcard hπ p hp hp7 (hcL.trans (cL_mono hpL))
  push_neg at hbig
  obtain ⟨a, b, e, hL⟩ := smooth_decomp L (by omega) fun p hp hpL => by
    by_contra h
    push_neg at h
    rcases (show p = 6 ∨ 7 ≤ p by omega) with h6 | h7
    · subst h6; norm_num at hp
    · exact hbig p hp h7 hpL
  -- facts at 5 and 15
  have hsplit_or : ∀ (M : ℕ) [NeZero M], 3 ≤ M → ¬ SqModCyclo M m →
      Sec6.Eq55 M (cL π M) (rhoL G π M) := fun M _ hM hns =>
    (split_or_eq55 hG hk3 hreg hπ M hM).resolve_left (by rw [← hm]; exact hns)
  have h5ns : ¬ SqModCyclo 5 m := by
    simpa using TwoAdic.not_split_two_pow_mul_five 0 m hm8 hm8'
  have h15ns : ¬ SqModCyclo 15 m := by
    simpa using TwoAdic.not_split_two_pow_mul_fifteen 0 m hm8 hm8'
  have hρ5 : 5 ∣ L → rhoL G π 5 0 = 0 := fun h5 => by
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact (Sec6.lemma61 5 (cL π 5) (hcL.trans (cL_mono h5)) (rhoL G π 5) (sum_rhoL_le hG hπ 5)
      (hsplit_or 5 (by norm_num) h5ns)).2 rfl
  rcases Nat.lt_or_ge e 2 with he | he
  · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · -- `L = 2^a 3^b`
      rw [pow_zero, mul_one] at hL
      rw [hL] at hsplitL hL5 hL6
      exact Smooth.not_sq_23smooth a b m hm8 hm21 (by omega) hL6 hsplitL
    · rcases (show b = 0 ∨ b = 1 ∨ 2 ≤ b by omega) with rfl | rfl | hb
      · rw [show L = 2 ^ a * 5 by rw [hL]; ring] at hsplitL
        exact TwoAdic.not_split_two_pow_mul_five a m hm8 hm8' hsplitL
      · rw [show L = 2 ^ a * 15 by rw [hL]; ring] at hsplitL
        exact TwoAdic.not_split_two_pow_mul_fifteen a m hm8 hm8' hsplitL
      · -- `9 ∣ L`, `15 ∣ L`
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
        have h9 : 9 ∣ L := Dvd.intro (2 ^ a * 3 ^ b' * 5) (by rw [hL]; ring)
        have h15 : 15 ∣ L := Dvd.intro (2 ^ a * 3 ^ (b' + 1)) (by rw [hL]; ring)
        have h5 : 5 ∣ L := Dvd.intro (2 ^ a * 3 ^ (b' + 2)) (by rw [hL]; ring)
        have hρ50 := hρ5 h5
        have h55 := hsplit_or 15 (by norm_num) h15ns
        have h5' : ∀ j : ZMod 15, 5 ∣ j.val → rhoL G π 15 j = 0 := by
          intro j hj
          have hle := rhoL_le_of_dvd (G := G) (π := π) (show 5 ∣ 15 by norm_num) j
          have hc : ZMod.castHom (show 5 ∣ 15 by norm_num) (ZMod 5) j = 0 := by
            rw [← ZMod.natCast_zmod_val j, map_natCast, ZMod.natCast_eq_zero_iff]
            exact hj
          rw [hc, hρ50] at hle
          omega
        have h63 := Sec6.lemma63 (cL π 15) (rhoL G π 15) h55 (sum_rhoL_le hG hπ 15) h5'
        have hzero : ∀ j : ZMod L, ¬ 3 ∣ j.val → rhoL G π L j = 0 := by
          intro j hj
          have hle := rhoL_le_of_dvd (G := G) (π := π) h15 j
          have hv : (ZMod.castHom h15 (ZMod 15) j).val = j.val % 15 := by
            conv_lhs => rw [← ZMod.natCast_zmod_val j]
            rw [map_natCast, ZMod.val_natCast]
          have h3 : ¬ 3 ∣ (ZMod.castHom h15 (ZMod 15) j).val := by
            rw [hv]; omega
          rw [h63 _ h3] at hle
          omega
        have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        have hpos : 0 ≤ (4 * k - 3 - 4 * theta L 1 : ℝ) := by linarith [theta_le L 1]
        refine Sec6.bridge L h9 (cL π L) (rhoL G π L) (m : ℚ) (D₁ : ℚ) (by exact_mod_cast hD₁)
          (Real.sqrt (4 * k - 3 - 4 * theta L 1) : ℂ) ?_ ?_
        · rw [Finset.sum_filter_of_ne]
          · push_cast
            exact h1
          · intro j _ hne
            by_contra h3
            rw [hzero j h3, Nat.cast_zero, zero_mul] at hne
            exact hne rfl
        · rw [← Complex.ofReal_pow, Real.sq_sqrt hpos]
          push_cast
          rw [theta_one_eq (by omega), hm]
          push_cast
          ring
  · -- `25 ∣ L`
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
    have h25 : 25 ∣ L := Dvd.intro (2 ^ a * 3 ^ b * 5 ^ e') (by rw [hL]; ring)
    have h5 : 5 ∣ L := (show 5 ∣ 25 by norm_num).trans h25
    have h55 := hsplit_or 25 (by norm_num) (TwentyFive.not_split_25 m hm21)
    have h62 := Sec6.lemma62 (cL π 25) (hcL.trans (cL_mono h25)) (rhoL G π 25) h55
    have hle := rhoL_le_of_dvd (G := G) (π := π) (show 5 ∣ 25 by norm_num) 5
    have hc : ZMod.castHom (show 5 ∣ 25 by norm_num) (ZMod 5) 5 = 0 := by
      rw [map_ofNat]; rfl
    rw [hc, hρ5 h5] at hle
    omega

end EvenExcess2

#print axioms EvenExcess2.no_excess_two_girth_five_even
