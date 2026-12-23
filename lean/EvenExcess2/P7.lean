import EvenExcess2.Fourier

/-!
# p = 7 에서 큰 m 의 배제

(ZMod 7)ˣ = {±1, ±2, ±3}, S 는 짝함수. c = 2 를 쓰면 곱은
`((S₁+S₂)/2)² ((S₂+S₃)/2)² ((S₃+S₁)/2)²`. 부호가 모두 같으면 `≥ (m−8)³ > 49`,
아니면 다른 부호 쌍 둘과 같은 부호 쌍 하나 ⇒ `≤ 256(m+8)/(m−8)² < 1`.
-/

namespace EvenExcess2

namespace P7

open Finset

lemma univ_erase_zero_seven : (univ.erase (0 : ZMod 7)) = {1, 2, 3, 4, 5, 6} := by decide

lemma prod_seven {M : Type*} [CommMonoid M] (g : ZMod 7 → M) :
    ∏ a ∈ univ.erase (0 : ZMod 7), g a = g 1 * g 2 * g 3 * g 4 * g 5 * g 6 := by
  have h1 : (1 : ZMod 7) ∉ ({2, 3, 4, 5, 6} : Finset (ZMod 7)) := by decide
  have h2 : (2 : ZMod 7) ∉ ({3, 4, 5, 6} : Finset (ZMod 7)) := by decide
  have h3 : (3 : ZMod 7) ∉ ({4, 5, 6} : Finset (ZMod 7)) := by decide
  have h4 : (4 : ZMod 7) ∉ ({5, 6} : Finset (ZMod 7)) := by decide
  have h5 : (5 : ZMod 7) ∉ ({6} : Finset (ZMod 7)) := by decide
  rw [univ_erase_zero_seven, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_insert h3,
    Finset.prod_insert h4, Finset.prod_insert h5, Finset.prod_singleton]
  simp only [mul_assoc]

lemma p7_le_mul_of_sq (L x y : ℝ) (hL : 0 ≤ L) (hx : L ≤ x ^ 2) (hy : L ≤ y ^ 2)
    (hxy : 0 ≤ x * y) : L ≤ x * y := by
  have h0 := mul_le_mul hx hy hL (le_trans hL hx)
  have h1 : L * L ≤ (x * y) * (x * y) := by
    calc L * L ≤ x ^ 2 * y ^ 2 := h0
      _ = (x * y) * (x * y) := by ring
  exact (mul_self_le_mul_self_iff hL hxy).2 h1

lemma pair_same {L x y : ℝ} (hL : 0 ≤ L) (hx : L ≤ x ^ 2) (hy : L ≤ y ^ 2)
    (h : x < 0 ↔ y < 0) : L ≤ ((x + y) / 2) ^ 2 := by
  have hxy : 0 ≤ x * y := by
    rcases lt_or_ge x 0 with hx0 | hx0
    · have hy0 := h.1 hx0; nlinarith
    · have hy0 : 0 ≤ y := le_of_not_gt (fun hy0 => absurd (h.2 hy0) (not_lt.2 hx0))
      exact mul_nonneg hx0 hy0
  have := p7_le_mul_of_sq L x y hL hx hy hxy
  nlinarith

lemma pair_opp {L x y : ℝ} (hL : 0 < L) (hx : L ≤ x ^ 2) (hy : L ≤ y ^ 2)
    (hd : (x ^ 2 - y ^ 2) ^ 2 ≤ 256) (h : ¬(x < 0 ↔ y < 0)) :
    ((x + y) / 2) ^ 2 * L ≤ 16 := by
  have hxy : 0 ≤ (-x) * y := by
    rcases lt_or_ge x 0 with hx0 | hx0
    · have hy0 : 0 ≤ y := by
        by_contra hy0; push_neg at hy0; exact h ⟨fun _ => hy0, fun _ => hx0⟩
      nlinarith
    · have hy0 : y < 0 := by
        by_contra hy0; push_neg at hy0
        exact h ⟨fun hx' => absurd hx' (not_lt.2 hx0), fun hy' => absurd hy' (not_lt.2 hy0)⟩
      nlinarith
  have h1 : L ≤ (-x) * y := p7_le_mul_of_sq L (-x) y hL.le (by rwa [neg_sq]) hy hxy
  have h2 : 4 * L ≤ (x - y) ^ 2 := by nlinarith
  have h3 : (x + y) ^ 2 * (x - y) ^ 2 = (x ^ 2 - y ^ 2) ^ 2 := by ring
  have h4 : (x + y) ^ 2 * (4 * L) ≤ (x + y) ^ 2 * (x - y) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  nlinarith

lemma pair_upper {U x y : ℝ} (hx : x ^ 2 ≤ U) (hy : y ^ 2 ≤ U) : ((x + y) / 2) ^ 2 ≤ U := by
  nlinarith [sq_nonneg (x - y)]

lemma sq_diff_le {m x y : ℝ} (hx1 : m - 8 ≤ x ^ 2) (hx2 : x ^ 2 ≤ m + 8) (hy1 : m - 8 ≤ y ^ 2)
    (hy2 : y ^ 2 ≤ m + 8) : (x ^ 2 - y ^ 2) ^ 2 ≤ 256 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 16 - (x ^ 2 - y ^ 2))
    (by linarith : (0 : ℝ) ≤ 16 + (x ^ 2 - y ^ 2))]

lemma p7_aux {L U A B C : ℝ} (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hA' : A * L ≤ 16) (hB' : B * L ≤ 16) (hCU : C ≤ U) (hUL : 256 * U < L ^ 2) :
    A * B * C < 1 := by
  have h1 : (A * L) * (B * L) ≤ 16 * 16 :=
    mul_le_mul hA' hB' (mul_nonneg hB hL.le) (by norm_num)
  have h2 : (A * L) * (B * L) * C ≤ 256 * U := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hC]
  have h3 : A * B * C * L ^ 2 < 1 * L ^ 2 := by nlinarith
  exact lt_of_mul_lt_mul_right h3 (by positivity)

end P7

open Finset P7 in
theorem p7_large (m : ℝ) (hm : 290 ≤ m) (S : ZMod 7 → ℝ)
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta 7 a) (hsym : ∀ a, S (-a) = S a)
    (hN : ∀ c : ZMod 7, c ≠ 0 → c ≠ 1 → c ≠ -1 →
      1 ≤ |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ∧
      |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ≤ 49) : False := by
  obtain ⟨hlo, hhi⟩ := hN 2 (by decide) (by decide) (by decide)
  have e1 : (2 : ZMod 7) * 1 = 2 := by decide
  have e2 : (2 : ZMod 7) * 2 = 4 := by decide
  have e3 : (2 : ZMod 7) * 3 = 6 := by decide
  have e4 : (2 : ZMod 7) * 4 = 1 := by decide
  have e5 : (2 : ZMod 7) * 5 = 3 := by decide
  have e6 : (2 : ZMod 7) * 6 = 5 := by decide
  have s4 : S 4 = S 3 := by
    have h := hsym 3
    rwa [show (-3 : ZMod 7) = 4 by decide] at h
  have s5 : S 5 = S 2 := by
    have h := hsym 2
    rwa [show (-2 : ZMod 7) = 5 by decide] at h
  have s6 : S 6 = S 1 := by
    have h := hsym 1
    rwa [show (-1 : ZMod 7) = 6 by decide] at h
  have hprod : ∏ a ∈ univ.erase (0 : ZMod 7), (S a + S (2 * a)) / 2 =
      ((S 1 + S 2) / 2) ^ 2 * ((S 2 + S 3) / 2) ^ 2 * ((S 3 + S 1) / 2) ^ 2 := by
    rw [prod_seven]
    simp only [e1, e2, e3, e4, e5, e6, s4, s5, s6]
    ring
  have hnn : 0 ≤ ((S 1 + S 2) / 2) ^ 2 * ((S 2 + S 3) / 2) ^ 2 * ((S 3 + S 1) / 2) ^ 2 := by
    positivity
  rw [hprod, abs_of_nonneg hnn] at hlo hhi
  have hb : ∀ a : ZMod 7, a ≠ 0 → m - 8 ≤ S a ^ 2 ∧ S a ^ 2 ≤ m + 8 := by
    intro a ha
    rw [hS2 a ha]
    exact ⟨by linarith [theta_le 7 a], by linarith [neg_two_le_theta 7 a]⟩
  obtain ⟨l1, u1⟩ := hb 1 (by decide)
  obtain ⟨l2, u2⟩ := hb 2 (by decide)
  obtain ⟨l3, u3⟩ := hb 3 (by decide)
  have hL : (0 : ℝ) < m - 8 := by linarith
  have hUL : 256 * (m + 8) < (m - 8) ^ 2 := by nlinarith
  have d12 := sq_diff_le l1 u1 l2 u2
  have d23 := sq_diff_le l2 u2 l3 u3
  have d31 := sq_diff_le l3 u3 l1 u1
  by_cases h12 : (S 1 < 0 ↔ S 2 < 0) <;> by_cases h23 : (S 2 < 0 ↔ S 3 < 0)
  · -- 모두 같은 부호
    have h31 : (S 3 < 0 ↔ S 1 < 0) := by tauto
    have hA := pair_same hL.le l1 l2 h12
    have hB := pair_same hL.le l2 l3 h23
    have hC := pair_same hL.le l3 l1 h31
    have hAB := mul_le_mul hA hB hL.le (le_trans hL.le hA)
    have hABC := mul_le_mul hAB hC hL.le (by positivity)
    have h282 : (282 : ℝ) ≤ m - 8 := by linarith
    have h3 : (282 : ℝ) * 282 * 282 ≤ (m - 8) * (m - 8) * (m - 8) := by
      have h1 := mul_le_mul h282 h282 (by norm_num) hL.le
      exact mul_le_mul h1 h282 (by norm_num) (mul_nonneg hL.le hL.le)
    linarith
  · -- S₃ 이 홀로 다른 부호: (2,3), (3,1) 다름
    have h31 : ¬(S 3 < 0 ↔ S 1 < 0) := by tauto
    have := p7_aux hL (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (pair_opp hL l2 l3 d23 h23) (pair_opp hL l3 l1 d31 h31) (pair_upper u1 u2) hUL
    nlinarith
  · -- S₁ 이 홀로 다른 부호: (1,2), (3,1) 다름
    have h31 : ¬(S 3 < 0 ↔ S 1 < 0) := by tauto
    have := p7_aux hL (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (pair_opp hL l1 l2 d12 h12) (pair_opp hL l3 l1 d31 h31) (pair_upper u2 u3) hUL
    nlinarith
  · -- S₂ 가 홀로 다른 부호: (1,2), (2,3) 다름
    have := p7_aux hL (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (pair_opp hL l1 l2 d12 h12) (pair_opp hL l2 l3 d23 h23) (pair_upper u3 u1) hUL
    nlinarith

end EvenExcess2

#print axioms EvenExcess2.p7_large
