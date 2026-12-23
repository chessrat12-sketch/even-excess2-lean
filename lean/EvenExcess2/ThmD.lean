import EvenExcess2.Fourier

/-!
# 정리 D 의 해석 핵심

`H ≥ 0`, 질량 `μ ≤ 4h₀`, `Ĥ(a) = S_a`, `S_a² = m − 4θ_a`, `|N(u_c)| ≤ p²` 이면 `p ≤ 457`
(여기서는 `461 ≤ p` 에서 모순).
-/

namespace EvenExcess2

open Finset

namespace ThmD

/-! ## 실수 보조정리 -/

lemma le_mul_of_sq (L x y : ℝ) (hL : 0 ≤ L) (hx : L ≤ x ^ 2) (hy : L ≤ y ^ 2)
    (hxy : 0 ≤ x * y) : L ≤ x * y := by
  have h0 := mul_le_mul hx hy hL (le_trans hL hx)
  have h1 : L * L ≤ (x * y) * (x * y) := by
    calc L * L ≤ x ^ 2 * y ^ 2 := h0
      _ = (x * y) * (x * y) := by ring
  exact (mul_self_le_mul_self_iff hL hxy).2 h1

lemma mul_nonneg_of_sign_iff {x y : ℝ} (h : x < 0 ↔ y < 0) : 0 ≤ x * y := by
  rcases lt_or_ge x 0 with hx | hx
  · have hy := h.1 hx; nlinarith
  · have hy : 0 ≤ y := le_of_not_gt (fun hy => absurd (h.2 hy) (not_lt.2 hx))
    exact mul_nonneg hx hy

lemma mul_nonpos_of_not_sign_iff {x y : ℝ} (h : ¬(x < 0 ↔ y < 0)) : x * y ≤ 0 := by
  rcases lt_or_ge x 0 with hx | hx
  · have hy : 0 ≤ y := by
      by_contra hy; push_neg at hy; exact h ⟨fun _ => hy, fun _ => hx⟩
    nlinarith
  · have hy : y < 0 := by
      by_contra hy; push_neg at hy
      exact h ⟨fun hx' => absurd hx' (not_lt.2 hx), fun hy' => absurd hy' (not_lt.2 hy)⟩
    nlinarith

lemma abstract_ineq {P FE FM DE DM A B C : ℝ} (hP : 0 < P) (hFM : 0 ≤ FM) (hDM : 0 ≤ DM)
    (hB : 0 ≤ B) (splitF : FE * FM ≤ P) (splitD : DE * DM = P) (hE_D : DE ≤ B)
    (hM_D : DM ≤ C * FM) (hE_F : A ≤ FE) : A ≤ B * C := by
  have h1 : P ≤ B * (C * FM) := by
    rw [← splitD]; exact mul_le_mul hE_D hM_D hDM hB
  have h2 : A * FM ≤ P := le_trans (mul_le_mul_of_nonneg_right hE_F hFM) splitF
  have hFMpos : 0 < FM := by
    rcases hFM.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, mul_zero] at h1; linarith
  have h3 : A * FM ≤ (B * C) * FM := by
    calc A * FM ≤ P := h2
      _ ≤ B * (C * FM) := h1
      _ = B * C * FM := by ring
  exact le_of_mul_le_mul_right h3 hFMpos

/-! ## 푸리에 단계 -/

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma h0_pos (m : ℝ) (hm : 8 < m) (H : ZMod p → ℝ) (hH : ∀ x, 0 ≤ H x)
    (hmass : ∑ x ∈ univ.erase 0, H x ≤ 4 * H 0) (S : ZMod p → ℝ)
    (hS : ∀ a ≠ 0, fhat H a = (S a : ℂ)) (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a) :
    0 < H 0 := by
  rcases (hH 0).lt_or_eq with h | h
  · exact h
  · exfalso
    have hsum : ∑ x ∈ univ.erase 0, H x = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun x _ => hH x)
      rw [← h] at hmass; linarith
    have hz : ∀ x, H x = 0 := by
      intro x
      by_cases hx : x = 0
      · rw [hx]; exact h.symm
      · exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hH x)).1 hsum x
          (Finset.mem_erase.2 ⟨hx, mem_univ _⟩)
    have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
    have hf : fhat H 1 = 0 := by
      rw [fhat_eq]; simp [hz]
    have hS1 : S 1 = 0 := by
      have := hS 1 h1
      rw [hf] at this
      exact_mod_cast this.symm
    have h2 := hS2 1 h1
    rw [hS1] at h2
    have := theta_le p 1
    nlinarith

lemma trace_eq (H : ZMod p → ℝ) (S : ZMod p → ℝ) (hS : ∀ a ≠ 0, fhat H a = (S a : ℂ)) :
    ∑ a ∈ univ.erase 0, S a = p * H 0 - ∑ x, H x := by
  have h := sum_fhat H
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), fhat_zero] at h
  have h2 : ∑ a ∈ univ.erase (0 : ZMod p), fhat H a = ∑ a ∈ univ.erase 0, (S a : ℂ) :=
    Finset.sum_congr rfl fun a ha => hS a (Finset.ne_of_mem_erase ha)
  rw [h2] at h
  have h3 : ((∑ a ∈ univ.erase (0 : ZMod p), S a : ℝ) : ℂ) = ((p * H 0 - ∑ x, H x : ℝ) : ℂ) := by
    push_cast
    linear_combination h
  exact_mod_cast h3

lemma conv_le (m : ℝ) (H : ZMod p → ℝ) (S : ZMod p → ℝ) (hS : ∀ a ≠ 0, fhat H a = (S a : ℂ))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a) (x : ZMod p) (hx : x ≠ 0) :
    (p : ℝ) * ∑ y, H y * H (x - y) ≤ (∑ y, H y) ^ 2 - (m - 8) := by
  have hc := conv_formula H x
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), fhat_zero] at hc
  have h1 : ∀ a ∈ univ.erase (0 : ZMod p), (fhat H a) ^ 2 * psi p (-(a * x)) =
      ((m : ℂ) - 4 * psi p a - 4 * psi p (-a)) * psi p (-(a * x)) := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    rw [hS a ha0]
    congr 1
    have : ((S a ^ 2 : ℝ) : ℂ) = ((m - 4 * theta p a : ℝ) : ℂ) := by rw [hS2 a ha0]
    push_cast at this
    rw [this, theta_eq]
    ring
  rw [Finset.sum_congr rfl h1] at hc
  have h2 : ∑ a ∈ univ.erase (0 : ZMod p),
      ((m : ℂ) - 4 * psi p a - 4 * psi p (-a)) * psi p (-(a * x))
      = (∑ a, ((m : ℂ) - 4 * psi p a - 4 * psi p (-a)) * psi p (-(a * x))) - ((m : ℂ) - 8) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p))]
    simp only [neg_zero, zero_mul, psi_zero]
    ring
  have h3 : ∑ a, ((m : ℂ) - 4 * psi p a - 4 * psi p (-a)) * psi p (-(a * x)) =
      (m : ℂ) * ∑ a, psi p (a * (-x)) - 4 * ∑ a, psi p (a * (1 - x))
        - 4 * ∑ a, psi p (a * (-1 - x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show a * (1 - x) = a + -(a * x) by ring, show a * (-1 - x) = -a + -(a * x) by ring,
      show a * (-x) = -(a * x) by ring, psi_add, psi_add]
    ring
  obtain ⟨A, hA0, hA⟩ := sum_psi_mul_nonneg (p := p) (1 - x)
  obtain ⟨B, hB0, hB⟩ := sum_psi_mul_nonneg (p := p) (-1 - x)
  have hC : ∑ a : ZMod p, psi p (a * (-x)) = 0 := by
    rw [sum_psi_mul, if_neg (neg_ne_zero.2 hx)]
  rw [h2, h3, hA, hB, hC] at hc
  simp only [zero_mul, neg_zero, psi_zero, mul_one] at hc
  have key : ((p * ∑ y, H y * H (x - y) : ℝ) : ℂ) =
      (((∑ y, H y) ^ 2 - (m - 8) - 4 * A - 4 * B : ℝ) : ℂ) := by
    push_cast
    linear_combination -hc
  have key' := Complex.ofReal_injective key
  linarith

lemma parseval_bound (H : ZMod p → ℝ) (S : ZMod p → ℝ) (hS : ∀ a ≠ 0, fhat H a = (S a : ℂ)) :
    ∑ a ∈ univ.erase 0, (S a - H 0) ^ 2 ≤ p * ∑ x ∈ univ.erase 0, H x ^ 2 := by
  obtain ⟨G, hG⟩ : ∃ G : ZMod p → ℝ, G = fun x => if x = 0 then 0 else H x := ⟨_, rfl⟩
  have hG0 : G 0 = 0 := by simp [hG]
  have hGx : ∀ x ∈ univ.erase (0 : ZMod p), G x = H x := by
    intro x hx; simp [hG, Finset.ne_of_mem_erase hx]
  have hGf : ∀ a, fhat G a = fhat H a - H 0 := by
    intro a
    have e1 := Finset.add_sum_erase univ (fun x => (G x : ℂ) * psi p (a * x))
      (mem_univ (0 : ZMod p))
    have e2 := Finset.add_sum_erase univ (fun x => (H x : ℂ) * psi p (a * x))
      (mem_univ (0 : ZMod p))
    simp only [hG0, mul_zero, psi_zero, Complex.ofReal_zero, zero_mul, zero_add, mul_one]
      at e1 e2
    have : ∑ x ∈ univ.erase 0, (G x : ℂ) * psi p (a * x) =
        ∑ x ∈ univ.erase 0, (H x : ℂ) * psi p (a * x) :=
      Finset.sum_congr rfl fun x hx => by rw [hGx x hx]
    rw [fhat_eq, fhat_eq, ← e1, ← e2, this]
    ring
  have hpar := parseval G
  have hreal : ∑ a, Complex.normSq (fhat G a) = p * ∑ x, G x ^ 2 := by
    have : ((∑ a, Complex.normSq (fhat G a) : ℝ) : ℂ) = ((p * ∑ x, G x ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← hpar]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.mul_conj]
    exact_mod_cast this
  have h1 : ∑ a ∈ univ.erase 0, (S a - H 0) ^ 2 =
      ∑ a ∈ univ.erase 0, Complex.normSq (fhat G a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hGf, hS a (Finset.ne_of_mem_erase ha), ← Complex.ofReal_sub, Complex.normSq_ofReal]
    ring
  have h2 : ∑ a ∈ univ.erase 0, Complex.normSq (fhat G a) ≤ ∑ a, Complex.normSq (fhat G a) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun a _ _ => Complex.normSq_nonneg _)
  have h3 : ∑ x, G x ^ 2 = ∑ x ∈ univ.erase 0, H x ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), hG0, zero_pow two_ne_zero, zero_add]
    exact Finset.sum_congr rfl fun x hx => by rw [hGx x hx]
  rw [h1]
  calc ∑ a ∈ univ.erase 0, Complex.normSq (fhat G a) ≤ ∑ a, Complex.normSq (fhat G a) := h2
    _ = p * ∑ x ∈ univ.erase 0, H x ^ 2 := by rw [hreal, h3]

lemma card_filter_mul (S : ZMod p → ℝ) (c : ZMod p) (hc0 : c ≠ 0) :
    ((univ.erase (0 : ZMod p)).filter (fun a => S (c * a) < 0)).card =
      ((univ.erase (0 : ZMod p)).filter (fun a => S a < 0)).card := by
  apply Finset.card_nbij' (fun a => c * a) (fun b => c⁻¹ * b)
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at ha ⊢
    exact ⟨⟨mul_ne_zero hc0 ha.1.1, mem_univ _⟩, ha.2⟩
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase] at hb ⊢
    refine ⟨⟨mul_ne_zero (inv_ne_zero hc0) hb.1.1, mem_univ _⟩, ?_⟩
    rw [mul_inv_cancel_left₀ hc0]; exact hb.2
  · intro a _; exact inv_mul_cancel_left₀ hc0 a
  · intro b _; exact mul_inv_cancel_left₀ hc0 b

lemma card_mismatch_le (S : ZMod p → ℝ) (c : ZMod p) (hc0 : c ≠ 0) :
    ((univ.erase (0 : ZMod p)).filter (fun a => ¬(S a < 0 ↔ S (c * a) < 0))).card ≤
      2 * ((univ.erase (0 : ZMod p)).filter (fun a => S a < 0)).card := by
  have hsub : (univ.erase (0 : ZMod p)).filter (fun a => ¬(S a < 0 ↔ S (c * a) < 0)) ⊆
      (univ.erase (0 : ZMod p)).filter (fun a => S a < 0) ∪
        (univ.erase (0 : ZMod p)).filter (fun a => S (c * a) < 0) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h1 : S a < 0
    · left; exact ⟨ha.1, h1⟩
    · right
      refine ⟨ha.1, ?_⟩
      by_contra h2
      exact ha.2 ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have e1 := Finset.card_le_card hsub
  have e2 := Finset.card_union_le ((univ.erase (0 : ZMod p)).filter (fun a => S a < 0))
    ((univ.erase (0 : ZMod p)).filter (fun a => S (c * a) < 0))
  have e3 := card_filter_mul S c hc0
  omega

/-- 곱 부등식: `(m−8)^{|E|} ≤ 16^{|E|} (m+8)^{|M|}` (E: 같은 부호, M: 다른 부호). -/
lemma prod_ineq (m : ℝ) (hm : 8 < m) (S : ZMod p → ℝ)
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a)
    (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1)
    (hN : |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ≤ (p : ℝ) ^ 2) :
    (m - 8) ^ ((univ.erase (0 : ZMod p)).filter (fun a => (S a < 0 ↔ S (c * a) < 0))).card ≤
      16 ^ ((univ.erase (0 : ZMod p)).filter (fun a => (S a < 0 ↔ S (c * a) < 0))).card *
      (m + 8) ^ ((univ.erase (0 : ZMod p)).filter
        (fun a => ¬(S a < 0 ↔ S (c * a) < 0))).card := by
  -- 기본 부등식
  have hbd : ∀ a ∈ univ.erase (0 : ZMod p), m - 8 ≤ S a ^ 2 ∧ S a ^ 2 ≤ m + 8 := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    rw [hS2 a ha0]
    exact ⟨by linarith [theta_le p a], by linarith [neg_two_le_theta p a]⟩
  have hca : ∀ a ∈ univ.erase (0 : ZMod p), c * a ∈ univ.erase (0 : ZMod p) := by
    intro a ha
    exact Finset.mem_erase.2 ⟨mul_ne_zero hc0 (Finset.ne_of_mem_erase ha), mem_univ _⟩
  have hsq : ∀ a ∈ univ.erase (0 : ZMod p),
      ((S a + S (c * a)) / 2) * (S a - S (c * a)) = 2 * (theta p (c * a) - theta p a) := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    have hca0 : c * a ≠ 0 := mul_ne_zero hc0 ha0
    have e1 := hS2 a ha0
    have e2 := hS2 (c * a) hca0
    linear_combination (e1 - e2) / 2
  have hD_le : ∀ a ∈ univ.erase (0 : ZMod p),
      (theta p (c * a) - theta p a) ^ 2 ≤ (m + 8) * ((S a + S (c * a)) / 2) ^ 2 := by
    intro a ha
    have h1 := hsq a ha
    have hb1 := (hbd a ha).2
    have hb2 := (hbd (c * a) (hca a ha)).2
    have h2 : (S a - S (c * a)) ^ 2 ≤ 4 * (m + 8) := by
      nlinarith [sq_nonneg (S a + S (c * a))]
    have h3 : 4 * (theta p (c * a) - theta p a) ^ 2 =
        ((S a + S (c * a)) / 2) ^ 2 * (S a - S (c * a)) ^ 2 := by
      calc 4 * (theta p (c * a) - theta p a) ^ 2 = (2 * (theta p (c * a) - theta p a)) ^ 2 := by
            ring
        _ = (((S a + S (c * a)) / 2) * (S a - S (c * a))) ^ 2 := by rw [h1]
        _ = ((S a + S (c * a)) / 2) ^ 2 * (S a - S (c * a)) ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ((S a + S (c * a)) / 2))]
  have hD16 : ∀ a ∈ univ.erase (0 : ZMod p), (theta p (c * a) - theta p a) ^ 2 ≤ 16 := by
    intro a _
    have t1 := theta_le p (c * a)
    have t2 := neg_two_le_theta p (c * a)
    have t3 := theta_le p a
    have t4 := neg_two_le_theta p a
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 4 - (theta p (c * a) - theta p a))
      (by linarith : (0 : ℝ) ≤ 4 + (theta p (c * a) - theta p a))]
  have hF_ge : ∀ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => (S a < 0 ↔ S (c * a) < 0)),
      m - 8 ≤ ((S a + S (c * a)) / 2) ^ 2 := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have hl1 := (hbd a ha.1).1
    have hl2 := (hbd (c * a) (hca a ha.1)).1
    have hxy := mul_nonneg_of_sign_iff ha.2
    have := le_mul_of_sq (m - 8) _ _ (by linarith) hl1 hl2 hxy
    nlinarith
  -- 곱
  have hprodD : ∏ a ∈ univ.erase (0 : ZMod p), (theta p (c * a) - theta p a) ^ 2 =
      (p : ℝ) ^ 4 := by
    have := prod_abs_theta_sub (p := p) c hc1 hc2
    calc ∏ a ∈ univ.erase (0 : ZMod p), (theta p (c * a) - theta p a) ^ 2
        = ∏ a ∈ univ.erase (0 : ZMod p), |theta p (c * a) - theta p a| ^ 2 := by
          simp only [sq_abs]
      _ = (∏ a ∈ univ.erase (0 : ZMod p), |theta p (c * a) - theta p a|) ^ 2 :=
          Finset.prod_pow _ _ _
      _ = (p : ℝ) ^ 4 := by rw [this]; ring
  have hprodF : ∏ a ∈ univ.erase (0 : ZMod p), ((S a + S (c * a)) / 2) ^ 2 ≤ (p : ℝ) ^ 4 := by
    rw [Finset.prod_pow, ← sq_abs]
    have h0 : 0 ≤ |∏ a ∈ univ.erase (0 : ZMod p), (S a + S (c * a)) / 2| := abs_nonneg _
    calc |∏ a ∈ univ.erase (0 : ZMod p), (S a + S (c * a)) / 2| ^ 2 ≤ ((p : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ h0 hN 2
      _ = (p : ℝ) ^ 4 := by ring
  -- 분할
  have splitF := Finset.prod_filter_mul_prod_filter_not (univ.erase (0 : ZMod p))
    (fun a => (S a < 0 ↔ S (c * a) < 0)) (fun a => ((S a + S (c * a)) / 2) ^ 2)
  have splitD := Finset.prod_filter_mul_prod_filter_not (univ.erase (0 : ZMod p))
    (fun a => (S a < 0 ↔ S (c * a) < 0)) (fun a => (theta p (c * a) - theta p a) ^ 2)
  -- 각 부분의 부등식
  have hE_D : ∏ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => (S a < 0 ↔ S (c * a) < 0)),
      (theta p (c * a) - theta p a) ^ 2 ≤
        16 ^ ((univ.erase (0 : ZMod p)).filter (fun a => (S a < 0 ↔ S (c * a) < 0))).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun a _ => sq_nonneg _)
      (fun a ha => hD16 a (Finset.mem_of_mem_filter a ha))
  have hM_D : ∏ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => ¬(S a < 0 ↔ S (c * a) < 0)),
      (theta p (c * a) - theta p a) ^ 2 ≤
        (m + 8) ^ ((univ.erase (0 : ZMod p)).filter
          (fun a => ¬(S a < 0 ↔ S (c * a) < 0))).card *
        ∏ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => ¬(S a < 0 ↔ S (c * a) < 0)),
          ((S a + S (c * a)) / 2) ^ 2 := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun a _ => sq_nonneg _)
      (fun a ha => hD_le a (Finset.mem_of_mem_filter a ha))
  have hE_F : (m - 8) ^ ((univ.erase (0 : ZMod p)).filter
        (fun a => (S a < 0 ↔ S (c * a) < 0))).card ≤
      ∏ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => (S a < 0 ↔ S (c * a) < 0)),
        ((S a + S (c * a)) / 2) ^ 2 := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun a _ => by linarith) hF_ge
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  exact abstract_ineq (pow_pos hp0 4) (Finset.prod_nonneg fun a _ => sq_nonneg _)
    (Finset.prod_nonneg fun a _ => sq_nonneg _) (by positivity) (splitF.le.trans hprodF)
    (splitD.trans hprodD) hE_D hM_D hE_F

set_option exponentiation.threshold 1000 in
set_option maxRecDepth 100000 in
/-- 마지막 수치 모순: `(21/16)^396 > (592/21)^32`. -/
lemma final_numeric (m : ℝ) (hm : 29 ≤ m) (e t : ℕ) (ht : t ≤ 32) (het : 460 ≤ e + t)
    (h : (m - 8) ^ e ≤ 16 ^ e * (m + 8) ^ t) : False := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (m - 8) / 16 := ⟨_, rfl⟩
  have hx1 : 21 / 16 ≤ x := by rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  have hm8 : m - 8 = 16 * x := by rw [hx]; ring
  have hm8' : m + 8 ≤ (592 / 21) * x := by rw [hx]; linarith
  rw [hm8, mul_pow] at h
  have h1 : x ^ e ≤ (m + 8) ^ t := le_of_mul_le_mul_left h (by positivity)
  have h2 : (m + 8) ^ t ≤ ((592 / 21) * x) ^ t := pow_le_pow_left₀ (by linarith) hm8' t
  rw [mul_pow] at h2
  obtain ⟨r, hr⟩ : ∃ r, e = t + 396 + r := ⟨e - t - 396, by omega⟩
  rw [hr, pow_add, pow_add] at h1
  have h3 : x ^ 396 * x ^ r ≤ (592 / 21) ^ t := by
    have h12 := h1.trans h2
    have hxt : 0 < x ^ t := pow_pos hx0 t
    refine le_of_mul_le_mul_left ?_ hxt
    calc x ^ t * (x ^ 396 * x ^ r) = x ^ t * x ^ 396 * x ^ r := by ring
      _ ≤ (592 / 21) ^ t * x ^ t := h12
      _ = x ^ t * (592 / 21) ^ t := by ring
  have h4 : 1 ≤ x ^ r := one_le_pow₀ (by linarith)
  have h5 : (21 / 16 : ℝ) ^ 396 ≤ x ^ 396 := pow_le_pow_left₀ (by norm_num) hx1 396
  have h6 : (592 / 21 : ℝ) ^ t ≤ (592 / 21) ^ 32 := pow_le_pow_right₀ (by norm_num) ht
  have h7 : x ^ 396 ≤ x ^ 396 * x ^ r := le_mul_of_one_le_right (by positivity) h4
  have h8 : (21 / 16 : ℝ) ^ 396 ≤ (592 / 21) ^ 32 :=
    h5.trans (h7.trans (h3.trans h6))
  have hnat : (592 : ℕ) ^ 32 * 16 ^ 396 < 21 ^ 396 * 21 ^ 32 := by decide
  have key : (592 / 21 : ℝ) ^ 32 < (21 / 16) ^ 396 := by
    rw [div_pow, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast hnat
  exact absurd h8 (not_le.2 key)

end

end ThmD

/-! ## 정리 D 핵심 -/

open Finset ThmD in
theorem thmD_core (p : ℕ) [hp : Fact p.Prime] (hp461 : 461 ≤ p) (m : ℝ) (hm : 29 ≤ m)
    (H : ZMod p → ℝ) (hH : ∀ x, 0 ≤ H x)
    (hmass : ∑ x ∈ univ.erase 0, H x ≤ 4 * H 0)
    (S : ZMod p → ℝ) (hS : ∀ a ≠ 0, fhat H a = (S a : ℂ))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a)
    (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1)
    (hN : |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ≤ (p : ℝ) ^ 2) : False := by
  have hpR : (461 : ℝ) ≤ p := by exact_mod_cast hp461
  have h0 : 0 < H 0 := h0_pos m (by linarith) H hH hmass S hS hS2
  have hT : ∑ x, H x = H 0 + ∑ x ∈ univ.erase 0, H x :=
    (Finset.add_sum_erase _ _ (mem_univ 0)).symm
  have hμ0 : 0 ≤ ∑ x ∈ univ.erase (0 : ZMod p), H x := Finset.sum_nonneg fun x _ => hH x
  -- 각 점 상한 `H x ≤ 25 h₀ / (2p)`
  have hHx : ∀ x ∈ univ.erase (0 : ZMod p), 2 * p * H x ≤ 25 * H 0 := by
    intro x hx
    have hx0 := Finset.ne_of_mem_erase hx
    have hcv := conv_le m H S hS hS2 x hx0
    have hlow : 2 * H 0 * H x ≤ ∑ y, H y * H (x - y) := by
      have := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({0, x} : Finset (ZMod p)))
        (fun y _ _ => mul_nonneg (hH y) (hH (x - y)))
      rw [Finset.sum_pair (Ne.symm hx0)] at this
      simp only [sub_zero, sub_self] at this
      linarith
    have hT5 : ∑ y, H y ≤ 5 * H 0 := by rw [hT]; linarith
    have hT0 : 0 ≤ ∑ y, H y := Finset.sum_nonneg fun y _ => hH y
    have hTsq : (∑ y, H y) ^ 2 ≤ 25 * H 0 ^ 2 := by nlinarith
    have hp0 : (0 : ℝ) ≤ p := by positivity
    have h1 : H 0 * (2 * p * H x) ≤ H 0 * (25 * H 0) := by
      nlinarith [mul_le_mul_of_nonneg_left hlow hp0]
    exact le_of_mul_le_mul_left h1 h0
  -- Parseval: `Σ (S_a − h₀)² ≤ 50 h₀²`
  have hpar := parseval_bound H S hS
  have hsumsq : (p : ℝ) * ∑ x ∈ univ.erase (0 : ZMod p), H x ^ 2 ≤ 50 * H 0 ^ 2 := by
    have h1 : ∀ x ∈ univ.erase (0 : ZMod p), (p : ℝ) * H x ^ 2 ≤ (25 / 2 * H 0) * H x := by
      intro x hx
      have := hHx x hx
      nlinarith [hH x, mul_le_mul_of_nonneg_left this (hH x)]
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
    nlinarith [mul_le_mul_of_nonneg_left hmass h0.le]
  have hP50 : ∑ a ∈ univ.erase (0 : ZMod p), (S a - H 0) ^ 2 ≤ 50 * H 0 ^ 2 :=
    le_trans hpar hsumsq
  -- 트레이스: `h₀ ≤ (115/114) √(m+8)`
  have htr := trace_eq H S hS
  have hm8 : (0 : ℝ) ≤ m + 8 := by linarith
  have hR'sq : Real.sqrt (m + 8) ^ 2 = m + 8 := Real.sq_sqrt hm8
  have hR'0 : 0 ≤ Real.sqrt (m + 8) := Real.sqrt_nonneg _
  have hcardN : (univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]
  have hcard : ((univ.erase (0 : ZMod p)).card : ℝ) = p - 1 := by
    rw [hcardN, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
  have hsumle : ∑ a ∈ univ.erase (0 : ZMod p), S a ≤ (p - 1) * Real.sqrt (m + 8) := by
    have hSle : ∀ a ∈ univ.erase (0 : ZMod p), S a ≤ Real.sqrt (m + 8) := by
      intro a ha
      have ha0 := Finset.ne_of_mem_erase ha
      have hb : S a ^ 2 ≤ m + 8 := by rw [hS2 a ha0]; linarith [neg_two_le_theta p a]
      exact le_trans (le_abs_self _) (Real.abs_le_sqrt hb)
    have := Finset.sum_le_sum hSle
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at this
    exact this
  have h114 : 114 * H 0 ≤ 115 * Real.sqrt (m + 8) := by
    have hA : (p - 5) * H 0 ≤ (p - 1) * Real.sqrt (m + 8) := by nlinarith
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos (by linarith : (0 : ℝ) < p - 5)
        (by linarith : 0 < 114 * H 0 - 115 * Real.sqrt (m + 8)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ p - 461) hR'0]
  have hh0sq : 12996 * H 0 ^ 2 ≤ 13225 * (m + 8) := by
    have := mul_self_le_mul_self (by linarith : 0 ≤ 114 * H 0) h114
    nlinarith [hR'sq]
  have hm8' : (0 : ℝ) < m - 8 := by linarith
  have hRsq : Real.sqrt (m - 8) ^ 2 = m - 8 := Real.sq_sqrt hm8'.le
  have hR0 : 0 < Real.sqrt (m - 8) := Real.sqrt_pos.2 hm8'
  have h135 : 20 * H 0 ≤ 27 * Real.sqrt (m - 8) := by
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by linarith : 0 ≤ 27 * Real.sqrt (m - 8)) hcon
    nlinarith
  -- 음수 개수 `n⁻ ≤ 16`
  have hNbound : ((univ.erase (0 : ZMod p)).filter (fun a => S a < 0)).card ≤ 16 := by
    have hle : ∀ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => S a < 0),
        (Real.sqrt (m - 8) + H 0) ^ 2 ≤ (S a - H 0) ^ 2 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      have ha0 := Finset.ne_of_mem_erase ha.1
      have hl : m - 8 ≤ S a ^ 2 := by rw [hS2 a ha0]; linarith [theta_le p a]
      have hR : Real.sqrt (m - 8) ≤ -S a := by
        have : Real.sqrt (m - 8) ≤ |S a| := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hl
        rwa [abs_of_neg ha.2] at this
      nlinarith [mul_nonneg (by linarith : 0 ≤ -S a - Real.sqrt (m - 8))
        (by linarith : 0 ≤ Real.sqrt (m - 8) + 2 * H 0 - S a)]
    have h1 : (((univ.erase (0 : ZMod p)).filter (fun a => S a < 0)).card : ℝ) *
        (Real.sqrt (m - 8) + H 0) ^ 2 ≤
        ∑ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => S a < 0), (S a - H 0) ^ 2 := by
      have := Finset.card_nsmul_le_sum _ (fun a => (S a - H 0) ^ 2) _ hle
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ a ∈ (univ.erase (0 : ZMod p)).filter (fun a => S a < 0), (S a - H 0) ^ 2 ≤
        ∑ a ∈ univ.erase (0 : ZMod p), (S a - H 0) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun a _ _ => sq_nonneg _)
    have h3 : 50 * H 0 ^ 2 < 17 * (Real.sqrt (m - 8) + H 0) ^ 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 27 * Real.sqrt (m - 8) - 20 * H 0) hR0.le,
        mul_nonneg (by linarith : 0 ≤ 27 * Real.sqrt (m - 8) - 20 * H 0) h0.le,
        mul_pos h0 h0, mul_pos hR0 hR0, mul_pos hR0 h0]
    have h4 : (((univ.erase (0 : ZMod p)).filter (fun a => S a < 0)).card : ℝ) < 17 := by
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_le_mul_of_nonneg_right hcon (sq_nonneg (Real.sqrt (m - 8) + H 0))]
    have : ((univ.erase (0 : ZMod p)).filter (fun a => S a < 0)).card < 17 := by
      exact_mod_cast h4
    omega
  -- 부호 불일치 개수 `τ ≤ 32`
  have hM := card_mismatch_le S c hc0
  -- 곱 부등식과 수치 모순
  have hprod := prod_ineq m (by linarith) S hS2 c hc0 hc1 hc2 hN
  have hsplit : ((univ.erase (0 : ZMod p)).filter (fun a => (S a < 0 ↔ S (c * a) < 0))).card +
      ((univ.erase (0 : ZMod p)).filter (fun a => ¬(S a < 0 ↔ S (c * a) < 0))).card = p - 1 :=
    (Finset.card_filter_add_card_filter_not _).trans hcardN
  exact final_numeric m hm _ _ (by omega) (by omega) hprod

end EvenExcess2

#print axioms EvenExcess2.thmD_core
