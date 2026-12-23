import EvenExcess2.Defs

/-!
# ZMod p 위 유한 푸리에 기초 (정리 D 용)

* `psi p x = ζ^{x.val}` : 덧셈 지표.
* 직교성, 역변환 꼴의 합 (트레이스, 합성곱, Parseval).
* 곱 항등식 `∏_{a≠0} |θ(ca) − θ(a)| = p²` (c ≠ ±1).
-/

namespace EvenExcess2

open Finset Complex

/-- 덧셈 지표 `ψ(x) = ζ^{x.val}`. -/
noncomputable def psi (p : ℕ) (x : ZMod p) : ℂ := zeta p ^ x.val

lemma theta_le (p : ℕ) (a : ZMod p) : theta p a ≤ 2 := by
  unfold theta; linarith [Real.cos_le_one (2 * Real.pi * (a.val : ℝ) / p)]

lemma neg_two_le_theta (p : ℕ) (a : ZMod p) : -2 ≤ theta p a := by
  unfold theta; linarith [Real.neg_one_le_cos (2 * Real.pi * (a.val : ℝ) / p)]

section
variable {p : ℕ} [NeZero p]

lemma zeta_isPrimitiveRoot : IsPrimitiveRoot (zeta p) p :=
  Complex.isPrimitiveRoot_exp p (NeZero.ne p)

lemma zeta_pow_mod (n : ℕ) : zeta p ^ (n % p) = zeta p ^ n := by
  have h := (zeta_isPrimitiveRoot (p := p)).pow_eq_one
  calc zeta p ^ (n % p) = zeta p ^ (n % p) * (zeta p ^ p) ^ (n / p) := by
        rw [h, one_pow, mul_one]
    _ = zeta p ^ n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma psi_add (x y : ZMod p) : psi p (x + y) = psi p x * psi p y := by
  unfold psi; rw [ZMod.val_add, zeta_pow_mod, pow_add]

lemma psi_zero : psi p 0 = 1 := by simp [psi, ZMod.val_zero]

lemma zeta_pow_val_mul (a x : ZMod p) : zeta p ^ (a.val * x.val) = psi p (a * x) := by
  unfold psi; rw [ZMod.val_mul, zeta_pow_mod]

lemma psi_neg_mul_self (x : ZMod p) : psi p (-x) * psi p x = 1 := by
  rw [← psi_add, neg_add_cancel, psi_zero]

lemma psi_neg (x : ZMod p) : psi p (-x) = (psi p x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (psi_neg_mul_self x)

lemma psi_pow_p (x : ZMod p) : psi p x ^ p = 1 := by
  unfold psi
  rw [← pow_mul, mul_comm, pow_mul, (zeta_isPrimitiveRoot (p := p)).pow_eq_one, one_pow]

lemma norm_psi (x : ZMod p) : ‖psi p x‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (psi_pow_p x) (NeZero.ne p)

lemma conj_psi (x : ZMod p) : (starRingEnd ℂ) (psi p x) = psi p (-x) := by
  have h1 : psi p x * (starRingEnd ℂ) (psi p x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_psi]; simp
  rw [psi_neg]
  exact eq_inv_of_mul_eq_one_right h1

lemma psi_eq_exp (x : ZMod p) :
    psi p x = Complex.exp (↑(2 * Real.pi * (x.val : ℝ) / p) * I) := by
  unfold psi zeta
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

lemma theta_eq (a : ZMod p) : (theta p a : ℂ) = psi p a + psi p (-a) := by
  rw [psi_neg, psi_eq_exp, ← Complex.exp_neg]
  have : (theta p a : ℂ) = 2 * Complex.cos (↑(2 * Real.pi * (a.val : ℝ) / p)) := by
    simp only [theta]; push_cast; try ring
  rw [this, Complex.two_cos, neg_mul]

lemma sum_zmod_val (g : ℕ → ℂ) : ∑ a : ZMod p, g a.val = ∑ k ∈ range p, g k := by
  refine Finset.sum_nbij' (fun a => a.val) (fun k => (k : ZMod p)) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact mem_range.2 (ZMod.val_lt a)
  · intro k _; exact mem_univ _
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro k hk; exact ZMod.val_cast_of_lt (mem_range.1 hk)
  · intro a _; rfl

lemma fhat_eq (H : ZMod p → ℝ) (a : ZMod p) :
    fhat H a = ∑ x, (H x : ℂ) * psi p (a * x) := by
  unfold fhat; simp only [zeta_pow_val_mul]

lemma fhat_zero (H : ZMod p → ℝ) : fhat H 0 = ∑ x, (H x : ℂ) := by
  rw [fhat_eq]; simp [psi_zero]

end

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_psi : ∑ a : ZMod p, psi p a = 0 := by
  calc ∑ a : ZMod p, psi p a = ∑ k ∈ range p, zeta p ^ k := sum_zmod_val (fun k => zeta p ^ k)
    _ = 0 := (zeta_isPrimitiveRoot (p := p)).geom_sum_eq_zero hp.out.one_lt

lemma sum_psi_mul (t : ZMod p) :
    ∑ a : ZMod p, psi p (a * t) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with ht
  · subst ht; simp [psi_zero, Finset.card_univ, ZMod.card]
  · rw [Fintype.sum_bijective (· * t) (mulRight_bijective₀ t ht) (fun a => psi p (a * t))
      (psi p) (fun _ => rfl)]
    exact sum_psi

lemma sum_psi_mul_nonneg (t : ZMod p) :
    ∃ r : ℝ, 0 ≤ r ∧ ∑ a : ZMod p, psi p (a * t) = (r : ℂ) := by
  rw [sum_psi_mul]
  split_ifs
  · exact ⟨p, Nat.cast_nonneg _, by simp⟩
  · exact ⟨0, le_refl _, by simp⟩

/-- 트레이스: `Σ_a Ĥ(a) = p·H(0)`. -/
lemma sum_fhat (H : ZMod p → ℝ) : ∑ a, fhat H a = (p : ℂ) * H 0 := by
  simp only [fhat_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_psi_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring

/-- Parseval (실함수). -/
lemma parseval (F : ZMod p → ℝ) :
    ∑ a, fhat F a * (starRingEnd ℂ) (fhat F a) = (p : ℂ) * ∑ x, ((F x : ℂ)) ^ 2 := by
  have hc : ∀ a, (starRingEnd ℂ) (fhat F a) = ∑ y, (F y : ℂ) * psi p (-(a * y)) := by
    intro a
    rw [fhat_eq, map_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, conj_psi]
  have e1 : ∀ a, fhat F a * (starRingEnd ℂ) (fhat F a) =
      ∑ x, ∑ y, (F x : ℂ) * F y * psi p (a * (x - y)) := by
    intro a
    rw [hc, fhat_eq, Finset.sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [show a * (x - y) = a * x + -(a * y) by ring, psi_add]
    ring
  calc ∑ a, fhat F a * (starRingEnd ℂ) (fhat F a)
      = ∑ a, ∑ x, ∑ y, (F x : ℂ) * F y * psi p (a * (x - y)) := sum_congr rfl fun a _ => e1 a
    _ = ∑ x, ∑ a, ∑ y, (F x : ℂ) * F y * psi p (a * (x - y)) := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ a, (F x : ℂ) * F y * psi p (a * (x - y)) :=
        sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, (F x : ℂ) * F y * (if x - y = 0 then (p : ℂ) else 0) := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum, sum_psi_mul]
    _ = (p : ℂ) * ∑ x, ((F x : ℂ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        ring

/-- 합성곱: `Σ_a Ĥ(a)² ψ(−ax) = p · Σ_y H(y) H(x−y)`. -/
lemma conv_formula (H : ZMod p → ℝ) (x : ZMod p) :
    ∑ a, (fhat H a) ^ 2 * psi p (-(a * x)) = (p : ℂ) * ∑ y, (H y : ℂ) * H (x - y) := by
  have e1 : ∀ a, (fhat H a) ^ 2 * psi p (-(a * x)) =
      ∑ y, ∑ z, (H y : ℂ) * H z * psi p (a * (y + z - x)) := by
    intro a
    rw [fhat_eq, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [show a * (y + z - x) = a * y + a * z + -(a * x) by ring, psi_add, psi_add]
    ring
  calc ∑ a, (fhat H a) ^ 2 * psi p (-(a * x))
      = ∑ a, ∑ y, ∑ z, (H y : ℂ) * H z * psi p (a * (y + z - x)) :=
        sum_congr rfl fun a _ => e1 a
    _ = ∑ y, ∑ a, ∑ z, (H y : ℂ) * H z * psi p (a * (y + z - x)) := Finset.sum_comm
    _ = ∑ y, ∑ z, ∑ a, (H y : ℂ) * H z * psi p (a * (y + z - x)) :=
        sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ y, ∑ z, (H y : ℂ) * H z * (if y + z - x = 0 then (p : ℂ) else 0) := by
        refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
        rw [← Finset.mul_sum, sum_psi_mul]
    _ = (p : ℂ) * ∑ y, (H y : ℂ) * H (x - y) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun y _ => ?_
        have hz : ∀ z : ZMod p, (y + z - x = 0) ↔ (z = x - y) := by
          intro z; constructor <;> intro h <;> linear_combination h
        simp only [hz, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring

/-- `∏_{a≠0} (1 − ζ^a) = p` (원분다항식 `Φ_p(1) = p`). -/
lemma prod_one_sub_psi : ∏ a ∈ univ.erase (0 : ZMod p), (1 - psi p a) = p := by
  have hζ : IsPrimitiveRoot (zeta p) p := zeta_isPrimitiveRoot
  have hp0 : 0 < p := hp.out.pos
  have h1 : ∏ a ∈ univ.erase (0 : ZMod p), (1 - psi p a) =
      ∏ μ ∈ primitiveRoots p ℂ, (1 - μ) := by
    refine Finset.prod_nbij (fun a => psi p a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [mem_primitiveRoots hp0]
      refine hζ.pow_of_coprime _ ?_
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
      intro hd
      have h0 : a.val ≠ 0 := (ZMod.val_ne_zero a).2 (Finset.ne_of_mem_erase ha)
      exact h0 (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a))
    · intro a _ b _ hab
      exact ZMod.val_injective p (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab)
    · intro μ hμ
      have hμ' : IsPrimitiveRoot μ p := (mem_primitiveRoots hp0).1 (Finset.mem_coe.1 hμ)
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ'.pow_eq_one
      refine ⟨(i : ZMod p), ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro h0
        have hi0 : i = 0 := by
          have := congrArg ZMod.val h0
          rwa [ZMod.val_cast_of_lt hi, ZMod.val_zero] at this
        subst hi0
        exact hμ'.ne_one hp.out.one_lt (pow_zero _)
      · show zeta p ^ (i : ZMod p).val = zeta p ^ i
        rw [ZMod.val_cast_of_lt hi]
    · intro a _; rfl
  rw [h1]
  have h2 := congrArg (Polynomial.eval (1 : ℂ))
    (Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ)
  rw [Polynomial.eval_one_cyclotomic_prime, Polynomial.eval_prod] at h2
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
  exact h2.symm

lemma prod_one_sub_psi_mul (k : ZMod p) (hk : k ≠ 0) :
    ∏ a ∈ univ.erase (0 : ZMod p), (1 - psi p (k * a)) = p := by
  rw [← prod_one_sub_psi (p := p)]
  refine Finset.prod_nbij' (fun a => k * a) (fun b => k⁻¹ * b) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_erase] at ha ⊢
    exact ⟨mul_ne_zero hk ha.1, Finset.mem_univ _⟩
  · intro b hb
    rw [Finset.mem_erase] at hb ⊢
    exact ⟨mul_ne_zero (inv_ne_zero hk) hb.1, Finset.mem_univ _⟩
  · intro a _; exact inv_mul_cancel_left₀ hk a
  · intro b _; exact mul_inv_cancel_left₀ hk b
  · intro a _; rfl

lemma theta_sub_eq (c a : ZMod p) :
    ((theta p (c * a) - theta p a : ℝ) : ℂ) =
      psi p (-(c * a)) * (psi p ((c - 1) * a) - 1) * (psi p ((c + 1) * a) - 1) := by
  push_cast
  rw [theta_eq, theta_eq]
  have h1 : psi p (-(c * a)) * psi p ((c - 1) * a) * psi p ((c + 1) * a) = psi p (c * a) := by
    rw [← psi_add, ← psi_add]; congr 1; ring
  have h2 : psi p (-(c * a)) * psi p ((c - 1) * a) = psi p (-a) := by
    rw [← psi_add]; congr 1; ring
  have h3 : psi p (-(c * a)) * psi p ((c + 1) * a) = psi p a := by
    rw [← psi_add]; congr 1; ring
  linear_combination -h1 + h2 + h3

/-- 곱 항등식: `c ≠ ±1` 이면 `∏_{a≠0} |θ(ca) − θ(a)| = p²`. -/
lemma prod_abs_theta_sub (c : ZMod p) (hc1 : c ≠ 1) (hc2 : c ≠ -1) :
    ∏ a ∈ univ.erase (0 : ZMod p), |theta p (c * a) - theta p a| = (p : ℝ) ^ 2 := by
  have hk1 : c - 1 ≠ 0 := sub_ne_zero.2 hc1
  have hk2 : c + 1 ≠ 0 := by
    intro h; apply hc2; linear_combination h
  have key : ∀ a, |theta p (c * a) - theta p a| =
      ‖1 - psi p ((c - 1) * a)‖ * ‖1 - psi p ((c + 1) * a)‖ := by
    intro a
    rw [← Real.norm_eq_abs, ← Complex.norm_real, theta_sub_eq, norm_mul, norm_mul, norm_psi,
      one_mul, norm_sub_rev (psi p ((c - 1) * a)) 1, norm_sub_rev (psi p ((c + 1) * a)) 1]
  simp only [key]
  rw [Finset.prod_mul_distrib, ← norm_prod, ← norm_prod, prod_one_sub_psi_mul _ hk1,
    prod_one_sub_psi_mul _ hk2, Complex.norm_natCast]
  ring

end

end EvenExcess2
