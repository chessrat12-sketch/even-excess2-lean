import EvenExcess2.Fourier

/-!
# Harper §6 의 보조정리 (추상형, 그래프 없음)

* `Eq55 L c ρ` : (5.5) — 모든 단원 `a` 에 대해 `2c + 4 Σ_j ρ(j) ζ_L^{a j} = 0`.
* `lemma61` : 소수 p 에서 (5.5), Σρ ≤ 2c, c ≥ 1 ⇒ p ≤ 5, 그리고 p = 5 면 ρ(0) = 0.
* `lemma62` : L = 25 에서 (5.5), c ≥ 1 ⇒ ρ(5) > 0.
* `lemma63` : L = 15 에서 (5.5), Σρ ≤ 2c, ρ(5ℤ) = 0 ⇒ 3 ∤ j 이면 ρ(j) = 0.
* `lemma64` : 9 ∣ L ⇒ 어떤 R ∈ ℚ[X] 로도 Φ_L ∣ R(X³) − X − X^{L−1} 일 수 없음.
* `bridge` : D s = 2c + 4 Σ_{3∣j} ρ(j) ζ^j, s² = m − 4(ζ + ζ⁻¹), D ≠ 0, 9 ∣ L ⇒ 모순.

핵심 도구: 일반 L 의 직교성과 역변환. `F = ρ + (c/2)δ₀` 의 변환이 단원에서 0 이면
`a·t = 0` 이 아닌 `a` 에서 변환이 0 일 때 `F(y+t) = F(y)` (평행이동),
`a·u ≠ 0 ∧ a·v ≠ 0` 에서 0 일 때 `F(u+v) − F(u) − F(v) + F(0) = 0` (사각형 관계).
-/

namespace EvenExcess2

namespace Sec6

open Finset

section
variable {L : ℕ} [NeZero L]

/-- 일반 L 의 직교성. -/
lemma sum_psi_mul_gen (t : ZMod L) :
    ∑ a : ZMod L, psi L (a * t) = if t = 0 then (L : ℂ) else 0 := by
  split_ifs with ht
  · subst ht; simp [psi_zero, Finset.card_univ, ZMod.card]
  · have hprim := (zeta_isPrimitiveRoot (p := L))
    have hw : zeta L ^ t.val ≠ 1 := by
      intro h
      rw [hprim.pow_eq_one_iff_dvd] at h
      have h1 : t.val < L := ZMod.val_lt t
      have h2 : t.val ≠ 0 := (ZMod.val_ne_zero t).2 ht
      exact h2 (Nat.eq_zero_of_dvd_of_lt h h1)
    have hL : (zeta L ^ t.val) ^ L = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    calc ∑ a : ZMod L, psi L (a * t) = ∑ a : ZMod L, (zeta L ^ t.val) ^ a.val := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← zeta_pow_val_mul, ← pow_mul, Nat.mul_comm]
      _ = ∑ k ∈ range L, (zeta L ^ t.val) ^ k := sum_zmod_val (fun k => (zeta L ^ t.val) ^ k)
      _ = 0 := by rw [geom_sum_eq hw, hL, sub_self, zero_div]

/-- 실함수의 푸리에 변환. -/
noncomputable def ft (f : ZMod L → ℝ) (a : ZMod L) : ℂ := ∑ x, (f x : ℂ) * psi L (a * x)

lemma inversion (f : ZMod L → ℝ) (y : ZMod L) :
    ∑ a, ft f a * psi L (-(a * y)) = (L : ℂ) * f y := by
  unfold ft
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ x : ZMod L, ∑ a : ZMod L, (f x : ℂ) * psi L (a * x) * psi L (-(a * y))
      = (f x : ℂ) * ∑ a : ZMod L, psi L (a * (x - y)) := by
    intro x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [mul_assoc, ← psi_add]
    congr 2; ring
  simp only [h, sum_psi_mul_gen, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

lemma cast_ne_zero_L : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)

/-- 평행이동 불변. -/
lemma translate (f : ZMod L → ℝ) (t : ZMod L) (h : ∀ a, a * t ≠ 0 → ft f a = 0)
    (y : ZMod L) : f (y + t) = f y := by
  have key : (L : ℂ) * f (y + t) = (L : ℂ) * f y := by
    rw [← inversion f (y + t), ← inversion f y]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : a * t = 0
    · rw [mul_add, ha, add_zero]
    · rw [h a ha, zero_mul, zero_mul]
  have := mul_left_cancel₀ cast_ne_zero_L key
  exact_mod_cast this

/-- 사각형 관계. -/
lemma rect (f : ZMod L → ℝ) (u v : ZMod L) (h : ∀ a, a * u ≠ 0 → a * v ≠ 0 → ft f a = 0) :
    f (u + v) - f u - f v + f 0 = 0 := by
  have key : (L : ℂ) * ((f (u + v) - f u - f v + f 0 : ℝ) : ℂ) = 0 := by
    push_cast
    rw [mul_add, mul_sub, mul_sub, ← inversion f (u + v), ← inversion f u, ← inversion f v,
      ← inversion f 0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun a _ => ?_)

    by_cases hu : a * u = 0
    · rw [mul_add, hu, zero_add, mul_zero, neg_zero, psi_zero]
      ring
    · by_cases hv : a * v = 0
      · rw [mul_add, hv, add_zero, mul_zero, neg_zero, psi_zero]
        ring
      · rw [h a hu hv]
        ring
  have h2 := (mul_eq_zero.1 key).resolve_left cast_ne_zero_L
  exact_mod_cast h2

/-- `F = ρ + (c/2) δ₀`. -/
noncomputable def fF (c : ℕ) (ρ : ZMod L → ℕ) (j : ZMod L) : ℝ :=
  (ρ j : ℝ) + if j = 0 then (c : ℝ) / 2 else 0

end

/-- (5.5) : 모든 단원 `a` 에서 `2c + 4 Σ_j ρ(j) ζ_L^{a.val · j.val} = 0`. -/
def Eq55 (L : ℕ) [NeZero L] (c : ℕ) (ρ : ZMod L → ℕ) : Prop :=
  ∀ a : ZMod L, IsUnit a → (2 * c : ℂ) + 4 * ∑ j, (ρ j : ℂ) * zeta L ^ (a.val * j.val) = 0

section
variable {L : ℕ} [NeZero L]

lemma ft_fF (c : ℕ) (ρ : ZMod L → ℕ) (h : Eq55 L c ρ) (a : ZMod L) (ha : IsUnit a) :
    ft (fF c ρ) a = 0 := by
  have h1 := h a ha
  simp only [zeta_pow_val_mul] at h1
  have h2 : ft (fF c ρ) a = ∑ j, (ρ j : ℂ) * psi L (a * j) + (c : ℂ) / 2 := by
    unfold ft fF
    simp only [Complex.ofReal_add, apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_zero, psi_zero, mul_one]
  rw [h2]
  linear_combination h1 / 4

lemma fF_ne (c : ℕ) (ρ : ZMod L → ℕ) {j : ZMod L} (hj : j ≠ 0) : fF c ρ j = ρ j := by
  unfold fF; rw [if_neg hj, add_zero]

lemma fF_zero (c : ℕ) (ρ : ZMod L → ℕ) : fF c ρ 0 = ρ 0 + (c : ℝ) / 2 := by
  unfold fF; rw [if_pos rfl]

end

/-- Harper 보조정리 6.1 (추상형). -/
theorem lemma61 (p : ℕ) [Fact p.Prime] (c : ℕ) (hc : 1 ≤ c) (ρ : ZMod p → ℕ)
    (hsum : ∑ j, ρ j ≤ 2 * c) (h55 : Eq55 p c ρ) : p ≤ 5 ∧ (p = 5 → ρ 0 = 0) := by
  have hconst : ∀ j : ZMod p, fF c ρ j = fF c ρ 0 := by
    intro j
    have hu : ∀ a : ZMod p, a * j ≠ 0 → ft (fF c ρ) a = 0 := fun a ha =>
      ft_fF c ρ h55 a (Ne.isUnit (left_ne_zero_of_mul ha))
    have := translate (fF c ρ) j hu 0
    rwa [zero_add] at this
  have hj : ∀ j ∈ univ.erase (0 : ZMod p), (ρ j : ℝ) = ρ 0 + c / 2 := by
    intro j hj
    have := hconst j
    rwa [fF_ne c ρ (Finset.ne_of_mem_erase hj), fF_zero] at this
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hs : ((∑ j, ρ j : ℕ) : ℝ) ≤ 2 * c := by exact_mod_cast hsum
  push_cast at hs
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod p)), Finset.sum_congr rfl hj,
    Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
    nsmul_eq_mul, Nat.cast_sub hp1, Nat.cast_one] at hs
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ ρ 0 := Nat.cast_nonneg _
  constructor
  · by_contra hlt
    push_neg at hlt
    have h6 : (6 : ℝ) ≤ p := by exact_mod_cast hlt
    nlinarith [mul_nonneg (sub_nonneg.2 h6) (by positivity : (0 : ℝ) ≤ ρ 0 + c / 2)]
  · intro h5
    have h5' : (p : ℝ) = 5 := by exact_mod_cast h5
    rw [h5'] at hs
    have : (ρ 0 : ℝ) = 0 := by linarith
    exact_mod_cast this

/-- Harper 보조정리 6.2 (추상형): L = 25. -/
theorem lemma62 (c : ℕ) (hc : 1 ≤ c) (ρ : ZMod 25 → ℕ) (h55 : Eq55 25 c ρ) : 0 < ρ 5 := by
  have hunit : ∀ a : ZMod 25, a * 5 ≠ 0 → ∃ b, a * b = 1 := by decide
  have hu : ∀ a : ZMod 25, a * 5 ≠ 0 → ft (fF c ρ) a = 0 := fun a ha => by
    obtain ⟨b, hb⟩ := hunit a ha
    exact ft_fF c ρ h55 a (IsUnit.of_mul_eq_one b hb)
  have h := translate (fF c ρ) 5 hu 0
  have h50 : (5 : ZMod 25) ≠ 0 := by decide
  rw [zero_add, fF_ne c ρ h50, fF_zero] at h
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ ρ 0 := Nat.cast_nonneg _
  have : (0 : ℝ) < ρ 5 := by rw [h]; linarith
  exact_mod_cast this

/-- Harper 보조정리 6.3 (추상형): L = 15. -/
theorem lemma63 (c : ℕ) (ρ : ZMod 15 → ℕ) (h55 : Eq55 15 c ρ)
    (hsum : ∑ j, ρ j ≤ 2 * c) (h5 : ∀ j : ZMod 15, 5 ∣ j.val → ρ j = 0) :
    ∀ j : ZMod 15, ¬ 3 ∣ j.val → ρ j = 0 := by
  have hunit : ∀ a : ZMod 15, a * 5 ≠ 0 → a * 3 ≠ 0 → ∃ b, a * b = 1 := by decide
  have rel : ∀ u v w k l : ZMod 15, u = 5 * k → v = 3 * l → w = u + v → u ≠ 0 → v ≠ 0 →
      w ≠ 0 → (ρ w : ℝ) - ρ u - ρ v + (ρ 0 + (c : ℝ) / 2) = 0 := by
    intro u v w k l hu hv hw hu0 hv0 hw0
    have := rect (fF c ρ) u v (fun a hau hav => by
      have h1 : a * 5 ≠ 0 := fun h => hau (by rw [hu, ← mul_assoc, h, zero_mul])
      have h2 : a * 3 ≠ 0 := fun h => hav (by rw [hv, ← mul_assoc, h, zero_mul])
      obtain ⟨b, hb⟩ := hunit a h1 h2
      exact ft_fF c ρ h55 a (IsUnit.of_mul_eq_one b hb))
    rw [← hw, fF_ne c ρ hw0, fF_ne c ρ hu0, fF_ne c ρ hv0, fF_zero] at this
    exact this
  have r8 := rel 5 3 8 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r13 := rel 10 3 13 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have r11 := rel 5 6 11 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have r1 := rel 10 6 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r14 := rel 5 9 14 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have r4 := rel 10 9 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r2 := rel 5 12 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have r7 := rel 10 12 7 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
  have z0 : (ρ 0 : ℝ) = 0 := by exact_mod_cast h5 0 (by decide)
  have z5 : (ρ 5 : ℝ) = 0 := by exact_mod_cast h5 5 (by decide)
  have z10 : (ρ 10 : ℝ) = 0 := by exact_mod_cast h5 10 (by decide)
  -- 부분합 ≤ 전체합
  have hsub : ρ 1 + (ρ 2 + (ρ 3 + (ρ 4 + (ρ 6 + (ρ 7 + (ρ 8 + (ρ 9 + (ρ 11 + (ρ 12 +
      (ρ 13 + ρ 14)))))))))) ≤ 2 * c := by
    have e1 : (1 : ZMod 15) ∉ ({2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14} : Finset (ZMod 15)) := by
      decide
    have e2 : (2 : ZMod 15) ∉ ({3, 4, 6, 7, 8, 9, 11, 12, 13, 14} : Finset (ZMod 15)) := by
      decide
    have e3 : (3 : ZMod 15) ∉ ({4, 6, 7, 8, 9, 11, 12, 13, 14} : Finset (ZMod 15)) := by decide
    have e4 : (4 : ZMod 15) ∉ ({6, 7, 8, 9, 11, 12, 13, 14} : Finset (ZMod 15)) := by decide
    have e6 : (6 : ZMod 15) ∉ ({7, 8, 9, 11, 12, 13, 14} : Finset (ZMod 15)) := by decide
    have e7 : (7 : ZMod 15) ∉ ({8, 9, 11, 12, 13, 14} : Finset (ZMod 15)) := by decide
    have e8 : (8 : ZMod 15) ∉ ({9, 11, 12, 13, 14} : Finset (ZMod 15)) := by decide
    have e9 : (9 : ZMod 15) ∉ ({11, 12, 13, 14} : Finset (ZMod 15)) := by decide
    have e11 : (11 : ZMod 15) ∉ ({12, 13, 14} : Finset (ZMod 15)) := by decide
    have e12 : (12 : ZMod 15) ∉ ({13, 14} : Finset (ZMod 15)) := by decide
    have e13 : (13 : ZMod 15) ∉ ({14} : Finset (ZMod 15)) := by decide
    have hle := Finset.sum_le_sum_of_subset (f := ρ)
      (Finset.subset_univ ({1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14} : Finset (ZMod 15)))
    rw [Finset.sum_insert e1, Finset.sum_insert e2, Finset.sum_insert e3, Finset.sum_insert e4,
      Finset.sum_insert e6, Finset.sum_insert e7, Finset.sum_insert e8, Finset.sum_insert e9,
      Finset.sum_insert e11, Finset.sum_insert e12, Finset.sum_insert e13,
      Finset.sum_singleton] at hle
    exact hle.trans hsum
  have hs : ((ρ 1 + (ρ 2 + (ρ 3 + (ρ 4 + (ρ 6 + (ρ 7 + (ρ 8 + (ρ 9 + (ρ 11 + (ρ 12 +
      (ρ 13 + ρ 14))))))))))  : ℕ) : ℝ) ≤ 2 * c := by exact_mod_cast hsub
  push_cast at hs
  have n1 : (0 : ℝ) ≤ ρ 1 := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ ρ 2 := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ ρ 3 := Nat.cast_nonneg _
  have n4 : (0 : ℝ) ≤ ρ 4 := Nat.cast_nonneg _
  have n6 : (0 : ℝ) ≤ ρ 6 := Nat.cast_nonneg _
  have n7 : (0 : ℝ) ≤ ρ 7 := Nat.cast_nonneg _
  have n8 : (0 : ℝ) ≤ ρ 8 := Nat.cast_nonneg _
  have n9 : (0 : ℝ) ≤ ρ 9 := Nat.cast_nonneg _
  have n11 : (0 : ℝ) ≤ ρ 11 := Nat.cast_nonneg _
  have n12 : (0 : ℝ) ≤ ρ 12 := Nat.cast_nonneg _
  have n13 : (0 : ℝ) ≤ ρ 13 := Nat.cast_nonneg _
  have n14 : (0 : ℝ) ≤ ρ 14 := Nat.cast_nonneg _
  intro j hj
  have hmem : ∀ j : ZMod 15, ¬ 3 ∣ j.val →
      j ∈ ({1, 2, 4, 5, 7, 8, 10, 11, 13, 14} : Finset (ZMod 15)) := by decide
  have hm := hmem j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [← Nat.cast_inj (R := ℝ), Nat.cast_zero]
    linarith

open Polynomial

/-- Harper 보조정리 6.4 의 체 차수 부분 (다항식형). -/
theorem lemma64 (L : ℕ) (hL0 : 0 < L) (hL : 9 ∣ L) :
    ¬ ∃ R : ℚ[X], cyclotomic L ℚ ∣ R.comp (X ^ 3) - X - X ^ (L - 1) := by
  rintro ⟨R, Q, hQ⟩
  obtain ⟨k, rfl⟩ := hL
  have hk : 0 < k := by omega
  have root : ∀ μ : ℂ, IsPrimitiveRoot μ (9 * k) →
      aeval (μ ^ 3) R - μ - μ ^ (9 * k - 1) = 0 := by
    intro μ hμ
    have h1 : aeval μ (cyclotomic (9 * k) ℚ) = 0 := by
      rw [cyclotomic_eq_minpoly_rat hμ hL0]; exact minpoly.aeval ℚ μ
    have h2 := congrArg (aeval μ) hQ
    simp only [map_sub, map_mul, h1, zero_mul, aeval_comp, aeval_X_pow, aeval_X] at h2
    exact h2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (9 * k) :=
    ⟨_, Complex.isPrimitiveRoot_exp (9 * k) (by omega)⟩
  have hcop : Nat.Coprime (1 + 3 * k) (9 * k) := by
    apply Nat.Coprime.mul_right
    · have h3 : Nat.Coprime (1 + 3 * k) 3 :=
        (Nat.coprime_add_mul_left_left 1 3 k).2 (Nat.coprime_one_left 3)
      have h9 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h9]; exact Nat.Coprime.pow_right 2 h3
    · rw [show 1 + 3 * k = 1 + k * 3 by ring]
      exact (Nat.coprime_add_mul_left_left 1 k 3).2 (Nat.coprime_one_left k)
  have hξ := hζ.pow_of_coprime _ hcop
  have hr1 := root ζ hζ
  have hr2 := root _ hξ
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = ζ ^ (3 * k) := ⟨_, rfl⟩
  have hξ3 : (ζ ^ (1 + 3 * k)) ^ 3 = ζ ^ 3 := by
    rw [← pow_mul, show (1 + 3 * k) * 3 = 3 + 9 * k by ring, pow_add, hζ.pow_eq_one, mul_one]
  have hsplit : ζ ^ (1 + 3 * k) = ζ * ω := by rw [pow_add, pow_one, hω]
  rw [hξ3, hsplit, mul_pow] at hr2
  have h1 : 1 ≤ 9 * k := by omega
  have ha : ζ ^ (9 * k - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel h1, hζ.pow_eq_one]
  have hω3 : ω ^ 3 = 1 := by
    rw [hω, ← pow_mul, show 3 * k * 3 = 9 * k by ring, hζ.pow_eq_one]
  have hb : ω ^ (9 * k - 1) * ω = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel h1, show 9 * k = 3 * (3 * k) by ring, pow_mul, hω3,
      one_pow]
  have hω1 : ω ≠ 1 := by
    rw [hω]; exact hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have heq : ζ + ζ ^ (9 * k - 1) = ζ * ω + ζ ^ (9 * k - 1) * ω ^ (9 * k - 1) := by
    linear_combination hr2 - hr1
  have key : ζ ^ 2 * ω * (1 - ω) = 1 * (1 - ω) := by
    linear_combination (ζ * ω) * heq + (1 - ω) * ha + (ζ ^ (9 * k - 1) * ζ) * hb
  have hne : (1 - ω) ≠ 0 := sub_ne_zero.2 (Ne.symm hω1)
  have key2 : ζ ^ (2 + 3 * k) = 1 := by
    rw [pow_add, ← hω]; exact mul_right_cancel₀ hne key
  rw [hζ.pow_eq_one_iff_dvd] at key2
  have := Nat.le_of_dvd (by omega) key2
  omega

/-- 다리: 9 ∣ L 에서 `D s = 2c + 4 Σ_{3∣j} ρ(j) ζ^j`, `s² = m − 4(ζ + ζ⁻¹)`, `D ≠ 0` 은 모순. -/
theorem bridge (L : ℕ) [NeZero L] (hL : 9 ∣ L) (c : ℕ) (ρ : ZMod L → ℕ) (m D : ℚ)
    (hD : D ≠ 0) (s : ℂ)
    (hs : (D : ℂ) * s = 2 * c + 4 * ∑ j ∈ univ.filter (fun j : ZMod L => 3 ∣ j.val),
      (ρ j : ℂ) * zeta L ^ j.val)
    (hs2 : s ^ 2 = m - 4 * (zeta L + (zeta L)⁻¹)) : False := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  apply lemma64 L hL0 hL
  let P : ℚ[X] := C (2 * c : ℚ) + C 4 *
    ∑ j ∈ univ.filter (fun j : ZMod L => 3 ∣ j.val), C (ρ j : ℚ) * X ^ (j.val / 3)
  refine ⟨C (m / 4) - C (1 / (4 * D ^ 2)) * P ^ 2, ?_⟩
  have hζ : IsPrimitiveRoot (zeta L) L := zeta_isPrimitiveRoot
  rw [cyclotomic_eq_minpoly_rat hζ hL0]
  apply minpoly.dvd
  have hP : aeval (zeta L ^ 3) P = (D : ℂ) * s := by
    rw [hs]
    simp only [P, map_add, map_mul, map_sum, aeval_C, aeval_X_pow, eq_ratCast]
    push_cast
    congr 2
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [← pow_mul, Nat.mul_div_cancel' (Finset.mem_filter.1 hj).2]
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hζ0 : zeta L ≠ 0 := hζ.ne_zero (NeZero.ne L)
  have hinv : zeta L ^ (L - 1) = (zeta L)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hL0, hζ.pow_eq_one]
  have h1 : ((1 / (4 * D ^ 2) : ℚ) : ℂ) * ((D : ℂ) * s) ^ 2 = s ^ 2 / 4 := by
    push_cast
    field_simp
  simp only [map_sub, map_mul, map_pow, aeval_comp, aeval_X_pow, aeval_X, aeval_C,
    eq_ratCast, hP]
  rw [h1, hinv]
  push_cast
  linear_combination (-1 / 4 : ℂ) * hs2

end Sec6

end EvenExcess2

#print axioms EvenExcess2.Sec6.lemma61
#print axioms EvenExcess2.Sec6.lemma62
#print axioms EvenExcess2.Sec6.lemma63
#print axioms EvenExcess2.Sec6.lemma64
#print axioms EvenExcess2.Sec6.bridge
