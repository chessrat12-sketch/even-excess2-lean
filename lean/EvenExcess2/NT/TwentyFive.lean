import EvenExcess2.NT.TwoAdic

/-!
# `L = 25` 는 분할되지 않는다 (`m ≥ 21`)

* 분할이면 `s = S(λ)` (`S ∈ ℤ[X]`, `s` 실수) 이고 모든 켤레에서 `S(λ_j)² = m − 4λ_j`.
* `λ_25` 의 최소다항식 `Ψ = X¹⁰ − 10X⁸ + 35X⁶ + X⁵ − 50X⁴ − 5X³ + 25X² + 5X − 1` 의 근은
  `λ_j = 2cos(2πj/25)` (`j ∈ {1,2,3,4,6,7,8,9,11,12}`) 이고 서로 다르다.
* `N := Res(Ψ, S) = ∏_j S(λ_j) ∈ ℤ` 이고 `N² = ∏_j (m − 4λ_j) = 4¹⁰ Ψ(m/4) = W² + 1024W − 1024²`,
  `W = m⁵ − 80m³ + 1280m`.
* `m ≥ 21` 이면 `(W + 511)² < W² + 1024W − 1024² < (W + 512)²` — 제곱수가 아니다.
-/

namespace EvenExcess2

namespace TwentyFive

open Polynomial Finset

/-- 분할 ⇒ 실수 부분환의 제곱근: `Φ_L ∣ S(λ)² − m + 4λ` (`λ = X + X^{L−1}`). -/
theorem exists_S_of_split {L : ℕ} (hL : 3 ≤ L) (m : ℤ) (hm : 8 < m) (h : SqModCyclo L m) :
    ∃ S : ℤ[X], cyclotomic L ℤ ∣
      (S.comp (X + X ^ (L - 1))) ^ 2 - C m + 4 * (X + X ^ (L - 1)) := by
  obtain ⟨P, hP⟩ := h
  haveI : NeZero L := ⟨by omega⟩
  set ζ := zeta L with hζdef
  have hprim : IsPrimitiveRoot ζ L := zeta_isPrimitiveRoot
  have hz : ζ ≠ 0 := hprim.ne_zero (by omega)
  have hzL : ζ ^ L = 1 := hprim.pow_eq_one
  have hinv : ζ ^ (L - 1) = ζ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hzL]
  have hnorm : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hzL (by omega)
  have hconj : (starRingEnd ℂ) ζ = ζ⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  have hroot : aeval ζ (cyclotomic L ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
    exact hprim
  have hs : (aeval ζ P) ^ 2 = (m : ℂ) - 4 * (ζ + ζ⁻¹) := by
    obtain ⟨G, hG⟩ := hP
    have := congrArg (aeval ζ) hG
    rw [map_mul, hroot, zero_mul] at this
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat,
      eq_intCast, map_intCast] at this
    rw [hinv] at this
    linear_combination this
  have hlre : ζ + ζ⁻¹ = ((2 * ζ.re : ℝ) : ℂ) := by
    rw [← hconj, Complex.add_conj]
  have hsreal : (starRingEnd ℂ) (aeval ζ P) = aeval ζ P := by
    refine TwoAdic.conj_eq_of_sq_pos _ ((m : ℝ) - 4 * (2 * ζ.re)) ?_ ?_
    · have h1 : ζ.re ≤ 1 := by have := Complex.re_le_norm ζ; rwa [hnorm] at this
      have h2 : (8 : ℝ) < m := by exact_mod_cast hm
      linarith
    · rw [hs, hlre]; push_cast; ring
  obtain ⟨A, B, hAB⟩ := Bridge.poly_decomp ζ hz P
  have hlam : (starRingEnd ℂ) (ζ + ζ⁻¹) = ζ + ζ⁻¹ := by
    rw [map_add, hconj, map_inv₀, hconj, inv_inv, add_comm]
  have hne : ζ - ζ⁻¹ ≠ 0 := by
    intro h0
    have h2 : ζ ^ 2 = 1 := by
      have : ζ = ζ⁻¹ := sub_eq_zero.1 h0
      rw [sq]; nth_rewrite 2 [this]; exact mul_inv_cancel₀ hz
    exact hprim.pow_ne_one_of_pos_of_lt two_ne_zero (by omega) h2
  have hB : aeval (ζ + ζ⁻¹) B = 0 := by
    have h1 := hsreal
    rw [hAB, map_add, map_mul, Bridge.aeval_conj, Bridge.aeval_conj, hlam, hconj] at h1
    have : aeval (ζ + ζ⁻¹) B * (ζ - ζ⁻¹) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_right hne
  have hsA : aeval ζ P = aeval (ζ + ζ⁻¹) A := by rw [hAB, hB, zero_mul, add_zero]
  refine ⟨A, ?_⟩
  rw [cyclotomic_eq_minpoly hprim (by omega)]
  refine minpoly.isIntegrallyClosed_dvd (hprim.isIntegral (by omega)) ?_
  simp only [map_add, map_sub, map_mul, map_pow, aeval_comp, aeval_X, map_ofNat,
    eq_intCast, map_intCast]
  rw [hinv, ← hsA, hs]
  ring

/-! ## `Ψ = minpoly(λ_25)` -/

/-- `λ_25 = 2cos(2π/25)` 의 최소다항식. -/
noncomputable def Ψ : ℤ[X] :=
  X ^ 10 - 10 * X ^ 8 + 35 * X ^ 6 + X ^ 5 - 50 * X ^ 4 - 5 * X ^ 3 + 25 * X ^ 2 + 5 * X - 1

lemma aeval_Ψ {A : Type*} [CommRing A] (y : A) :
    aeval y Ψ = y ^ 10 - 10 * y ^ 8 + 35 * y ^ 6 + y ^ 5 - 50 * y ^ 4 - 5 * y ^ 3 + 25 * y ^ 2
      + 5 * y - 1 := by
  simp only [Ψ, map_sub, map_add, map_mul, map_pow, aeval_X, map_one, map_ofNat]

/-- `z¹⁰ Ψ(z + z⁻¹) = Φ_25(z)`. -/
lemma Ψ_cyclo (z : ℂ) (hz : z ≠ 0) :
    z ^ 10 * aeval (z + z⁻¹) Ψ = 1 + z ^ 5 + z ^ 10 + z ^ 15 + z ^ 20 := by
  rw [aeval_Ψ]
  field_simp
  ring

/-- 켤레들의 첨자. -/
def J : Finset ℕ := {1, 2, 3, 4, 6, 7, 8, 9, 11, 12}

lemma mem_J {j : ℕ} (hj : j ∈ J) : 0 < j ∧ j ≤ 12 ∧ Nat.Coprime j 25 := by
  simp only [J, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- `λ_j = 2cos(2πj/25)`. -/
noncomputable def lam (j : ℕ) : ℂ := ((2 * Real.cos (2 * Real.pi * j / 25) : ℝ) : ℂ)

lemma lam_eq (j : ℕ) : lam j = zeta 25 ^ j + (zeta 25 ^ j)⁻¹ := by
  have h1 : zeta 25 ^ j = Complex.exp (↑(2 * Real.pi * j / 25) * Complex.I) := by
    unfold zeta
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [h1, ← Complex.exp_neg, lam]
  push_cast
  rw [Complex.two_cos, neg_mul]

lemma lam_injOn : Set.InjOn lam J := by
  intro i hi j hj hij
  have hi' := mem_J hi
  have hj' := mem_J hj
  simp only [lam] at hij
  have h := Complex.ofReal_injective hij
  have hcos : Real.cos (2 * Real.pi * i / 25) = Real.cos (2 * Real.pi * j / 25) := by linarith
  have hπ := Real.pi_pos
  have hmem : ∀ k : ℕ, k ≤ 12 → 2 * Real.pi * k / 25 ∈ Set.Icc 0 Real.pi := by
    intro k hk
    have hk' : (k : ℝ) ≤ 12 := by exact_mod_cast hk
    constructor
    · positivity
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
  have := Real.injOn_cos (hmem i hi'.2.1) (hmem j hj'.2.1) hcos
  have h2 : (i : ℝ) = j := by
    field_simp at this
    nlinarith [this]
  exact_mod_cast h2

lemma Ψ_root {j : ℕ} (hj : j ∈ J) : aeval (lam j) Ψ = 0 := by
  have hj' := mem_J hj
  have hprim : IsPrimitiveRoot (zeta 25 ^ j) 25 :=
    (zeta_isPrimitiveRoot (p := 25)).pow_of_coprime j hj'.2.2
  have hz : zeta 25 ^ j ≠ 0 := hprim.ne_zero (by norm_num)
  have hc := Ψ_cyclo _ hz
  have h0 : 1 + (zeta 25 ^ j) ^ 5 + (zeta 25 ^ j) ^ 10 + (zeta 25 ^ j) ^ 15 +
      (zeta 25 ^ j) ^ 20 = 0 := by
    have hr : aeval (zeta 25 ^ j) (cyclotomic 25 ℤ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
      exact hprim
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [show (25 : ℕ) = 5 ^ (1 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum (by norm_num),
      map_sum] at hr
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_pow, aeval_X] at hr
    linear_combination hr
  rw [h0] at hc
  rw [lam_eq]
  exact (mul_eq_zero.1 hc).resolve_left (pow_ne_zero _ hz)

lemma Ψ_monic : Ψ.Monic := by
  unfold Ψ; monicity!

lemma Ψ_natDegree : Ψ.natDegree = 10 := by
  unfold Ψ; compute_degree!

lemma Ψ_map_ne : Ψ.map (Int.castRingHom ℂ) ≠ 0 := (Ψ_monic.map _).ne_zero

/-- `Ψ` 의 복소 근은 정확히 `λ_j` (`j ∈ J`). -/
lemma Ψ_roots : (Ψ.map (Int.castRingHom ℂ)).roots = J.val.map lam := by
  have hnd : (J.val.map lam).Nodup := Multiset.Nodup.map_on (fun i hi j hj h => lam_injOn hi hj h)
    J.nodup
  have hle : J.val.map lam ≤ (Ψ.map (Int.castRingHom ℂ)).roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    rw [mem_roots Ψ_map_ne, IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
    exact Ψ_root hj
  refine (Multiset.eq_of_le_of_card_le hle ?_).symm
  calc Multiset.card (Ψ.map (Int.castRingHom ℂ)).roots ≤ (Ψ.map (Int.castRingHom ℂ)).natDegree :=
        card_roots' _
    _ = 10 := by rw [Ψ_monic.natDegree_map, Ψ_natDegree]
    _ = Multiset.card (J.val.map lam) := by simp [J]

/-- `N = Res(Ψ, S) = ∏_j S(λ_j)` 는 정수. -/
lemma prod_S_int (S : ℤ[X]) : ∃ N : ℤ, ∏ j ∈ J, aeval (lam j) S = N := by
  refine ⟨resultant Ψ S 10 S.natDegree, ?_⟩
  have h1 := resultant_map_map Ψ S 10 S.natDegree (Int.castRingHom ℂ)
  have h2 := resultant_eq_prod_eval (Ψ.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ))
    S.natDegree natDegree_map_le (IsAlgClosed.splits _)
  rw [Ψ_monic.natDegree_map, Ψ_natDegree, h1, (Ψ_monic.map _).leadingCoeff, one_pow, one_mul,
    Ψ_roots, Multiset.map_map, eq_intCast] at h2
  rw [h2]
  rw [Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

/-- `∏_j (y − λ_j) = Ψ(y)`. -/
lemma prod_sub_lam (y : ℂ) : ∏ j ∈ J, (y - lam j) = aeval y Ψ := by
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Ψ_monic.map (Int.castRingHom ℂ))
    (by rw [Ψ_roots, Ψ_monic.natDegree_map, Ψ_natDegree]; simp [J])
  have he := congrArg (eval y) h
  rw [eval_multiset_prod, Ψ_roots, Multiset.map_map, Multiset.map_map] at he
  rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, ← he, Finset.prod_eq_multiset_prod]
  congr 1
  refine Multiset.map_congr rfl fun j _ => ?_
  simp

/-- **`L = 25` 는 분할되지 않는다** (`m ≥ 21`). -/
theorem not_split_25 (m : ℤ) (hm : 21 ≤ m) : ¬ SqModCyclo 25 m := by
  intro hsplit
  obtain ⟨S, hS⟩ := exists_S_of_split (L := 25) (by norm_num) m (by omega) hsplit
  -- 켤레마다 S(λ_j)² = m − 4λ_j
  have hconj : ∀ j ∈ J, (aeval (lam j) S) ^ 2 = (m : ℂ) - 4 * lam j := by
    intro j hj
    have hj' := mem_J hj
    have hprim : IsPrimitiveRoot (zeta 25 ^ j) 25 :=
      (zeta_isPrimitiveRoot (p := 25)).pow_of_coprime j hj'.2.2
    have hz : zeta 25 ^ j ≠ 0 := hprim.ne_zero (by norm_num)
    have hr : aeval (zeta 25 ^ j) (cyclotomic 25 ℤ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
      exact hprim
    have hinv : (zeta 25 ^ j) ^ (25 - 1) = (zeta 25 ^ j)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, show 25 - 1 + 1 = 25 by norm_num, hprim.pow_eq_one]
    obtain ⟨G, hG⟩ := hS
    have := congrArg (aeval (zeta 25 ^ j)) hG
    rw [map_mul, hr, zero_mul] at this
    simp only [map_add, map_sub, map_mul, map_pow, aeval_comp, aeval_X, map_ofNat,
      eq_intCast, map_intCast] at this
    rw [hinv, ← lam_eq] at this
    linear_combination this
  obtain ⟨N, hN⟩ := prod_S_int S
  have hsq : ((N : ℂ)) ^ 2 = ∏ j ∈ J, ((m : ℂ) - 4 * lam j) := by
    rw [← hN, ← Finset.prod_pow]
    exact Finset.prod_congr rfl hconj
  have hprod : ∏ j ∈ J, ((m : ℂ) - 4 * lam j) = 4 ^ 10 * aeval ((m : ℂ) / 4) Ψ := by
    rw [← prod_sub_lam]
    have : ∀ j ∈ J, (m : ℂ) - 4 * lam j = 4 * ((m : ℂ) / 4 - lam j) := by
      intro j _; ring
    rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    simp [J]
  set W : ℤ := m ^ 5 - 80 * m ^ 3 + 1280 * m with hW
  have hN2 : N ^ 2 = W ^ 2 + 1024 * W - 1024 ^ 2 := by
    have h : ((N ^ 2 : ℤ) : ℂ) = ((W ^ 2 + 1024 * W - 1024 ^ 2 : ℤ) : ℂ) := by
      push_cast
      rw [hsq, hprod, aeval_Ψ, hW]
      push_cast
      ring
    exact_mod_cast h
  -- W 는 크다
  have hWbig : 654849 ≤ W := by
    have h1 : (21 : ℤ) ^ 2 ≤ m ^ 2 := by nlinarith
    have h2 : 361 * 441 ≤ m ^ 2 * (m ^ 2 - 80) := by nlinarith
    have h3 : W = m * (m ^ 2 * (m ^ 2 - 80)) + 1280 * m := by rw [hW]; ring
    nlinarith
  -- (W+511)² < N² < (W+512)²
  have hlo : (W + 511) ^ 2 < N ^ 2 := by rw [hN2]; nlinarith
  have hhi : N ^ 2 < (W + 512) ^ 2 := by rw [hN2]; nlinarith
  have habs : |N| ^ 2 = N ^ 2 := sq_abs N
  have ha0 : 0 ≤ |N| := abs_nonneg N
  rcases le_or_gt |N| (W + 511) with h | h
  · have : |N| ^ 2 ≤ (W + 511) ^ 2 := pow_le_pow_left₀ ha0 h 2
    linarith
  · have h' : W + 512 ≤ |N| := by omega
    have : (W + 512) ^ 2 ≤ |N| ^ 2 := pow_le_pow_left₀ (by omega) h' 2
    linarith

end TwentyFive

end EvenExcess2
