import EvenExcess2.NT.Bridge

/-!
# 짝수 k 의 2진 조건: 매끄러운 `L` 의 비분할

`m ≡ 5 (mod 8)` (짝수 k, `m = 4k − 3`) 이고 `m > 8` 일 때.


* 일반 `L ≥ 3`: `m − 4λ_L = s²` 이면 `t = (s − 1)/2 ∈ ℤ[λ_L]` 이고 `t² + t = q − λ_L`
  (`q = (m − 1)/4` 홀수). 이것을 정수 다항식 꼴 `Φ_L ∣ Q(λ)² + Q(λ) − q + λ` 로 얻는다.
* 표수 2 의 환 `A` 와 `Φ_L(ω) = 0` 인 `ω` 가 있고, `μ = ω + ω^{L−1}` 이
  `μ^{2^f} = μ`, `T(1 + μ) = 1` (`T(y) = Σ_{i<f} y^{2^i}`) 을 만족하면 모순 (아르틴–슈라이어).
* 적용: `L = 2^a·5`, `L = 2^a·15` (a ≥ 0).
-/

namespace EvenExcess2

namespace TwoAdic

open Polynomial Finset
open scoped IntermediateField

/-! ## 일반 `L`: 정수환과 실수성 -/

lemma aeval_ringHom {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (x : A) (Q : ℤ[X]) :
    φ (aeval x Q) = aeval (φ x) Q := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

lemma aeval_ringHom_zmod {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod 2) A]
    [Algebra (ZMod 2) B] (φ : A →+* B) (x : A) (Q : (ZMod 2)[X]) :
    φ (aeval x Q) = aeval (φ x) Q := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  exact RingHom.ext_zmod _ _

/-- 정수환 `𝓞(ℚ(ζ_L)) = ℤ[ζ_L]` (일반 `L`). -/
lemma exists_poly_of_isIntegral {L : ℕ} [NeZero L] (β : ℤ[X]) (D : ℤ) (hD : D ≠ 0) (s : ℂ)
    (hs : (D : ℂ) * s = aeval (zeta L) β) (hint : IsIntegral ℤ s) :
    ∃ R : ℤ[X], s = aeval (zeta L) R := by
  have : IsCyclotomicExtension {L} ℚ ℚ⟮zeta L⟯ :=
    (zeta_isPrimitiveRoot (p := L)).intermediateField_adjoin_isCyclotomicExtension ℚ
  set ζK : ℚ⟮zeta L⟯ := IntermediateField.AdjoinSimple.gen ℚ (zeta L) with hζK
  have hgen : algebraMap ℚ⟮zeta L⟯ ℂ ζK = zeta L :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ _
  have hprim : IsPrimitiveRoot ζK L := by
    have h := (zeta_isPrimitiveRoot (p := L))
    rw [← hgen] at h
    exact (IsPrimitiveRoot.map_iff_of_injective (algebraMap ℚ⟮zeta L⟯ ℂ).injective).1 h
  set sK : ℚ⟮zeta L⟯ := aeval ζK β / (D : ℚ⟮zeta L⟯) with hsKdef
  have hDc : (D : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD
  have hsK : algebraMap ℚ⟮zeta L⟯ ℂ sK = s := by
    rw [hsKdef, map_div₀, map_intCast, ← aeval_algebraMap_apply, hgen, ← hs]
    field_simp
  have hintK : IsIntegral ℤ sK := by
    rw [← isIntegral_algebraMap_iff (B := ℂ), hsK]; exact hint
  obtain ⟨y, hy⟩ :=
    (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hprim).isIntegral_iff.1 hintK
  have hy2 : (y : ℚ⟮zeta L⟯) ∈ (aeval (R := ℤ) ζK).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
  obtain ⟨R, hR⟩ := hy2
  refine ⟨R, ?_⟩
  have hmap := aeval_algebraMap_apply ℂ ζK R
  rw [hgen] at hmap
  rw [hmap, ← hsK, ← hy]
  congr 1
  exact hR.symm

/-- 양의 실수의 제곱근은 실수. -/
lemma conj_eq_of_sq_pos (s : ℂ) (r : ℝ) (hr : 0 < r) (h : s ^ 2 = r) :
    (starRingEnd ℂ) s = s := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  rw [Complex.conj_eq_iff_im]
  have h2 : s.re * s.im = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h0 | h0
  · rw [h0] at hre; nlinarith [sq_nonneg s.im]
  · exact h0

/-- **분할 ⇒ 2진 방정식.** `L ≥ 3`, `m = 4q + 1 > 8` 이고 `m − 4λ_L` 이 `ℤ[ζ_L]` 의 제곱이면
`Φ_L ∣ Q(λ)² + Q(λ) − q + λ` 인 `Q ∈ ℤ[X]` 가 있다 (`λ = X + X^{L−1}`). -/
theorem exists_Q_of_split {L : ℕ} (hL : 3 ≤ L) (m q : ℤ) (hmq : m = 4 * q + 1) (hm : 8 < m)
    (h : SqModCyclo L m) :
    ∃ Q : ℤ[X], cyclotomic L ℤ ∣
      (Q.comp (X + X ^ (L - 1))) ^ 2 + Q.comp (X + X ^ (L - 1)) - C q + (X + X ^ (L - 1)) := by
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
  set s := aeval ζ P with hsdef
  have hs : s ^ 2 = (m : ℂ) - 4 * (ζ + ζ⁻¹) := by
    obtain ⟨G, hG⟩ := hP
    have := congrArg (aeval ζ) hG
    rw [map_mul, hroot, zero_mul] at this
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat,
      algebraMap_int_eq, eq_intCast, map_intCast] at this
    rw [hinv] at this
    linear_combination this
  -- s 는 실수
  have hlre : ζ + ζ⁻¹ = ((2 * ζ.re : ℝ) : ℂ) := by
    rw [← hconj, Complex.add_conj]
  have hsreal : (starRingEnd ℂ) s = s := by
    refine conj_eq_of_sq_pos s ((m : ℝ) - 4 * (2 * ζ.re)) ?_ ?_
    · have h1 : ζ.re ≤ 1 := by have := Complex.re_le_norm ζ; rwa [hnorm] at this
      have h2 : (8 : ℝ) < m := by exact_mod_cast hm
      linarith
    · rw [hs, hlre]; push_cast; ring
  -- t = (s − 1)/2
  set t : ℂ := (s - 1) / 2 with htdef
  have ht : t ^ 2 + t = (q : ℂ) - (ζ + ζ⁻¹) := by
    rw [htdef]
    rw [hmq] at hs; push_cast at hs
    linear_combination hs / 4
  have htint : IsIntegral ℤ t := by
    refine IsIntegral.of_aeval_monic (p := X ^ 2 + X) ?_ ?_ ?_
    · exact (monic_X_pow 2).add_of_left (by rw [degree_X, degree_X_pow]; norm_num)
    · rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]; simp
    · simp only [map_add, map_pow, aeval_X]
      rw [ht, ← hinv]
      have hq' : IsIntegral ℤ (q : ℂ) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := q))
      have hζi : IsIntegral ℤ ζ := hprim.isIntegral (by omega)
      exact hq'.sub (hζi.add (hζi.pow _))
  obtain ⟨W, hW⟩ := exists_poly_of_isIntegral (L := L) (P - 1) 2 two_ne_zero t
    (by rw [htdef, map_sub, map_one]; push_cast; ring) htint
  have htreal : (starRingEnd ℂ) t = t := by
    rw [htdef, map_div₀, map_sub, hsreal, map_one, map_ofNat]
  -- t = A(λ)
  obtain ⟨A, B, hAB⟩ := Bridge.poly_decomp ζ hz W
  have hlam : (starRingEnd ℂ) (ζ + ζ⁻¹) = ζ + ζ⁻¹ := by
    rw [map_add, hconj, map_inv₀, hconj, inv_inv, add_comm]
  have hne : ζ - ζ⁻¹ ≠ 0 := by
    intro h0
    have h2 : ζ ^ 2 = 1 := by
      have : ζ = ζ⁻¹ := sub_eq_zero.1 h0
      rw [sq]; nth_rewrite 2 [this]; exact mul_inv_cancel₀ hz
    exact hprim.pow_ne_one_of_pos_of_lt two_ne_zero (by omega) h2
  have hB : aeval (ζ + ζ⁻¹) B = 0 := by
    have h1 := htreal
    rw [hW, hAB, map_add, map_mul, Bridge.aeval_conj, Bridge.aeval_conj, hlam, hconj] at h1
    have : aeval (ζ + ζ⁻¹) B * (ζ - ζ⁻¹) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_right hne
  have htA : t = aeval (ζ + ζ⁻¹) A := by rw [hW, hAB, hB, zero_mul, add_zero]
  refine ⟨A, ?_⟩
  rw [cyclotomic_eq_minpoly hprim (by omega)]
  refine minpoly.isIntegrallyClosed_dvd (hprim.isIntegral (by omega)) ?_
  simp only [map_add, map_sub, map_pow, aeval_comp, aeval_X, aeval_C, algebraMap_int_eq,
    eq_intCast, map_intCast]
  rw [hinv, ← htA]
  linear_combination ht

/-! ## 표수 2 의 모순 (아르틴–슈라이어 대각합) -/

section Char2
variable {A : Type*} [CommRing A]

lemma add_pow_two_pow (h2 : (2 : A) = 0) (x y : A) (f : ℕ) :
    (x + y) ^ (2 ^ f) = x ^ (2 ^ f) + y ^ (2 ^ f) := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih]
    linear_combination (x ^ (2 ^ f) * y ^ (2 ^ f)) * h2

/-- `y ↦ y^{2^f}` (프로베니우스 거듭). -/
def frobPow (h2 : (2 : A) = 0) (f : ℕ) : A →+* A where
  toFun y := y ^ (2 ^ f)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ two_ne_zero)
  map_add' x y := add_pow_two_pow h2 x y f

lemma frobPow_apply (h2 : (2 : A) = 0) (f : ℕ) (y : A) : frobPow h2 f y = y ^ (2 ^ f) := rfl

lemma two_eq_zero_of_zmod2 [Algebra (ZMod 2) A] : (2 : A) = 0 := by
  have h : (2 : ZMod 2) = 0 := rfl
  rw [← map_ofNat (algebraMap (ZMod 2) A) 2, h, map_zero]

/-- **모순 판정 (아르틴–슈라이어).** 표수 2 인 자명하지 않은 `𝔽₂`-대수에서
`μ^{2^f} = μ`, `Σ_{i<f} (1+μ)^{2^i} = 1` 이면 `x = Q(μ)` (`Q ∈ 𝔽₂[X]`) 는
`x² + x = 1 + μ` 를 만족할 수 없다. -/
theorem no_solution [Algebra (ZMod 2) A] [Nontrivial A] (μ : A) (f : ℕ)
    (hμ : μ ^ (2 ^ f) = μ) (hT : ∑ i ∈ range f, (1 + μ) ^ (2 ^ i) = 1)
    (Q : (ZMod 2)[X]) (hQ : aeval μ Q ^ 2 + aeval μ Q = 1 + μ) : False := by
  have h2 : (2 : A) = 0 := two_eq_zero_of_zmod2
  set x := aeval μ Q with hxdef
  have hfix : x ^ (2 ^ f) = x := by
    have := aeval_ringHom_zmod (frobPow h2 f) μ Q
    rw [frobPow_apply, frobPow_apply, hμ] at this
    exact this
  have hTx : ∑ i ∈ range f, (x ^ 2 + x) ^ (2 ^ i) = 0 := by
    have hsplit : ∀ i, (x ^ 2 + x) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) + x ^ (2 ^ i) := by
      intro i
      rw [add_pow_two_pow h2, ← pow_mul, ← pow_succ']
    simp only [hsplit, Finset.sum_add_distrib]
    have htel : ∑ i ∈ range f, x ^ (2 ^ (i + 1)) =
        ∑ i ∈ range f, x ^ (2 ^ i) + x ^ (2 ^ f) - x := by
      have h1 := Finset.sum_range_succ' (fun i => x ^ (2 ^ i)) f
      have h2' := Finset.sum_range_succ (fun i => x ^ (2 ^ i)) f
      simp only [pow_zero, pow_one] at h1
      linear_combination h2' - h1
    rw [htel, hfix]
    linear_combination (∑ i ∈ range f, x ^ (2 ^ i)) * h2
  rw [hQ, hT] at hTx
  exact one_ne_zero hTx

end Char2

/-! ## 모형 환 -/

lemma aeval_cyclotomic_two_pow_mul {B : Type*} [CommRing B] [Algebra (ZMod 2) B] (ω : B)
    (n a : ℕ) (hn : ¬ 2 ∣ n) (hω : aeval ω (cyclotomic n (ZMod 2)) = 0) :
    aeval ω (cyclotomic (2 ^ a * n) (ZMod 2)) = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using hω
  · rw [cyclotomic_mul_prime_pow_eq (ZMod 2) hn ha, map_pow, hω, zero_pow]
    have : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega

lemma pow_eq_pow_mod {B : Type*} [Monoid B] (ω : B) (n k : ℕ) (h : ω ^ n = 1) :
    ω ^ k = ω ^ (k % n) := by
  conv_lhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, h, one_pow, mul_one]

/-- 공통 마무리: 모형 환에서 모순. -/
theorem not_split_of_model {L : ℕ} (hL : 3 ≤ L) (m : ℤ) (hm8 : m % 8 = 5) (hm : 8 < m)
    {B : Type*} [CommRing B] [Algebra (ZMod 2) B] [Nontrivial B] (ω : B)
    (hω : aeval ω (cyclotomic L (ZMod 2)) = 0) (f : ℕ)
    (hμ : (ω + ω ^ (L - 1)) ^ (2 ^ f) = ω + ω ^ (L - 1))
    (hT : ∑ i ∈ range f, (1 + (ω + ω ^ (L - 1))) ^ (2 ^ i) = 1) :
    ¬ SqModCyclo L m := by
  intro hsplit
  have h2 : (2 : B) = 0 := two_eq_zero_of_zmod2
  set q : ℤ := 2 * (m / 8) + 1 with hqdef
  have hmq : m = 4 * q + 1 := by omega
  obtain ⟨Q, hQ⟩ := exists_Q_of_split hL m q hmq hm hsplit
  have hQ2 := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) hQ
  rw [map_cyclotomic_int] at hQ2
  have hz : aeval ω (map (Int.castRingHom (ZMod 2)) ((Q.comp (X + X ^ (L - 1))) ^ 2 +
      Q.comp (X + X ^ (L - 1)) - C q + (X + X ^ (L - 1)))) = 0 := by
    obtain ⟨G, hG⟩ := hQ2
    rw [hG, map_mul, hω, zero_mul]
  have hq1 : (Int.castRingHom (ZMod 2)) q = 1 := by
    show ((2 * (m / 8) + 1 : ℤ) : ZMod 2) = 1
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl]; ring
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_comp,
    Polynomial.map_X, Polynomial.map_C, hq1, map_one, map_add, map_sub, map_pow, aeval_comp,
    aeval_X, aeval_C, map_one] at hz
  refine no_solution _ f hμ hT (Q.map (Int.castRingHom (ZMod 2))) ?_
  linear_combination hz - (ω + ω ^ (L - 1)) * h2

/-! ## 적용: 홀수 무제곱 부분이 5 또는 15 -/

/-- **`L = 2^a·5` 는 분할되지 않는다** (2진 조건, 홀수 무제곱 부분 5). -/
theorem not_split_two_pow_mul_five (a : ℕ) (m : ℤ) (hm8 : m % 8 = 5) (hm : 8 < m) :
    ¬ SqModCyclo (2 ^ a * 5) m := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Nontrivial (AdjoinRoot (cyclotomic 5 (ZMod 2))) :=
    AdjoinRoot.nontrivial (cyclotomic 5 (ZMod 2)) (by
      rw [degree_cyclotomic, Nat.totient_prime (by norm_num)]; norm_num)
  set ω : AdjoinRoot (cyclotomic 5 (ZMod 2)) := AdjoinRoot.root _ with hωdef
  have h2 : (2 : AdjoinRoot (cyclotomic 5 (ZMod 2))) = 0 := two_eq_zero_of_zmod2
  have hω0 : aeval ω (cyclotomic 5 (ZMod 2)) = 0 := by
    rw [hωdef, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hsum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
    have e := congrArg (fun P => aeval ω P) (cyclotomic_prime (ZMod 2) 5)
    rw [hω0, map_sum] at e
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_pow, aeval_X] at e
    linear_combination -e
  have hω5 : ω ^ 5 = 1 := by linear_combination (ω - 1) * hsum
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hL : 3 ≤ 2 ^ a * 5 := by omega
  have hexp : ω ^ (2 ^ a * 5 - 1) = ω ^ 4 := by
    rw [pow_eq_pow_mod ω 5 _ hω5]; congr 1; omega
  refine not_split_of_model hL m hm8 hm ω
    (aeval_cyclotomic_two_pow_mul ω 5 a (by norm_num) hω0) 2 ?_ ?_
  · rw [hexp, add_pow_two_pow h2, ← pow_mul]
    norm_num
    rw [pow_eq_pow_mod ω 5 16 hω5]
    norm_num
    ring
  · rw [hexp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [add_pow_two_pow h2, one_pow, ← pow_mul]
    norm_num
    rw [pow_eq_pow_mod ω 5 8 hω5]
    norm_num
    linear_combination hsum

/-- **`L = 2^a·15` 는 분할되지 않는다** (2진 조건, 홀수 무제곱 부분 15). -/
theorem not_split_two_pow_mul_fifteen (a : ℕ) (m : ℤ) (hm8 : m % 8 = 5) (hm : 8 < m) :
    ¬ SqModCyclo (2 ^ a * 15) m := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : Nontrivial (AdjoinRoot (cyclotomic 15 (ZMod 2))) :=
    AdjoinRoot.nontrivial (cyclotomic 15 (ZMod 2)) (by
      rw [degree_cyclotomic]
      have : 0 < Nat.totient 15 := Nat.totient_pos.2 (by norm_num)
      exact_mod_cast this.ne')
  set ω : AdjoinRoot (cyclotomic 15 (ZMod 2)) := AdjoinRoot.root _ with hωdef
  have h2 : (2 : AdjoinRoot (cyclotomic 15 (ZMod 2))) = 0 := two_eq_zero_of_zmod2
  have hω0 : aeval ω (cyclotomic 15 (ZMod 2)) = 0 := by
    rw [hωdef, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  -- Φ_5(ω³) = 0, Φ_3(ω⁵) = 0
  have h5 : 1 + ω ^ 3 + ω ^ 6 + ω ^ 9 + ω ^ 12 = 0 := by
    have he := cyclotomic_expand_eq_cyclotomic_mul (p := 3) (n := 5) (by norm_num) (by norm_num)
      (ZMod 2)
    have e := congrArg (fun P => aeval ω P) he
    rw [map_mul, show 5 * 3 = 15 by norm_num, hω0, zero_mul, expand_aeval,
      cyclotomic_prime (ZMod 2) 5, map_sum] at e
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_pow, aeval_X] at e
    linear_combination e
  have h3 : 1 + ω ^ 5 + ω ^ 10 = 0 := by
    have he := cyclotomic_expand_eq_cyclotomic_mul (p := 5) (n := 3) (by norm_num) (by norm_num)
      (ZMod 2)
    have e := congrArg (fun P => aeval ω P) he
    rw [map_mul, show 3 * 5 = 15 by norm_num, hω0, zero_mul, expand_aeval,
      cyclotomic_three (ZMod 2)] at e
    simp only [map_add, map_pow, aeval_X, map_one] at e
    linear_combination e
  have hω15' : ω ^ 15 = 1 := by linear_combination (ω ^ 3 - 1) * h5
  have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hL : 3 ≤ 2 ^ a * 15 := by omega
  have hexp : ω ^ (2 ^ a * 15 - 1) = ω ^ 14 := by
    rw [pow_eq_pow_mod ω 15 _ hω15']; congr 1; omega
  refine not_split_of_model hL m hm8 hm ω
    (aeval_cyclotomic_two_pow_mul ω 15 a (by norm_num) hω0) 4 ?_ ?_
  · rw [hexp, add_pow_two_pow h2, ← pow_mul]
    norm_num
    rw [pow_eq_pow_mod ω 15 16 hω15', pow_eq_pow_mod ω 15 224 hω15']
    norm_num
  · rw [hexp]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [add_pow_two_pow h2, one_pow, ← pow_mul]
    norm_num
    rw [pow_eq_pow_mod ω 15 28 hω15', pow_eq_pow_mod ω 15 56 hω15',
      pow_eq_pow_mod ω 15 112 hω15']
    norm_num
    linear_combination (1 + ω + ω ^ 2) * h5 - h5 - h3 + 2 * h2

end TwoAdic

end EvenExcess2
