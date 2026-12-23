import EvenExcess2.Fourier

/-!
# 대수 다리: 그래프 자료 ⇒ 정리 D 의 `hN` (단원 노름 상한)

그래프 쪽 자료 (정수 `D ≠ 0`, 정수 함수 `b`, 실수 `S a`):
* `D · S a = Σ_j b(j) ζ^{a j}`  (a ≠ 0),
* `S a² = m − 4θ(a)`, `m` 홀수.

여기서 보이는 것:
* `S a = R(ζ^a)` 인 `R ∈ ℤ[X]` (정수환 `𝓞(ℚ(ζ_p)) = ℤ[ζ_p]`),
* `S a = 1 + 2 W(ζ^a)` (2진: `ℤ[ζ]/2` 에서 프로베니우스),
* `S a = 1 + 2 Q(θ(a))` 인 `Q ∈ ℤ[X]` (실수 부분환 `ℤ[λ]` 꼴),
* `1 ≤ |∏_{a≠0} (S a + S(ca))/2| ≤ p²`  (c ∉ {0, ±1}).

노름의 정수성은 종결식 (`Polynomial.resultant`) 으로, 곱 `∏|θ(ca) − θ(a)| = p²` 는
`Fourier.lean` 의 `prod_abs_theta_sub` 로 얻는다. 갈루아 이론은 쓰지 않는다.
-/

namespace EvenExcess2

namespace Bridge

open Polynomial Finset
open scoped IntermediateField

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma zeta_isIntegral : IsIntegral ℤ (zeta p) := zeta_isPrimitiveRoot.isIntegral hp.out.pos

lemma psi_isPrimitiveRoot (a : ZMod p) (ha : a ≠ 0) : IsPrimitiveRoot (psi p a) p := by
  refine zeta_isPrimitiveRoot.pow_of_coprime _ ?_
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hd
  exact (ZMod.val_ne_zero a).2 ha (Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt a))

/-- `ζ` 에서 0 인 정수 다항식은 `Φ_p` 로 나뉜다. -/
lemma cyclotomic_dvd_of_aeval_zeta {F : ℤ[X]} (hF : aeval (zeta p) F = 0) :
    cyclotomic p ℤ ∣ F := by
  rw [cyclotomic_eq_minpoly zeta_isPrimitiveRoot hp.out.pos]
  exact minpoly.isIntegrallyClosed_dvd zeta_isIntegral hF

/-- `ζ` 에서 0 인 정수 다항식은 모든 켤레 `ζ^a` (a ≠ 0) 에서도 0. -/
lemma aeval_psi_eq_zero {F : ℤ[X]} (hF : aeval (zeta p) F = 0) (a : ZMod p) (ha : a ≠ 0) :
    aeval (psi p a) F = 0 := by
  obtain ⟨G, hG⟩ := cyclotomic_dvd_of_aeval_zeta hF
  rw [hG, map_mul]
  have : aeval (psi p a) (cyclotomic p ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def, isRoot_cyclotomic_iff]
    exact psi_isPrimitiveRoot a ha
  rw [this, zero_mul]

lemma aeval_psi_congr {F G : ℤ[X]} (h : aeval (zeta p) F = aeval (zeta p) G) (a : ZMod p)
    (ha : a ≠ 0) : aeval (psi p a) F = aeval (psi p a) G := by
  have := aeval_psi_eq_zero (F := F - G) (by rw [map_sub, h, sub_self]) a ha
  rwa [map_sub, sub_eq_zero] at this

/-- `∏_{a≠0} g(ζ^a) = ∏_{μ 원시} g(μ)`. -/
lemma prod_psi_eq_prod_primitiveRoots (g : ℂ → ℂ) :
    ∏ a ∈ univ.erase (0 : ZMod p), g (psi p a) = ∏ μ ∈ primitiveRoots p ℂ, g μ := by
  have hζ : IsPrimitiveRoot (zeta p) p := zeta_isPrimitiveRoot
  have hp0 : 0 < p := hp.out.pos
  refine Finset.prod_nbij (fun a => psi p a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_primitiveRoots hp0]
    exact psi_isPrimitiveRoot a (Finset.ne_of_mem_erase ha)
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

/-- 노름의 정수성: 정수 다항식 `F` 에 대해 `∏_{a≠0} F(ζ^a)` 는 정수 (종결식 `Res(Φ_p, F)`). -/
lemma prod_aeval_psi_int (F : ℤ[X]) :
    ∃ n : ℤ, ∏ a ∈ univ.erase (0 : ZMod p), aeval (psi p a) F = n := by
  refine ⟨resultant (cyclotomic p ℤ) F p.totient F.natDegree, ?_⟩
  have h1 := resultant_map_map (cyclotomic p ℤ) F p.totient F.natDegree (Int.castRingHom ℂ)
  rw [map_cyclotomic] at h1
  have h2 := resultant_eq_prod_eval (cyclotomic p ℂ) (F.map (Int.castRingHom ℂ)) F.natDegree
    (natDegree_map_le) (IsAlgClosed.splits _)
  rw [natDegree_cyclotomic, h1, (cyclotomic.monic p ℂ).leadingCoeff, one_pow, one_mul,
    cyclotomic.roots_eq_primitiveRoots_val, Finset.prod_map_val] at h2
  rw [eq_intCast] at h2
  rw [h2, prod_psi_eq_prod_primitiveRoots (fun μ => aeval μ F)]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [aeval_def, eval₂_eq_eval_map]
  rfl

/-- 프로베니우스 (2): `Q^{2^n} ≡ Q(X^{2^n}) (mod 2)`. -/
lemma frob_two (Q : ℤ[X]) (n : ℕ) :
    ∃ G : ℤ[X], Q ^ (2 ^ n) - expand ℤ (2 ^ n) Q = C 2 * G := by
  have key : ∀ f : (ZMod 2)[X], expand (ZMod 2) (2 ^ n) f = f ^ (2 ^ n) := by
    intro f
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, expand_mul, ZMod.expand_card, map_pow, ih, ← pow_mul]
  have hmap : (Q ^ (2 ^ n) - expand ℤ (2 ^ n) Q).map (Int.castRingHom (ZMod 2)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_expand, key, sub_self]
  refine (C_dvd_iff_dvd_coeff 2 _).2 (fun i => ?_)
  have := congrArg (fun q : (ZMod 2)[X] => q.coeff i) hmap
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this
  exact_mod_cast h2

/-- 2진 핵심: `(R(ζ) − 1)² ∈ 2ℤ[ζ]` 이면 `R(ζ) = 1 + 2W(ζ)`. -/
lemma half_of_sq (hp2 : p ≠ 2) (R Y : ℤ[X])
    (hx : (aeval (zeta p) R - 1) ^ 2 = 2 * aeval (zeta p) Y) :
    ∃ W : ℤ[X], aeval (zeta p) R = 1 + 2 * aeval (zeta p) W := by
  set ζ := zeta p with hζdef
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = k + 1 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  obtain ⟨G, hG⟩ := frob_two (R - 1) (p - 1)
  have hferm : ζ ^ (2 ^ (p - 1)) = ζ := by
    have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm hp2)
    have hmod := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp.out] at hmod
    rw [hζdef, ← zeta_pow_mod, hmod, Nat.one_mod_eq_one.2 hp.out.one_lt.ne', pow_one]
  have hev := congrArg (aeval ζ) hG
  rw [map_sub, map_pow, expand_aeval, hferm, map_mul, map_sub, map_one] at hev
  simp only [map_ofNat] at hev
  -- x^{2^{k+1}} = (x²)^{2^k} = (2Y)^{2^k}
  have hpow : (aeval ζ R - 1) ^ (2 ^ (p - 1)) =
      2 * (aeval ζ Y * (2 * aeval ζ Y) ^ (2 ^ k - 1)) := by
    rw [hk, pow_succ', pow_mul, hx]
    have h1 : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_two_pow)).symm
    conv_lhs => rw [h1, pow_succ]
    ring
  refine ⟨Y * (2 * Y) ^ (2 ^ k - 1) - G, ?_⟩
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  rw [hpow] at hev
  linear_combination -hev

end


section
variable {p : ℕ} [hp : Fact p.Prime]

lemma psi_one : psi p 1 = zeta p := by
  unfold psi; rw [ZMod.val_one, pow_one]

lemma psi_pow_val (a c : ZMod p) : psi p a ^ c.val = psi p (c * a) := by
  show (zeta p ^ a.val) ^ c.val = _
  rw [← pow_mul, zeta_pow_val_mul, mul_comm]

lemma psi_pow_pred (a : ZMod p) : psi p a ^ (p - 1) = psi p (-a) := by
  rw [psi_neg]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel hp.out.one_lt.le, psi_pow_p]

lemma aeval_two (x : ℂ) : aeval x (2 : ℤ[X]) = 2 := by
  rw [← one_add_one_eq_two, map_add, map_one]; norm_num

lemma psi_isIntegral (a : ZMod p) : IsIntegral ℤ (psi p a) := zeta_isIntegral.pow _

lemma theta_eq_pow (a : ZMod p) : (theta p a : ℂ) = psi p a + psi p a ^ (p - 1) := by
  rw [theta_eq, psi_pow_pred]

lemma aeval_ofReal (x : ℝ) (A : ℤ[X]) : aeval (x : ℂ) A = ((aeval x A : ℝ) : ℂ) := by
  have h := hom_eval₂ A (algebraMap ℤ ℝ) Complex.ofRealHom x
  rw [RingHom.ext_int (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) (algebraMap ℤ ℂ)] at h
  rw [aeval_def, aeval_def]
  exact h.symm

lemma aeval_conj (A : ℤ[X]) (x : ℂ) :
    (starRingEnd ℂ) (aeval x A) = aeval ((starRingEnd ℂ) x) A := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1

/-- 정수환 `𝓞(ℚ(ζ_p)) = ℤ[ζ_p]`: `D s = β(ζ)` 이고 `s` 가 대수적 정수이면 `s = R(ζ)`. -/
lemma exists_poly_of_isIntegral (β : ℤ[X]) (D : ℤ) (hD : D ≠ 0) (s : ℂ)
    (hs : (D : ℂ) * s = aeval (zeta p) β) (hint : IsIntegral ℤ s) :
    ∃ R : ℤ[X], s = aeval (zeta p) R := by
  have : IsCyclotomicExtension {p} ℚ ℚ⟮zeta p⟯ :=
    (zeta_isPrimitiveRoot (p := p)).intermediateField_adjoin_isCyclotomicExtension ℚ
  set ζK : ℚ⟮zeta p⟯ := IntermediateField.AdjoinSimple.gen ℚ (zeta p) with hζK
  have hgen : algebraMap ℚ⟮zeta p⟯ ℂ ζK = zeta p :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ _
  have hprim : IsPrimitiveRoot ζK p := by
    have h := (zeta_isPrimitiveRoot (p := p))
    rw [← hgen] at h
    exact (IsPrimitiveRoot.map_iff_of_injective (algebraMap ℚ⟮zeta p⟯ ℂ).injective).1 h
  set sK : ℚ⟮zeta p⟯ := aeval ζK β / (D : ℚ⟮zeta p⟯) with hsKdef
  have hDc : (D : ℂ) ≠ 0 := Int.cast_ne_zero.2 hD
  have hsK : algebraMap ℚ⟮zeta p⟯ ℂ sK = s := by
    rw [hsKdef, map_div₀, map_intCast, ← aeval_algebraMap_apply, hgen, ← hs]
    field_simp
  have hintK : IsIntegral ℤ sK := by
    rw [← isIntegral_algebraMap_iff (B := ℂ), hsK]; exact hint
  obtain ⟨y, hy⟩ :=
    (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime hprim).isIntegral_iff.1
      hintK
  have hy2 : (y : ℚ⟮zeta p⟯) ∈ (aeval (R := ℤ) ζK).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
  obtain ⟨R, hR⟩ := hy2
  refine ⟨R, ?_⟩
  have hmap := aeval_algebraMap_apply ℂ ζK R
  rw [hgen] at hmap
  rw [hmap, ← hsK, ← hy]
  congr 1
  exact hR.symm

variable {m : ℤ} {S : ZMod p → ℝ}

/-- 1단계: `S a = R(ζ^a)` 인 정수 다항식 `R` (일반형 자료 `D · S a = Σ_j b(j) ζ^{aj}`). -/
lemma exists_R {D : ℤ} {b : ZMod p → ℤ} (hD : D ≠ 0)
    (hS : ∀ a ≠ 0, (D : ℂ) * S a = ∑ j, (b j : ℂ) * zeta p ^ (a.val * j.val))
    (hsq : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a) :
    ∃ R : ℤ[X], ∀ a ≠ 0, (S a : ℂ) = aeval (psi p a) R := by
  set β : ℤ[X] := ∑ j : ZMod p, C (b j) * X ^ j.val with hβ
  have hβa : ∀ a : ZMod p,
      aeval (psi p a) β = ∑ j, (b j : ℂ) * zeta p ^ (a.val * j.val) := by
    intro a
    simp only [hβ, map_sum, map_mul, map_pow, aeval_X,
      eq_intCast, map_intCast, psi, ← pow_mul]
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hint : IsIntegral ℤ (S 1 : ℂ) := by
    refine IsIntegral.of_pow two_pos ?_
    have : ((S 1 : ℂ)) ^ 2 = (m : ℂ) - 4 * (psi p 1 + psi p (-1)) := by
      rw [← theta_eq]; exact_mod_cast hsq 1 h10
    rw [this]
    have hm' : IsIntegral ℤ (m : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := m))
    have h4 : IsIntegral ℤ (4 : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 4))
    exact hm'.sub (h4.mul ((psi_isIntegral 1).add (psi_isIntegral _)))
  have hs1 : (D : ℂ) * S 1 = aeval (zeta p) β := by rw [hS 1 h10, ← hβa 1, psi_one]
  obtain ⟨R, hR⟩ := exists_poly_of_isIntegral β D hD _ hs1 hint
  refine ⟨R, fun a ha => ?_⟩
  have hc := aeval_psi_congr (F := C D * R) (G := β)
    (by rw [map_mul, aeval_C, ← hR, ← hs1]; simp) a ha
  rw [map_mul, aeval_C, hβa, ← hS a ha, algebraMap_int_eq, eq_intCast] at hc
  exact (mul_left_cancel₀ (Int.cast_ne_zero.2 hD) hc).symm

/-- 2단계 (`s ≡ 1 mod 2`): `S a = 1 + 2 W(ζ^a)`. -/
lemma exists_W (hp2 : p ≠ 2) (hm : Odd m) (R : ℤ[X])
    (hR : ∀ a ≠ 0, (S a : ℂ) = aeval (psi p a) R)
    (hsq : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a) :
    ∃ W : ℤ[X], ∀ a ≠ 0, (S a : ℂ) = 1 + 2 * aeval (psi p a) W := by
  obtain ⟨t, ht⟩ := hm
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hR1 : (S 1 : ℂ) = aeval (zeta p) R := by rw [hR 1 h10, psi_one]
  have hsq1 : ((S 1 : ℂ)) ^ 2 = (m : ℂ) - 4 * (zeta p + zeta p ^ (p - 1)) := by
    rw [← psi_one, ← theta_eq_pow]; exact_mod_cast hsq 1 h10
  obtain ⟨W, hW⟩ := half_of_sq hp2 R (C (t + 1) - 2 * X - 2 * X ^ (p - 1) - R) (by
    simp only [map_sub, map_mul, map_add, map_one, aeval_X, map_pow, map_ofNat,
      eq_intCast, map_intCast]
    rw [← hR1]
    rw [ht] at hsq1
    push_cast at hsq1 ⊢
    linear_combination hsq1)
  refine ⟨W, fun a ha => ?_⟩
  rw [hR a ha]
  have := aeval_psi_congr (F := R) (G := 1 + 2 * W)
    (by rw [hW, map_add, map_one, map_mul, aeval_two]) a ha
  rw [this, map_add, map_one, map_mul, aeval_two]

/-- 3단계: `c ∉ {0, ±1}` 이면 `1 ≤ |∏_{a≠0} (S a + S(ca))/2| ≤ p²`. -/
theorem bound_of_W (W : ℤ[X]) (hW : ∀ a ≠ 0, (S a : ℂ) = 1 + 2 * aeval (psi p a) W)
    (hsq : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a)
    (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1) :
    1 ≤ |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ∧
      |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ≤ (p : ℝ) ^ 2 := by
  set U : ℤ[X] := 1 + W + W.comp (X ^ c.val) with hUdef
  set V : ℤ[X] := W - W.comp (X ^ c.val) with hVdef
  have hU : ∀ a ∈ univ.erase (0 : ZMod p),
      (((S a + S (c * a)) / 2 : ℝ) : ℂ) = aeval (psi p a) U := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    have hca : c * a ≠ 0 := mul_ne_zero hc0 ha0
    simp only [hUdef, map_add, map_one, aeval_comp, map_pow, aeval_X, psi_pow_val]
    push_cast
    rw [hW a ha0, hW _ hca]; ring
  have hV : ∀ a ∈ univ.erase (0 : ZMod p),
      (((S a - S (c * a)) / 2 : ℝ) : ℂ) = aeval (psi p a) V := by
    intro a ha
    have ha0 := Finset.ne_of_mem_erase ha
    have hca : c * a ≠ 0 := mul_ne_zero hc0 ha0
    simp only [hVdef, map_sub, aeval_comp, map_pow, aeval_X, psi_pow_val]
    push_cast
    rw [hW a ha0, hW _ hca]; ring
  obtain ⟨nU, hnU⟩ := prod_aeval_psi_int (p := p) U
  obtain ⟨nV, hnV⟩ := prod_aeval_psi_int (p := p) V
  have hPU : ∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2 = nU := by
    have : ((∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2 : ℝ) : ℂ) = nU := by
      rw [Complex.ofReal_prod, Finset.prod_congr rfl hU, hnU]
    exact_mod_cast this
  have hPV : ∏ a ∈ univ.erase 0, (S a - S (c * a)) / 2 = nV := by
    have : ((∏ a ∈ univ.erase 0, (S a - S (c * a)) / 2 : ℝ) : ℂ) = nV := by
      rw [Complex.ofReal_prod, Finset.prod_congr rfl hV, hnV]
    exact_mod_cast this
  have hprod : |(nU : ℝ)| * |(nV : ℝ)| = (p : ℝ) ^ 2 := by
    rw [← hPU, ← hPV, ← abs_mul, ← Finset.prod_mul_distrib, ← prod_abs_theta_sub c hc1 hc2,
      ← Finset.abs_prod]
    congr 1
    refine Finset.prod_congr rfl fun a ha => ?_
    have ha0 := Finset.ne_of_mem_erase ha
    have hca : c * a ≠ 0 := mul_ne_zero hc0 ha0
    have h1 := hsq a ha0
    have h2 := hsq _ hca
    linear_combination (h1 - h2) / 4
  have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    positivity
  have hV0 : nV ≠ 0 := by
    rintro rfl; simp at hprod; linarith
  have hU0 : nU ≠ 0 := by
    rintro rfl; simp at hprod; linarith
  have hV1 : (1 : ℝ) ≤ |(nV : ℝ)| := by
    have := Int.one_le_abs hV0; rw [← Int.cast_abs]; exact_mod_cast this
  have hU1 : (1 : ℝ) ≤ |(nU : ℝ)| := by
    have := Int.one_le_abs hU0; rw [← Int.cast_abs]; exact_mod_cast this
  rw [hPU]
  refine ⟨hU1, ?_⟩
  nlinarith [abs_nonneg (nU : ℝ)]

/-! ## 실수 부분환 꼴: `S a = 1 + 2 Q(θ(a))` -/

lemma pow_decomp (z : ℂ) (hz : z ≠ 0) (n : ℕ) :
    ∃ A B : ℤ[X], z ^ n = aeval (z + z⁻¹) A + aeval (z + z⁻¹) B * z := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨A, B, h⟩ := ih
    refine ⟨-B, A + X * B, ?_⟩
    simp only [map_neg, map_add, map_mul, aeval_X]
    rw [pow_succ, h]
    linear_combination (-aeval (z + z⁻¹) B) * inv_mul_cancel₀ hz

lemma poly_decomp (z : ℂ) (hz : z ≠ 0) (W : ℤ[X]) :
    ∃ A B : ℤ[X], aeval z W = aeval (z + z⁻¹) A + aeval (z + z⁻¹) B * z := by
  induction W using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨A1, B1, h1⟩ := hP
    obtain ⟨A2, B2, h2⟩ := hQ
    exact ⟨A1 + A2, B1 + B2, by simp only [map_add, h1, h2]; ring⟩
  | monomial n a =>
    obtain ⟨A, B, h⟩ := pow_decomp z hz n
    exact ⟨C a * A, C a * B, by simp only [aeval_monomial, map_mul, aeval_C, h]; ring⟩

/-- 4단계: `S a = 1 + 2 Q(θ(a))` 인 `Q ∈ ℤ[X]` (`ℤ[ζ] ∩ ℝ = ℤ[λ]` 를 직접). -/
theorem exists_Q (hp2 : p ≠ 2) (W : ℤ[X])
    (hW : ∀ a ≠ 0, (S a : ℂ) = 1 + 2 * aeval (psi p a) W) :
    ∃ Q : ℤ[X], ∀ a ≠ 0, S a = 1 + 2 * aeval (theta p a) Q := by
  have hprim : IsPrimitiveRoot (zeta p) p := zeta_isPrimitiveRoot
  have hz : zeta p ≠ 0 := hprim.ne_zero hp.out.ne_zero
  obtain ⟨A, B, hAB⟩ := poly_decomp (zeta p) hz W
  have hconjζ : (starRingEnd ℂ) (zeta p) = (zeta p)⁻¹ := by
    rw [← psi_one, conj_psi, psi_neg]
  have hlam : (starRingEnd ℂ) (zeta p + (zeta p)⁻¹) = zeta p + (zeta p)⁻¹ := by
    rw [map_add, hconjζ, map_inv₀, hconjζ, inv_inv, add_comm]
  have hw_real : (starRingEnd ℂ) (aeval (zeta p) W) = aeval (zeta p) W := by
    have h := hW 1 one_ne_zero
    rw [psi_one] at h
    have : aeval (zeta p) W = (((S 1 - 1) / 2 : ℝ) : ℂ) := by push_cast; rw [h]; ring
    rw [this, Complex.conj_ofReal]
  have hne : zeta p - (zeta p)⁻¹ ≠ 0 := by
    intro h0
    have h2 : zeta p ^ 2 = 1 := by
      have : zeta p = (zeta p)⁻¹ := sub_eq_zero.1 h0
      rw [sq]; nth_rewrite 2 [this]; exact mul_inv_cancel₀ hz
    have hlt : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
    exact hprim.pow_ne_one_of_pos_of_lt two_ne_zero hlt h2
  have hB : aeval (zeta p + (zeta p)⁻¹) B = 0 := by
    have h1 := hw_real
    rw [hAB, map_add, map_mul, aeval_conj, aeval_conj, hlam, hconjζ] at h1
    have : aeval (zeta p + (zeta p)⁻¹) B * (zeta p - (zeta p)⁻¹) = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.1 this).resolve_right hne
  have hW1 : aeval (zeta p) W = aeval (zeta p) (A.comp (X + X ^ (p - 1))) := by
    rw [hAB, hB, zero_mul, add_zero, aeval_comp]
    simp only [map_add, map_pow, aeval_X]
    rw [← psi_one, psi_pow_pred, psi_neg]
  refine ⟨A, fun a ha => ?_⟩
  have h := hW a ha
  rw [aeval_psi_congr hW1 a ha, aeval_comp] at h
  simp only [map_add, map_pow, aeval_X] at h
  rw [← theta_eq_pow, aeval_ofReal] at h
  exact_mod_cast h

/-- 5단계: `Φ_p ∣ (1 + 2Q(X + X^{p−1}))² − m + 4X + 4X^{p−1}`. -/
theorem cyclotomic_dvd_of_Q (Q : ℤ[X]) (hQ : ∀ a ≠ 0, S a = 1 + 2 * aeval (theta p a) Q)
    (hsq : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a) :
    cyclotomic p ℤ ∣ (1 + 2 * Q.comp (X + X ^ (p - 1))) ^ 2 - C m + 4 * X + 4 * X ^ (p - 1) := by
  apply cyclotomic_dvd_of_aeval_zeta
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have ht : (theta p 1 : ℂ) = zeta p + zeta p ^ (p - 1) := by rw [theta_eq_pow, psi_one]
  have h1c : (S 1 : ℂ) = 1 + 2 * aeval (theta p 1 : ℂ) Q := by
    rw [aeval_ofReal]; exact_mod_cast hQ 1 h10
  have h2c : (S 1 : ℂ) ^ 2 = m - 4 * theta p 1 := by exact_mod_cast hsq 1 h10
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_comp, aeval_X,
    eq_intCast, map_intCast]
  rw [← ht, ← h1c]
  linear_combination h2c - 4 * ht

end

/-! ## 그래프 자료 꼴의 최종 정리 -/

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma graph_sum (cc : ℤ) (ρ : ZMod p → ℕ) (a : ZMod p) :
    ∑ j, (((if j = 0 then 2 * cc else 0) + 4 * (ρ j : ℤ) : ℤ) : ℂ) * zeta p ^ (a.val * j.val) =
      2 * cc + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val) := by
  push_cast
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ZMod.val_zero, mul_zero, pow_zero, mul_one, Finset.mul_sum,
    mul_assoc]

lemma ne_two_of_c (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) : p ≠ 2 := by
  rintro rfl
  have hv := ZMod.val_lt c
  have h0 : c.val ≠ 0 := (ZMod.val_ne_zero c).2 hc0
  have h1 : c.val = 1 := by omega
  apply hc1
  rw [← ZMod.natCast_zmod_val c, h1, Nat.cast_one]

/-- **정리 D 의 `hN` (그래프 자료 꼴).** `D · S a = 2c_p + 4 Σ_j ρ(j) ζ^{aj}` (a ≠ 0),
`S a² = m − 4θ(a)`, `m` 홀수, `D ≠ 0` 이면 `c ∉ {0, ±1}` 에 대해
`1 ≤ |∏_{a≠0} (S a + S(ca))/2| ≤ p²`. -/
theorem hN_bound_both (m : ℤ) (hm : Odd m) (D cc : ℤ) (hD : D ≠ 0) (ρ : ZMod p → ℕ)
    (S : ZMod p → ℝ)
    (hS : ∀ a ≠ 0, (D : ℂ) * S a = 2 * cc + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a)
    (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1) :
    1 ≤ |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ∧
      |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ≤ (p : ℝ) ^ 2 := by
  have hp2 := ne_two_of_c c hc0 hc1
  obtain ⟨R, hR⟩ := exists_R (m := m) (b := fun j => (if j = 0 then 2 * cc else 0) + 4 * (ρ j : ℤ))
    hD (fun a ha => by rw [hS a ha, graph_sum]) hS2
  obtain ⟨W, hW⟩ := exists_W hp2 hm R hR hS2
  exact bound_of_W W hW hS2 c hc0 hc1 hc2

theorem hN_bound (m : ℤ) (hm : Odd m) (D cc : ℤ) (hD : D ≠ 0) (ρ : ZMod p → ℕ)
    (S : ZMod p → ℝ)
    (hS : ∀ a ≠ 0, (D : ℂ) * S a = 2 * cc + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a)
    (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1) :
    |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| ≤ (p : ℝ) ^ 2 :=
  (hN_bound_both m hm D cc hD ρ S hS hS2 c hc0 hc1 hc2).2

theorem hN_lower (m : ℤ) (hm : Odd m) (D cc : ℤ) (hD : D ≠ 0) (ρ : ZMod p → ℕ)
    (S : ZMod p → ℝ)
    (hS : ∀ a ≠ 0, (D : ℂ) * S a = 2 * cc + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a)
    (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1) :
    1 ≤ |∏ a ∈ univ.erase 0, (S a + S (c * a)) / 2| :=
  (hN_bound_both m hm D cc hD ρ S hS hS2 c hc0 hc1 hc2).1

/-- **2진 꼴 (`s ≡ 1 mod 2`, 실수 부분환).** 같은 자료에서 (p ≠ 2)
`S a = 1 + 2 Q(θ(a))` (모든 a ≠ 0) 이고 `Φ_p ∣ (1 + 2Q(X + X^{p−1}))² − m + 4X + 4X^{p−1}`. -/
theorem two_adic_form (hp2 : p ≠ 2) (m : ℤ) (hm : Odd m) (D cc : ℤ) (hD : D ≠ 0)
    (ρ : ZMod p → ℕ) (S : ZMod p → ℝ)
    (hS : ∀ a ≠ 0, (D : ℂ) * S a = 2 * cc + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a) :
    ∃ Q : ℤ[X], (∀ a ≠ 0, S a = 1 + 2 * aeval (theta p a) Q) ∧
      cyclotomic p ℤ ∣ (1 + 2 * Q.comp (X + X ^ (p - 1))) ^ 2 - C m + 4 * X + 4 * X ^ (p - 1) := by
  obtain ⟨R, hR⟩ := exists_R (m := m) (b := fun j => (if j = 0 then 2 * cc else 0) + 4 * (ρ j : ℤ))
    hD (fun a ha => by rw [hS a ha, graph_sum]) hS2
  obtain ⟨W, hW⟩ := exists_W hp2 hm R hR hS2
  obtain ⟨Q, hQ⟩ := exists_Q hp2 W hW
  exact ⟨Q, hQ, cyclotomic_dvd_of_Q Q hQ hS2⟩

/-- 따름: 같은 자료에서 `p` 는 분할된다 (`SqModCyclo p m`). -/
theorem sqModCyclo_of_graph (hp2 : p ≠ 2) (m : ℤ) (hm : Odd m) (D cc : ℤ) (hD : D ≠ 0)
    (ρ : ZMod p → ℕ) (S : ZMod p → ℝ)
    (hS : ∀ a ≠ 0, (D : ℂ) * S a = 2 * cc + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a) : SqModCyclo p m := by
  obtain ⟨Q, -, hdvd⟩ := two_adic_form hp2 m hm D cc hD ρ S hS hS2
  exact ⟨_, hdvd⟩

end

end Bridge

end EvenExcess2
