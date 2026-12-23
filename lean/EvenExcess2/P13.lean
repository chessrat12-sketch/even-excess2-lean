import EvenExcess2.ThmCKernel

/-!
# p = 13 의 2-진 판정과 p = 7, m = 21

* `p13_not` : m ≡ 5 (mod 8) 이면 `Φ₁₃ ∣ (1 + 2·Q(λ))² − m + 4X + 4X¹²` 인 `Q ∈ ℤ[X]` 는 없다
  (λ = X + X¹²).
  증명: 4 로 나누고 (Φ₁₃ 은 monic) `A = 𝔽₂[X]/(Φ₁₃)` 로 보내면 `y² + y + u + 1 = 0`
  (u = λ̄, y = Q̄(u)). `u` 는 `μ = X⁶+X⁵+X⁴+X+1` 의 근이므로 `y = R(u)`, `deg R < 6`.
  64 개의 `R` 모두에서 `y² + y + u + 1 ≠ 0` 임을 𝔽₂ 다항식 목록 모형으로 커널이 계산한다.
* `p7_m21` : `¬ SqModCyclo 7 21` (ℓ = 43, z = 41, j = 3).
-/

namespace EvenExcess2

open Polynomial

local notation "K" => ZMod 2
local notation "Φ" => cyclotomic 13 (ZMod 2)
local notation "π" => AdjoinRoot.mk (cyclotomic 13 (ZMod 2))

namespace P13

/-! ## 𝔽₂ 다항식의 목록 모형 (계수 낮은 차수부터) -/

noncomputable def toP : List K → K[X]
  | [] => 0
  | a :: l => C a + X * toP l

def addL : List K → List K → List K
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

def scal (a : K) (l : List K) : List K := l.map (a * ·)

def mulL : List K → List K → List K
  | [], _ => []
  | a :: p, q => addL (scal a q) (0 :: mulL p q)

/-- 법 `X¹³ − 1` 로 접기 (연료 n). -/
def foldN : ℕ → List K → List K
  | 0, l => l
  | n + 1, l => addL (l.take 13) (foldN n (l.drop 13))

def ones13 : List K := List.replicate 13 1

/-- 13 번째 계수를 `Φ₁₃` 의 배수를 더해 지운다. -/
def fin13 (E : List K) : List K := addL E (scal (-(E.getD 12 0)) ones13)

/-- `λ = X + X¹²` -/
def lam : List K := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def pw : ℕ → List K
  | 0 => [1]
  | k + 1 => foldN 2 (mulL (pw k) lam)

def Yl (r0 r1 r2 r3 r4 r5 : K) : List K :=
  addL (scal r0 (pw 0)) (addL (scal r1 (pw 1)) (addL (scal r2 (pw 2))
    (addL (scal r3 (pw 3)) (addL (scal r4 (pw 4)) (scal r5 (pw 5))))))

def tailL : List K := addL lam [1]

def Ef (r0 r1 r2 r3 r4 r5 : K) : List K :=
  fin13 (foldN 2 (addL (mulL (Yl r0 r1 r2 r3 r4 r5) (Yl r0 r1 r2 r3 r4 r5))
    (addL (Yl r0 r1 r2 r3 r4 r5) tailL)))

def Emu : List K := fin13 (foldN 2 (addL (pw 6) (addL (pw 5) (addL (pw 4) (addL (pw 1) (pw 0))))))

/-! ## 커널 계산 -/

theorem Emu_zero : ∀ x ∈ Emu, x = 0 := by decide +kernel

theorem Ef_ok : ∀ r0 r1 r2 r3 r4 r5 : K,
    (Ef r0 r1 r2 r3 r4 r5).length ≤ 13 ∧ (Ef r0 r1 r2 r3 r4 r5).getD 12 0 = 0 ∧
      ∃ n < 12, (Ef r0 r1 r2 r3 r4 r5).getD n 0 ≠ 0 := by
  decide +kernel

/-! ## 모형의 건전성 -/

theorem toP_addL : ∀ a b : List K, toP (addL a b) = toP a + toP b
  | [], l => by simp [addL, toP]
  | a :: l, [] => by simp [addL, toP]
  | a :: l, b :: m => by simp only [addL, toP, toP_addL l m, map_add]; ring

theorem toP_scal (a : K) : ∀ l : List K, toP (scal a l) = C a * toP l
  | [] => by simp [scal, toP]
  | b :: l => by
    have := toP_scal a l
    simp only [scal, List.map_cons, toP, map_mul] at this ⊢
    rw [this]; ring

theorem toP_mulL : ∀ p q : List K, toP (mulL p q) = toP p * toP q
  | [], q => by simp [mulL, toP]
  | a :: p, q => by
    simp only [mulL, toP_addL, toP_scal, toP, toP_mulL p q, map_zero]; ring

theorem toP_take_drop : ∀ (n : ℕ) (l : List K), toP l = toP (l.take n) + X ^ n * toP (l.drop n)
  | 0, l => by simp [toP]
  | n + 1, [] => by simp [toP]
  | n + 1, a :: l => by
    simp only [List.take_succ_cons, List.drop_succ_cons, toP]
    rw [toP_take_drop n l]; ring

theorem coeff_toP : ∀ (l : List K) (n : ℕ), (toP l).coeff n = l.getD n 0
  | [], n => by simp [toP]
  | a :: l, 0 => by simp [toP]
  | a :: l, n + 1 => by
    simp only [toP, coeff_add, coeff_C, coeff_X_mul, coeff_toP l n]; simp

theorem toP_eq_zero_of_all : ∀ l : List K, (∀ x ∈ l, x = 0) → toP l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [toP, h a List.mem_cons_self, map_zero, zero_add,
      toP_eq_zero_of_all l (fun x hx => h x (List.mem_cons_of_mem _ hx)), mul_zero]

theorem toP_replicate_one : ∀ n : ℕ, toP (List.replicate n 1) = ∑ i ∈ Finset.range n, X ^ i
  | 0 => by simp [toP]
  | n + 1 => by
    rw [List.replicate_succ, toP, toP_replicate_one n, Finset.sum_range_succ', Finset.mul_sum]
    simp only [map_one, pow_zero, pow_succ]
    rw [add_comm]; congr 1; apply Finset.sum_congr rfl; intro i _; ring

/-! ## `A = 𝔽₂[X]/(Φ₁₃)` -/

instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩

theorem π_ones13 : π (toP ones13) = 0 := by
  rw [ones13, toP_replicate_one, ← cyclotomic_prime]; exact AdjoinRoot.mk_self

theorem π_X13 : π X ^ 13 = 1 := by
  have h : (∑ i ∈ Finset.range 13, X ^ i) * (X - 1) = (X : K[X]) ^ 13 - 1 := geom_sum_mul X 13
  have h2 := congrArg π h
  rw [← cyclotomic_prime, map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, map_one] at h2
  exact (sub_eq_zero.mp h2.symm)

theorem π_foldN : ∀ (n : ℕ) (l : List K), π (toP (foldN n l)) = π (toP l)
  | 0, l => rfl
  | n + 1, l => by
    rw [foldN, toP_addL, map_add, π_foldN n, toP_take_drop 13 l, map_add, map_mul, map_pow, π_X13,
      one_mul]

theorem π_fin13 (E : List K) : π (toP (fin13 E)) = π (toP E) := by
  rw [fin13, toP_addL, toP_scal, map_add, map_mul, π_ones13, mul_zero, add_zero]

theorem π_lam : π (toP lam) = π (X + X ^ 12) := by
  congr 1; simp only [lam, toP, map_zero, map_one]; ring

theorem π_pw : ∀ k : ℕ, π (toP (pw k)) = π (X + X ^ 12) ^ k
  | 0 => by simp [pw, toP]
  | k + 1 => by rw [pw, π_foldN, toP_mulL, map_mul, π_pw k, π_lam]; exact (pow_succ _ k).symm

/-- 4 로 나누기: `Φ₁₃` 은 monic. -/
theorem dvd_of_dvd_four_mul {F : ℤ[X]} (h : cyclotomic 13 ℤ ∣ 4 * F) : cyclotomic 13 ℤ ∣ F := by
  have hm := cyclotomic.monic 13 ℤ
  have h4 : (4 : ℤ[X]) * F = (4 : ℤ) • F := by rw [smul_eq_C_mul, map_ofNat]
  rw [h4, ← modByMonic_eq_zero_iff_dvd hm, smul_modByMonic] at h
  rw [← modByMonic_eq_zero_iff_dvd hm]
  rcases smul_eq_zero.mp h with h | h
  · norm_num at h
  · exact h

/-- `μ = X⁶ + X⁵ + X⁴ + X + 1` -/
noncomputable def μ : K[X] := X ^ 6 + X ^ 5 + X ^ 4 + X + 1

theorem μ_monic : μ.Monic := by unfold μ; monicity!

theorem μ_natDegree : μ.natDegree = 6 := by unfold μ; compute_degree!

theorem π_μ : π (μ.comp (X + X ^ 12)) = 0 := by
  have h := congrArg π (toP_eq_zero_of_all Emu Emu_zero)
  rw [Emu, π_fin13, π_foldN] at h
  simp only [toP_addL, map_add, π_pw, map_zero, map_pow] at h
  simp only [μ, add_comp, pow_comp, X_comp, one_comp, map_add, map_pow, map_one]
  linear_combination h

end P13

open P13 in
theorem p13_not (m : ℤ) (hm : m % 8 = 5) :
    ¬ ∃ Q : ℤ[X], cyclotomic 13 ℤ ∣ (1 + 2 * Q.comp (X + X ^ 12)) ^ 2 - C m + 4 * X + 4 * X ^ 12 := by
  rintro ⟨Q, hQ⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = 8 * t + 5 := ⟨m / 8, by omega⟩
  set q := Q.comp (X + X ^ 12) with hq
  have e : (1 + 2 * q) ^ 2 - C (8 * t + 5) + 4 * X + 4 * X ^ 12 =
      4 * (q ^ 2 + q + X + X ^ 12 - C (2 * t + 1)) := by
    simp only [map_add, map_mul, map_ofNat, map_one]; ring
  rw [e] at hQ
  have hF := dvd_of_dvd_four_mul hQ
  -- 𝔽₂[X]/(Φ₁₃) 로
  have hF2 := Polynomial.map_dvd (Int.castRingHom K) hF
  rw [map_cyclotomic] at hF2
  have h0 := (AdjoinRoot.mk_eq_zero (f := Φ)).mpr hF2
  set Qb := Q.map (Int.castRingHom K) with hQb
  have hqb : q.map (Int.castRingHom K) = Qb.comp (X + X ^ 12) := by
    rw [hq, Polynomial.map_comp, hQb]; simp
  have hc : (C ((Int.castRingHom K) (2 * t + 1)) : K[X]) = 1 := by
    rw [map_add, map_mul, map_one, map_ofNat, show (2 : K) = 0 by decide, zero_mul, zero_add,
      map_one]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, hqb, hc] at h0
  -- Qb = R + μ S
  set R := Qb %ₘ μ with hR
  have hRdeg : R.natDegree < 6 := by
    have := natDegree_modByMonic_lt Qb μ_monic (by
      intro h1; have := μ_natDegree; rw [h1, natDegree_one] at this; omega)
    rwa [μ_natDegree] at this
  have hsplit : Qb = R + μ * (Qb /ₘ μ) := (modByMonic_add_div Qb μ).symm
  have hy : π (Qb.comp (X + X ^ 12)) = π (toP (Yl (R.coeff 0) (R.coeff 1) (R.coeff 2)
      (R.coeff 3) (R.coeff 4) (R.coeff 5))) := by
    rw [hsplit, add_comp, mul_comp, map_add, map_mul, π_μ, zero_mul, add_zero]
    show π (eval₂ C (X + X ^ 12) R) = _
    rw [eval₂_eq_sum_range' C hRdeg]
    simp only [Yl, toP_addL, toP_scal, map_add, map_mul, π_pw, map_pow,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  simp only [map_sub, map_add, map_pow, map_one, hy] at h0
  obtain ⟨hl, h12, n, hn, hne⟩ := Ef_ok (R.coeff 0) (R.coeff 1) (R.coeff 2) (R.coeff 3)
    (R.coeff 4) (R.coeff 5)
  set E := Ef (R.coeff 0) (R.coeff 1) (R.coeff 2) (R.coeff 3) (R.coeff 4) (R.coeff 5) with hE
  have h2 : (2 : AdjoinRoot Φ) = 0 := by
    have h2' : (2 : K[X]) = 0 := by
      rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm, show (2 : K) = 0 by decide, map_zero]
    rw [← map_ofNat π 2, h2', map_zero]
  have h1 : π (toP [1]) = 1 := by simp [toP]
  have hπE : π (toP E) = 0 := by
    rw [hE, Ef, π_fin13, π_foldN]
    simp only [toP_addL, toP_mulL, map_add, map_mul, tailL, π_lam, map_pow, h1]
    linear_combination h0 + h2
  have hdvd := (AdjoinRoot.mk_eq_zero (f := Φ)).mp hπE
  have hdeg : (toP E).natDegree < (Φ).natDegree := by
    rw [natDegree_cyclotomic, Nat.totient_prime (by norm_num)]
    have : (toP E).natDegree ≤ 11 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_toP]
      rcases Nat.lt_or_ge N 13 with h | h
      · rw [show N = 12 by omega]; exact h12
      · exact List.getD_eq_default _ _ (by omega)
    omega
  have hz := eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
  apply hne
  rw [← coeff_toP, hz, coeff_zero]

theorem p7_m21 : ¬ SqModCyclo 7 21 :=
  not_sqModCyclo_of_tst (ℓ := 43) (z := 41) (r := 21) (j := 3) (by norm_num) (by norm_num)
    (by norm_num) (by decide +kernel) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)

end EvenExcess2
