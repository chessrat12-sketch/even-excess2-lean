import EvenExcess2.Defs

/-!
# {2,3}-매끄러운 L 에서의 비분할 (`¬ SqModCyclo L m`, m ≡ 5 mod 8, m ≥ 21)

핵심 (`key`): `Φ_L = X^{2n} + ε X^n + 1` 이면 `SqModCyclo L m` 에서
`t² = W_n(m) + ε·4ⁿ` 인 정수 t 가 나온다. 여기서 `W_0 = 2, W_1 = m, W_{n+2} = m W_{n+1} − 16 W_n`
(`W_n = 4ⁿ D_n(m/4)`, D 는 Dickson 다항식).

증명: s = P(ζ) 는 모든 켤레에서 실수이다 (s² = m − 4λ > 0). `Q(x + x⁻¹) = P(x) + P(x⁻¹)` 인
정수 다항식 Q 를 Dickson 다항식으로 만들고, `Ψ = D_n + ε` (근은 λ 값들) 와의 종결식
`R = Res(Ψ, Q) ∈ ℤ` 를 보면 `R² = ∏ (2s)² = 16ⁿ Ψ(m/4) = 4ⁿ (W_n + ε 4ⁿ)`.

* `ε = ±1`, n 홀수 ≥ 3 (L = 3^b, 2·3^b, b ≥ 2) 또는 `ε = 0, n = 1` (L = 4): mod 8 로 5 ⇒ 제곱수 아님.
* n = 2j 짝수 (L = 2^a·3^b, a ≥ 2; L = 2^a, a ≥ 3): `W_{2j} = W_j² − 2·16^j` 이라
  `t² = Y² − K` (K = 3·16^j 또는 2·16^j), 그러면 `4Y ≤ K + 4` 인데 `W_j ≥ 21·19^{j−1}` 로 모순.
* L = 1, 2: m ∓ 8 ≡ 5 (mod 8).
-/

namespace EvenExcess2

namespace Smooth

open Polynomial Complex

/-- `W_n(m) = ρⁿ + ρ̄ⁿ` (ρ + ρ̄ = m, ρρ̄ = 16). -/
def W (m : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => m
  | (n + 2) => m * W m (n + 1) - 16 * W m n

lemma W_eq (m : ℤ) : ∀ n, (W m n : ℂ) = 4 ^ n * (dickson 1 (1 : ℂ) n).eval ((m : ℂ) / 4)
  | 0 => by simp [W, dickson_zero]; norm_num
  | 1 => by simp [W, dickson_one]; ring
  | (n + 2) => by
    rw [dickson_add_two]
    simp only [W, eval_sub, eval_mul, eval_X, eval_C]
    push_cast
    rw [W_eq m n, W_eq m (n + 1)]
    ring

lemma W_double (m : ℤ) (j : ℕ) : W m (2 * j) = W m j ^ 2 - 2 * 16 ^ j := by
  have h : (W m (2 * j) : ℂ) = ((W m j ^ 2 - 2 * 16 ^ j : ℤ) : ℂ) := by
    push_cast
    rw [show (16 : ℂ) ^ j = 4 ^ (2 * j) by rw [pow_mul]; norm_num]
    rw [W_eq, W_eq, dickson_one_one_mul, eval_comp, dickson_two]
    simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    norm_num
    ring
  exact_mod_cast h

lemma cast8 (m : ℤ) (hm : m % 8 = 5) : (m : ZMod 8) = 5 := by
  have h : m = 8 * (m / 8) + 5 := by omega
  rw [h]; push_cast
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8]; ring

lemma W_ZMod8 (m : ℤ) (hm : m % 8 = 5) : ∀ n, (W m (n + 1) : ZMod 8) = 5 ^ (n + 1)
  | 0 => by
    have : (m : ZMod 8) = 5 := cast8 m hm
    simp only [zero_add, W, pow_one]; exact this
  | 1 => by
    have : (m : ZMod 8) = 5 := cast8 m hm
    show ((m * W m 1 - 16 * W m 0 : ℤ) : ZMod 8) = 5 ^ 2
    simp only [W]; push_cast; rw [this]; decide
  | (n + 2) => by
    have : (m : ZMod 8) = 5 := cast8 m hm
    show ((m * W m (n + 2) - 16 * W m (n + 1) : ℤ) : ZMod 8) = 5 ^ (n + 3)
    push_cast
    rw [this, W_ZMod8 m hm (n + 1), W_ZMod8 m hm n]
    have h16 : (16 : ZMod 8) = 0 := by decide
    rw [h16]; ring

lemma W_odd_ZMod8 (m : ℤ) (hm : m % 8 = 5) (n : ℕ) (hn : Odd n) : (W m n : ZMod 8) = 5 := by
  obtain ⟨k, rfl⟩ := hn
  rw [W_ZMod8 m hm (2 * k), pow_succ, pow_mul]
  have : (5 : ZMod 8) ^ 2 = 1 := by decide
  rw [this, one_pow, one_mul]

lemma not_sq_of_ZMod8 (N : ℤ) (hN : (N : ZMod 8) = 5) : ¬ ∃ t : ℤ, t ^ 2 = N := by
  rintro ⟨t, ht⟩
  have h := congrArg (Int.cast : ℤ → ZMod 8) ht
  push_cast at h
  rw [hN] at h
  generalize (t : ZMod 8) = x at h
  revert x; decide

lemma W_growth (m : ℤ) (hm : 21 ≤ m) : ∀ j, 0 < W m (j + 1) ∧ 19 * W m (j + 1) ≤ W m (j + 2)
  | 0 => by
    show 0 < m ∧ 19 * m ≤ m * m - 16 * 2
    constructor <;> nlinarith
  | (j + 1) => by
    obtain ⟨h1, h2⟩ := W_growth m hm j
    show 0 < W m (j + 2) ∧ 19 * W m (j + 2) ≤ m * W m (j + 2) - 16 * W m (j + 1)
    have hp : 0 < W m (j + 2) := by linarith
    refine ⟨hp, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hm hp.le]

lemma W_lower (m : ℤ) (hm : 21 ≤ m) : ∀ j, 21 * 19 ^ j ≤ W m (j + 1)
  | 0 => by show 21 * 1 ≤ m; linarith
  | (j + 1) => by
    have h := W_lower m hm j
    have h2 := (W_growth m hm j).2
    rw [pow_succ]
    linarith

lemma W_big (m : ℤ) (hm : 21 ≤ m) (i : ℕ) : 3 * 16 ^ (i + 1) + 4 < 4 * W m (i + 1) := by
  have h := W_lower m hm i
  have h1 : (16 : ℤ) ^ i ≤ 19 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have h2 : (1 : ℤ) ≤ 16 ^ i := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

lemma sq_sub_bound (Y K t : ℤ) (hY : 0 < Y) (hK : 0 < K) (hKe : Even K)
    (h : t ^ 2 = Y ^ 2 - K) : 4 * Y ≤ K + 4 := by
  have hu0 : 0 ≤ |t| := abs_nonneg t
  have hu : |t| ^ 2 = Y ^ 2 - K := by rw [sq_abs]; exact h
  have hlt : |t| < Y := by
    by_contra hh
    push_neg at hh
    nlinarith
  have hde : (Y - |t|) * (Y + |t|) = K := by linear_combination (-1 : ℤ) * hu
  have hev : Even (Y - |t|) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have he : Odd (Y + |t|) := by
      have : Y + |t| = 2 * Y - (Y - |t|) := by ring
      rw [this]; exact Even.sub_odd (even_two_mul Y) hodd
    have := hodd.mul he
    rw [hde] at this
    exact (Int.not_even_iff_odd.2 this) hKe
  have hev2 : Even (Y + |t|) := by
    have : Y + |t| = 2 * Y - (Y - |t|) := by ring
    rw [this]; exact (even_two_mul Y).sub hev
  obtain ⟨a, ha⟩ := hev
  obtain ⟨b, hb⟩ := hev2
  have hd2 : 2 ≤ Y - |t| := by omega
  have he2 : 2 ≤ Y + |t| := by omega
  nlinarith [mul_nonneg (sub_nonneg.2 hd2) (sub_nonneg.2 he2)]

/-! ## Dickson 다항식 -/

lemma dickson_monic : ∀ n : ℕ,
    (dickson 1 (1 : ℂ) (n + 1)).Monic ∧ (dickson 1 (1 : ℂ) (n + 1)).natDegree = n + 1
  | 0 => by simp [dickson_one]
  | 1 => by
    have h2 : dickson 1 (1 : ℂ) 2 = X ^ 2 - C 2 := by
      rw [dickson_two]; simp; norm_num; exact (map_ofNat C 2).symm
    show (dickson 1 (1 : ℂ) 2).Monic ∧ (dickson 1 (1 : ℂ) 2).natDegree = 2
    rw [h2]
    exact ⟨monic_X_pow_sub_C _ (by norm_num), natDegree_X_pow_sub_C _⟩
  | (n + 2) => by
    obtain ⟨h1, d1⟩ := dickson_monic (n + 1)
    obtain ⟨h0, d0⟩ := dickson_monic n
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, dickson_add_two, C_1, one_mul]
    have hXm : (X * dickson 1 (1 : ℂ) (n + 1 + 1)).Monic := monic_X.mul h1
    have hXd : (X * dickson 1 (1 : ℂ) (n + 1 + 1)).natDegree = n + 3 := by
      rw [natDegree_X_mul h1.ne_zero, d1]
    have hlt : (dickson 1 (1 : ℂ) (n + 1)).natDegree <
        (X * dickson 1 (1 : ℂ) (n + 1 + 1)).natDegree := by rw [hXd, d0]; omega
    exact ⟨hXm.sub_of_left (degree_lt_degree hlt),
      by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hXd]⟩

lemma aeval_dickson (x y : ℂ) (h : x * y = 1) (i : ℕ) :
    aeval (x + y) (dickson 1 (1 : ℤ) i) = x ^ i + y ^ i := by
  rw [aeval_def, eval₂_eq_eval_map, map_dickson, map_one]
  exact dickson_one_one_eval_add_inv x y h i

/-- `Q(x + x⁻¹) = P(x) + P(x⁻¹)`. -/
noncomputable def Q (P : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i) * dickson 1 1 i

lemma aeval_Q (P : ℤ[X]) (x y : ℂ) (h : x * y = 1) :
    aeval (x + y) (Q P) = aeval x P + aeval y P := by
  unfold Q
  simp only [map_sum, map_mul, eq_intCast, map_intCast, aeval_dickson x y h]
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [zsmul_eq_mul]
  ring

lemma aeval_conj (P : ℤ[X]) (z : ℂ) :
    aeval (starRingEnd ℂ z) P = starRingEnd ℂ (aeval z P) :=
  aeval_algHom_apply ((starRingEnd ℂ).toIntAlgHom) z P

lemma add_conj_sq (z : ℂ) (u : ℝ) (hu : 0 < u) (h : z ^ 2 = u) :
    (z + starRingEnd ℂ z) ^ 2 = 4 * u := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hb : z.im = 0 := by
    have : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · rw [h0] at hre; nlinarith [mul_self_nonneg z.im]
    · exact h0
  have : (2 * z.re) ^ 2 = 4 * u := by
    rw [hb] at hre; linear_combination 4 * hre
  rw [Complex.add_conj]
  exact_mod_cast this

/-! ## 핵심 -/

theorem key (L n : ℕ) (ε : ℤ) (hn : 1 ≤ n) (hL : 0 < L)
    (hcyc : cyclotomic L ℤ = X ^ (2 * n) + C ε * X ^ n + 1)
    (m : ℤ) (hm : 9 ≤ m) (hsq : SqModCyclo L m) :
    ∃ t : ℤ, t ^ 2 = W m n + ε * 4 ^ n := by
  obtain ⟨P, T, hT⟩ := hsq
  have hroot : ∀ x : ℂ, x ^ (2 * n) + ε * x ^ n + 1 = 0 →
      x ^ L = 1 ∧ (aeval x P) ^ 2 = m - 4 * x - 4 * x ^ (L - 1) := by
    intro x hx
    have hc : aeval x (cyclotomic L ℤ) = 0 := by
      rw [hcyc]
      simp only [map_add, map_mul, map_pow, aeval_X, map_one, eq_intCast, map_intCast]
      exact hx
    refine ⟨?_, ?_⟩
    · obtain ⟨U, hU⟩ := cyclotomic.dvd_X_pow_sub_one L ℤ
      have := congrArg (aeval x) hU
      simp only [map_sub, map_pow, aeval_X, map_one, map_mul, hc, zero_mul] at this
      exact sub_eq_zero.1 this
    · have := congrArg (aeval x) hT
      simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_intCast, eq_intCast, hc, zero_mul,
        map_ofNat] at this
      linear_combination this
  -- Ψ = D_n + ε
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℤ[X], Ψ = dickson 1 1 n + C ε := ⟨_, rfl⟩
  have hΨc : Ψ.map (algebraMap ℤ ℂ) = dickson 1 (1 : ℂ) n + C (ε : ℂ) := by
    rw [hΨ, Polynomial.map_add, map_dickson, map_C, map_one, eq_intCast]
  obtain ⟨hmon, hdeg⟩ : (dickson 1 (1 : ℂ) n).Monic ∧ (dickson 1 (1 : ℂ) n).natDegree = n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact dickson_monic k
  have hdeg' : (dickson 1 (1 : ℂ) n).degree = n := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
  have hΨmon : (Ψ.map (algebraMap ℤ ℂ)).Monic := by
    rw [hΨc]
    refine hmon.add_of_left ?_
    exact degree_lt_degree (by rw [natDegree_C, hdeg]; omega)
  have hΨdeg : (Ψ.map (algebraMap ℤ ℂ)).natDegree = n := by
    rw [hΨc, natDegree_add_C, hdeg]
  have hsplit : (Ψ.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  -- 각 근에서의 인수
  have hfac : ∀ r ∈ (Ψ.map (algebraMap ℤ ℂ)).roots,
      ((Q P).map (algebraMap ℤ ℂ)).eval r ^ 2 = 16 * ((m : ℂ) / 4 - r) := by
    intro r hr
    have hr0 : (Ψ.map (algebraMap ℤ ℂ)).eval r = 0 := (mem_roots hΨmon.ne_zero).1 hr
    rw [hΨc, eval_add, eval_C] at hr0
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (r ^ 2 - 4) (n := 2) (by norm_num)
    set x := (r + s) / 2 with hxdef
    set y := (r - s) / 2 with hydef
    have hxy : x * y = 1 := by rw [hxdef, hydef]; linear_combination (-1 / 4 : ℂ) * hs
    have hsum : x + y = r := by rw [hxdef, hydef]; ring
    have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
    rw [← hsum, dickson_one_one_eval_add_inv x y hxy] at hr0
    have hpow : x ^ n * y ^ n = 1 := by rw [← mul_pow, hxy, one_pow]
    have hxroot : x ^ (2 * n) + ε * x ^ n + 1 = 0 := by
      linear_combination x ^ n * hr0 - hpow
    obtain ⟨hxL, hPx⟩ := hroot x hxroot
    have hL1 : x ^ (L - 1) * x = 1 := by rw [← pow_succ, Nat.sub_add_cancel hL, hxL]
    have hxinv : x ^ (L - 1) = y := by linear_combination (-x ^ (L - 1)) * hxy + y * hL1
    have hnorm : ‖x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hxL (by omega)
    have hconj : starRingEnd ℂ x = y := by
      have h1 : x * starRingEnd ℂ x = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
      exact mul_left_cancel₀ hx0 (h1.trans hxy.symm)
    -- w = m − 4r 은 양의 실수
    have hw : (m : ℂ) - 4 * x - 4 * x ^ (L - 1) = ((m - 8 * x.re : ℝ) : ℂ) := by
      rw [hxinv, ← hconj]
      have := Complex.add_conj x
      push_cast at this ⊢
      linear_combination (-4 : ℂ) * this
    have hu : 0 < (m : ℝ) - 8 * x.re := by
      have h1 : x.re ≤ 1 := hnorm ▸ Complex.re_le_norm x
      have h2 : (9 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    rw [hw] at hPx
    have h4 := add_conj_sq (aeval x P) _ hu hPx
    rw [eval_map_algebraMap, ← hsum, aeval_Q P x y hxy, ← hconj, aeval_conj, h4]
    rw [← hw, hxinv, hconj]
    ring
  -- 종결식
  have hres := resultant_eq_prod_eval (Ψ.map (algebraMap ℤ ℂ)) ((Q P).map (algebraMap ℤ ℂ))
    (Q P).natDegree natDegree_map_le hsplit
  rw [resultant_map_map, hΨmon.leadingCoeff, one_pow, one_mul, eq_intCast] at hres
  generalize resultant Ψ (Q P) (Ψ.map (algebraMap ℤ ℂ)).natDegree (Q P).natDegree = R at hres
  have hsqR : (R : ℂ) ^ 2 = 16 ^ n * (Ψ.map (algebraMap ℤ ℂ)).eval ((m : ℂ) / 4) := by
    rw [hres, ← Multiset.prod_map_pow, Multiset.map_congr rfl hfac, Multiset.prod_map_mul,
      Multiset.map_const', Multiset.prod_replicate, ← hsplit.natDegree_eq_card_roots, hΨdeg,
      ← hsplit.eval_eq_prod_roots_of_monic hΨmon]
  have hZc : (R : ℂ) ^ 2 = (((4 : ℤ) ^ n * (W m n + ε * 4 ^ n) : ℤ) : ℂ) := by
    rw [hsqR, hΨc, eval_add, eval_C]
    push_cast
    rw [W_eq m n, show (16 : ℂ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]
    ring
  have hZ : R ^ 2 = 4 ^ n * (W m n + ε * 4 ^ n) := by exact_mod_cast hZc
  have h4 : (4 : ℤ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hdvd : (2 : ℤ) ^ n ∣ R := by
    rw [← UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero, hZ, ← h4]
    exact dvd_mul_right _ _
  obtain ⟨t, rfl⟩ := hdvd
  refine ⟨t, ?_⟩
  have h4ne : (4 : ℤ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h4ne
  rw [← hZ, h4]
  ring

/-! ## 원분 다항식의 모양 -/

lemma cyc_three_pow (c : ℕ) :
    cyclotomic (3 ^ (c + 1)) ℤ = X ^ (2 * 3 ^ c) + C 1 * X ^ (3 ^ c) + 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_three]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, C_1, one_mul]
  rw [← pow_mul, mul_comm (3 ^ c) 2]
  ring

lemma cyc_two_pow (c : ℕ) :
    cyclotomic (2 ^ (c + 2)) ℤ = X ^ (2 * 2 ^ c) + C 0 * X ^ (2 ^ c) + 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, C_0, zero_mul,
    add_zero]
  rw [show 2 ^ (c + 1) = 2 * 2 ^ c by ring]
  ring

lemma cyc_six_step (k p : ℕ) (hp : p ∣ 6 * k)
    (h : cyclotomic (6 * k) ℤ = X ^ (2 * k) - X ^ k + 1) :
    cyclotomic (6 * (k * p)) ℤ = X ^ (2 * (k * p)) - X ^ (k * p) + 1 := by
  rw [show 6 * (k * p) = 6 * k * p by ring, ← expand_cyclotomic_of_dvd hp ℤ, h]
  simp only [map_sub, map_add, map_pow, expand_X, map_one, ← pow_mul]
  rw [show p * (2 * k) = 2 * (k * p) by ring, show p * k = k * p by ring]

lemma cyc_six_two_pow : ∀ i : ℕ,
    cyclotomic (6 * 2 ^ i) ℤ = X ^ (2 * 2 ^ i) - X ^ (2 ^ i) + 1
  | 0 => by norm_num [cyclotomic_six]
  | (i + 1) => by
    have := cyc_six_step (2 ^ i) 2 (Dvd.dvd.mul_right (by norm_num) _) (cyc_six_two_pow i)
    rwa [← pow_succ] at this

lemma cyc_six_mul (i : ℕ) : ∀ j : ℕ,
    cyclotomic (6 * (2 ^ i * 3 ^ j)) ℤ = X ^ (2 * (2 ^ i * 3 ^ j)) - X ^ (2 ^ i * 3 ^ j) + 1
  | 0 => by simpa using cyc_six_two_pow i
  | (j + 1) => by
    have := cyc_six_step (2 ^ i * 3 ^ j) 3 (Dvd.dvd.mul_right (by norm_num) _) (cyc_six_mul i j)
    rwa [mul_assoc, ← pow_succ] at this

/-! ## 결론들 -/

theorem not_sq_one (m : ℤ) (hm8 : m % 8 = 5) : ¬ SqModCyclo 1 m := by
  rintro ⟨P, T, hT⟩
  have := congrArg (eval 1) hT
  simp only [cyclotomic_one, eval_mul, eval_sub, eval_X, eval_one, sub_self, zero_mul,
    eval_add, eval_pow, eval_C, eval_ofNat, one_pow, pow_zero, mul_one] at this
  refine not_sq_of_ZMod8 (m - 8) ?_ ⟨eval 1 P, by linear_combination this⟩
  have : (m : ZMod 8) = 5 := cast8 m hm8
  push_cast; rw [this]; decide

theorem not_sq_two (m : ℤ) (hm8 : m % 8 = 5) : ¬ SqModCyclo 2 m := by
  rintro ⟨P, T, hT⟩
  have := congrArg (eval (-1)) hT
  simp only [cyclotomic_two, eval_mul, eval_sub, eval_X, eval_one, eval_add, neg_add_cancel,
    zero_mul, eval_pow, eval_C, eval_ofNat, pow_one] at this
  refine not_sq_of_ZMod8 (m + 8) ?_ ⟨eval (-1) P, by linear_combination this⟩
  have : (m : ZMod 8) = 5 := cast8 m hm8
  push_cast; rw [this]; decide

theorem not_sq_two_pow (a : ℕ) (ha : 2 ≤ a) (m : ℤ) (hm8 : m % 8 = 5) (hm : 21 ≤ m) :
    ¬ SqModCyclo (2 ^ a) m := by
  intro hsq
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  obtain ⟨t, ht⟩ := key _ (2 ^ c) 0 (Nat.one_le_two_pow) (by positivity) (cyc_two_pow c) m
    (by linarith) hsq
  rw [zero_mul, add_zero] at ht
  rcases c with _ | c
  · -- L = 4: t² = m
    refine not_sq_of_ZMod8 (W m 1) ?_ ⟨t, ht⟩
    exact W_odd_ZMod8 m hm8 1 odd_one
  · rw [show 2 ^ (c + 1) = 2 * 2 ^ c by ring, W_double] at ht
    obtain ⟨i, hi⟩ : ∃ i, 2 ^ c = i + 1 := ⟨2 ^ c - 1, by have := Nat.one_le_two_pow (n := c); omega⟩
    rw [hi] at ht
    have hY := (W_growth m hm i).1
    have hb := sq_sub_bound (W m (i + 1)) (2 * 16 ^ (i + 1)) t hY (by positivity)
      (even_two_mul _) ht
    have := W_big m hm i
    have : (0 : ℤ) ≤ 16 ^ (i + 1) := by positivity
    linarith

theorem not_sq_three_pow (b : ℕ) (hb : 2 ≤ b) (m : ℤ) (hm8 : m % 8 = 5) (hm : 21 ≤ m) :
    ¬ SqModCyclo (3 ^ b) m := by
  intro hsq
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hc1 : 1 ≤ c := by omega
  obtain ⟨t, ht⟩ := key _ (3 ^ c) 1 (Nat.one_le_pow _ _ (by norm_num)) (by positivity)
    (cyc_three_pow c) m (by linarith) hsq
  refine not_sq_of_ZMod8 _ ?_ ⟨t, ht⟩
  have hodd : Odd (3 ^ c) := Odd.pow (by decide)
  have h4 : (4 : ZMod 8) ^ (3 ^ c) = 0 := by
    have : 2 ≤ 3 ^ c := by
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
    obtain ⟨k, hk⟩ : ∃ k, 3 ^ c = k + 2 := ⟨3 ^ c - 2, by omega⟩
    rw [hk, pow_add]
    have : (4 : ZMod 8) ^ 2 = 0 := by decide
    rw [this, mul_zero]
  push_cast
  rw [W_odd_ZMod8 m hm8 _ hodd, h4]
  decide

theorem not_sq_two_three_pow (b : ℕ) (hb : 2 ≤ b) (m : ℤ) (hm8 : m % 8 = 5) (hm : 21 ≤ m) :
    ¬ SqModCyclo (2 * 3 ^ b) m := by
  intro hsq
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hc1 : 1 ≤ c := by omega
  have hcyc : cyclotomic (2 * 3 ^ (c + 1)) ℤ = X ^ (2 * 3 ^ c) + C (-1) * X ^ (3 ^ c) + 1 := by
    have := cyc_six_mul 0 c
    rw [show 2 * 3 ^ (c + 1) = 6 * (2 ^ 0 * 3 ^ c) by ring, this]
    simp only [pow_zero, one_mul, map_neg, C_1, neg_mul]
    ring
  obtain ⟨t, ht⟩ := key _ (3 ^ c) (-1) (Nat.one_le_pow _ _ (by norm_num)) (by positivity)
    hcyc m (by linarith) hsq
  refine not_sq_of_ZMod8 _ ?_ ⟨t, ht⟩
  have hodd : Odd (3 ^ c) := Odd.pow (by decide)
  have h4 : (4 : ZMod 8) ^ (3 ^ c) = 0 := by
    have : 2 ≤ 3 ^ c := by
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) hc1
    obtain ⟨k, hk⟩ : ∃ k, 3 ^ c = k + 2 := ⟨3 ^ c - 2, by omega⟩
    rw [hk, pow_add]
    have : (4 : ZMod 8) ^ 2 = 0 := by decide
    rw [this, mul_zero]
  push_cast
  rw [W_odd_ZMod8 m hm8 _ hodd, h4]
  decide

theorem not_sq_smooth (a b : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (m : ℤ) (hm8 : m % 8 = 5)
    (hm : 21 ≤ m) : ¬ SqModCyclo (2 ^ a * 3 ^ b) m := by
  intro hsq
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
  set j := 2 ^ c * 3 ^ d with hj
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcyc : cyclotomic (2 ^ (c + 2) * 3 ^ (d + 1)) ℤ =
      X ^ (2 * (2 * j)) + C (-1) * X ^ (2 * j) + 1 := by
    have := cyc_six_mul (c + 1) d
    rw [show 2 ^ (c + 2) * 3 ^ (d + 1) = 6 * (2 ^ (c + 1) * 3 ^ d) by ring, this,
      show 2 ^ (c + 1) * 3 ^ d = 2 * j by rw [hj]; ring]
    simp only [map_neg, C_1, neg_mul, one_mul]
    ring
  obtain ⟨t, ht⟩ := key _ (2 * j) (-1) (by omega) (by positivity) hcyc m (by linarith) hsq
  rw [W_double] at ht
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [hi] at ht
  have ht' : t ^ 2 = W m (i + 1) ^ 2 - 3 * 16 ^ (i + 1) := by
    rw [ht, show (4 : ℤ) ^ (2 * (i + 1)) = 16 ^ (i + 1) by rw [pow_mul]; norm_num]
    ring
  have hY := (W_growth m hm i).1
  have hev : Even (3 * (16 : ℤ) ^ (i + 1)) :=
    (Int.even_mul).2 (Or.inr ((Int.even_pow).2 ⟨by decide, by omega⟩))
  have hb' := sq_sub_bound (W m (i + 1)) (3 * 16 ^ (i + 1)) t hY (by positivity) hev ht'
  have := W_big m hm i
  linarith

/-- 종합: {2,3}-매끄러운 L 중 3, 6 을 뺀 모든 L. -/
theorem not_sq_23smooth (a b : ℕ) (m : ℤ) (hm8 : m % 8 = 5) (hm : 21 ≤ m)
    (h3 : 2 ^ a * 3 ^ b ≠ 3) (h6 : 2 ^ a * 3 ^ b ≠ 6) : ¬ SqModCyclo (2 ^ a * 3 ^ b) m := by
  rcases Nat.lt_or_ge b 1 with hb | hb
  · obtain rfl : b = 0 := by omega
    rw [pow_zero, mul_one]
    rcases Nat.lt_or_ge a 2 with ha | ha
    · interval_cases a
      · exact not_sq_one m hm8
      · exact not_sq_two m hm8
    · exact not_sq_two_pow a ha m hm8 hm
  · rcases Nat.lt_or_ge a 2 with ha | ha
    · interval_cases a
      · rw [pow_zero, one_mul] at h3 ⊢
        have hb2 : 2 ≤ b := by
          by_contra hh
          obtain rfl : b = 1 := by omega
          exact h3 rfl
        exact not_sq_three_pow b hb2 m hm8 hm
      · rw [pow_one] at h6 ⊢
        have hb2 : 2 ≤ b := by
          by_contra hh
          obtain rfl : b = 1 := by omega
          exact h6 rfl
        exact not_sq_two_three_pow b hb2 m hm8 hm
    · exact not_sq_smooth a b ha hb m hm8 hm

end Smooth

end EvenExcess2

#print axioms EvenExcess2.Smooth.key
#print axioms EvenExcess2.Smooth.not_sq_one
#print axioms EvenExcess2.Smooth.not_sq_two
#print axioms EvenExcess2.Smooth.not_sq_two_pow
#print axioms EvenExcess2.Smooth.not_sq_three_pow
#print axioms EvenExcess2.Smooth.not_sq_two_three_pow
#print axioms EvenExcess2.Smooth.not_sq_smooth
#print axioms EvenExcess2.Smooth.not_sq_23smooth
