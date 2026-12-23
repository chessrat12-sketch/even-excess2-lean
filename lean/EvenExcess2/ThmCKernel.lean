import EvenExcess2.Defs

/-!
# 정리 C 의 유한 판정 — 핵심 보조정리와 커널 판정기

`Φ_p ∣ P² − m + 4X + 4X^{p−1}` (ℤ[X]) 이면, ZMod ℓ 의 모든 원시 p 제곱근 `w` 에서
`m − 4(w + w^{p−1})` 은 제곱수다. 그러므로 어떤 `w` 에서 비제곱이면 그런 `P` 는 없다.

판정기 (`tst`, `anyJ`, `chk`) 는 `Nat.rec` 와 커널 가속 `Nat` 연산만 쓰는 Bool 함수다.
`decide +kernel` 로 커널이 직접 계산한다 (native_decide 없음).
-/

namespace EvenExcess2

open Polynomial

/-- 핵심: 분할되면 모든 원시근에서 제곱수. -/
lemma isSquare_of_sqModCyclo {ℓ p : ℕ} [Fact ℓ.Prime] (hp : 0 < p) {m : ℤ}
    (h : SqModCyclo p m) {w : ZMod ℓ} (hw : IsPrimitiveRoot w p) :
    IsSquare ((m : ZMod ℓ) - 4 * (w + w ^ (p - 1))) := by
  have hcyc : (cyclotomic p (ZMod ℓ)).eval w = 0 := hw.isRoot_cyclotomic hp
  obtain ⟨P, Q, hPQ⟩ := h
  have := congrArg (fun F => (F.map (Int.castRingHom (ZMod ℓ))).eval w) hPQ
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_ofNat, map_cyclotomic, Polynomial.map_X, Polynomial.map_C, eval_mul, eval_sub,
    eval_add, eval_pow, eval_X, eval_C, eval_ofNat, hcyc, zero_mul] at this
  refine ⟨(P.map (Int.castRingHom (ZMod ℓ))).eval w, ?_⟩
  simp only [eq_intCast] at this
  linear_combination -this

/-! ## 커널 판정기 -/

/-- `a^e mod ℓ` 을 `a^e = (a^128)^(e/128) · a^(e%128)` 로 계산 (커널에서 수가 작게 유지됨). -/
def pw (a e ℓ : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow a 128) ℓ) (Nat.div e 128)) ℓ)
    (Nat.mod (Nat.pow a (Nat.mod e 128)) ℓ)) ℓ

/-- Euler 판정: `r − 4(z^j + z^{p−j})` 가 법 ℓ 비잉여인가 (`a^{ℓ/2} ≡ −1`).
커널의 Nat 가속(GMP)이 바로 걸리도록 `Nat.*` 함수를 직접 쓴다. -/
def tst (ℓ p z r j : ℕ) : Bool :=
  Nat.beq
    (pw (Nat.mod (Nat.add r (Nat.mul 4 (Nat.sub (Nat.mul 2 ℓ)
      (Nat.add (pw z j ℓ) (pw z (Nat.sub p j) ℓ))))) ℓ) (Nat.div ℓ 2) ℓ)
    (Nat.sub ℓ 1)

/-- `j ∈ [1, J]` 중 하나가 `tst` 를 통과하는가 (j = J 부터 내려가며). -/
noncomputable def anyJ (ℓ p z r J : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i ih => tst ℓ p z r (Nat.succ i) || ih) J

/-- 모든 `r ∈ [lo, lo + n)` 에서 `anyJ … r ((p−1)/2)` 가 참인가. -/
noncomputable def chk (ℓ p z lo n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i ih => anyJ ℓ p z (Nat.add lo i) (Nat.div (Nat.sub p 1) 2) && ih) n

theorem pw_eq (a e ℓ : ℕ) : pw a e ℓ = a ^ e % ℓ := by
  show ((a ^ 128 % ℓ) ^ (e / 128) % ℓ * (a ^ (e % 128) % ℓ)) % ℓ = a ^ e % ℓ
  rw [← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]

theorem tst_spec {ℓ p z r j : ℕ} (h : tst ℓ p z r j = true) :
    ((r + 4 * (2 * ℓ - (z ^ j % ℓ + z ^ (p - j) % ℓ))) % ℓ) ^ (ℓ / 2) % ℓ = ℓ - 1 := by
  have h1 := Nat.eq_of_beq_eq_true h
  simp only [pw_eq] at h1
  exact h1

theorem anyJ_spec {ℓ p z r J : ℕ} (h : anyJ ℓ p z r J = true) :
    ∃ j, 1 ≤ j ∧ j ≤ J ∧ tst ℓ p z r j = true := by
  induction J with
  | zero => exact absurd (h : false = true) Bool.false_ne_true
  | succ J ih =>
    have h' : (tst ℓ p z r (J + 1) || anyJ ℓ p z r J) = true := h
    simp only [Bool.or_eq_true] at h'
    rcases h' with h1 | h2
    · exact ⟨J + 1, by omega, Nat.le_refl _, h1⟩
    · obtain ⟨j, hj1, hj2, hj3⟩ := ih h2
      exact ⟨j, hj1, by omega, hj3⟩

theorem chk_succ (ℓ p z lo n : ℕ) :
    chk ℓ p z lo (n + 1) = (anyJ ℓ p z (lo + n) ((p - 1) / 2) && chk ℓ p z lo n) := rfl

theorem chk_spec {ℓ p z lo n : ℕ} (h : chk ℓ p z lo n = true) :
    ∀ i < n, anyJ ℓ p z (lo + i) ((p - 1) / 2) = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [chk_succ, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih h.2 i hi
    · exact h.1

theorem chk_add (ℓ p z lo a b : ℕ) :
    chk ℓ p z lo (a + b) = (chk ℓ p z (lo + a) b && chk ℓ p z lo a) := by
  induction b with
  | zero => show chk ℓ p z lo a = (true && chk ℓ p z lo a); rw [Bool.true_and]
  | succ b ih =>
    rw [← Nat.add_assoc, chk_succ, chk_succ, ih, Nat.add_assoc lo a b, Bool.and_assoc]

theorem chk_join {ℓ p z lo a b : ℕ} (h1 : chk ℓ p z lo a = true)
    (h2 : chk ℓ p z (lo + a) b = true) : chk ℓ p z lo (a + b) = true := by
  simp only [chk_add, h1, h2, Bool.and_self]

/-! ## 건전성 -/

/-- 증명서 한 개 `(ℓ, z, j, r)`: `tst` 가 참이고 `m ≡ r (mod ℓ)` 이면 `m − 4λ` 는 제곱이 아니다. -/
theorem not_sqModCyclo_of_tst {p ℓ z r j : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ)
    (hz : z ^ p % ℓ = 1) (hz1 : z % ℓ ≠ 1) (hj1 : 1 ≤ j) (hjp : j < p)
    (ht : tst ℓ p z r j = true) {m : ℤ} (hm : (m : ZMod ℓ) = r) : ¬ SqModCyclo p m := by
  intro hS
  have := Fact.mk hℓ
  have := Fact.mk hp
  have : Fact (2 < ℓ) := ⟨hℓ2⟩
  have hwp : (z : ZMod ℓ) ^ p = 1 := by
    have h1 : ((z ^ p % ℓ : ℕ) : ZMod ℓ) = 1 := by rw [hz, Nat.cast_one]
    rwa [ZMod.natCast_mod, Nat.cast_pow] at h1
  have hw1 : (z : ZMod ℓ) ≠ 1 := by
    intro h
    apply hz1
    rw [← ZMod.val_natCast, h, ZMod.val_one]
  have hprim : IsPrimitiveRoot (z : ZMod ℓ) p := by
    have h := orderOf_eq_prime hwp hw1
    rw [← h]; exact IsPrimitiveRoot.orderOf _
  have hprimj : IsPrimitiveRoot ((z : ZMod ℓ) ^ j) p :=
    hprim.pow_of_coprime j (Nat.coprime_of_lt_prime (by omega) hjp hp).symm
  have hsq := isSquare_of_sqModCyclo hp.pos hS hprimj
  have hinv : ((z : ZMod ℓ) ^ j) ^ (p - 1) = (z : ZMod ℓ) ^ (p - j) := by
    have hw0 : (z : ZMod ℓ) ^ j ≠ 0 := by
      apply pow_ne_zero
      intro h0
      rw [h0, zero_pow hp.ne_zero] at hwp
      exact zero_ne_one hwp
    apply mul_right_cancel₀ hw0
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le, ← pow_mul, show j * p = p * j from mul_comm _ _,
      pow_mul, hwp, one_pow, ← pow_add, Nat.sub_add_cancel hjp.le, hwp]
  have hvle : z ^ j % ℓ + z ^ (p - j) % ℓ ≤ 2 * ℓ := by
    have := Nat.mod_lt (z ^ j) hℓ.pos
    have := Nat.mod_lt (z ^ (p - j)) hℓ.pos
    omega
  have hacast : (((r + 4 * (2 * ℓ - (z ^ j % ℓ + z ^ (p - j) % ℓ))) % ℓ : ℕ) : ZMod ℓ) =
      (m : ZMod ℓ) - 4 * ((z : ZMod ℓ) ^ j + ((z : ZMod ℓ) ^ j) ^ (p - 1)) := by
    rw [hinv, hm, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hvle, Nat.cast_mul,
      ZMod.natCast_self, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow,
      Nat.cast_pow]
    push_cast
    ring
  rw [← hacast] at hsq
  have heuler := tst_spec ht
  set a := (r + 4 * (2 * ℓ - (z ^ j % ℓ + z ^ (p - j) % ℓ))) % ℓ with ha
  have hneg : (a : ZMod ℓ) ^ (ℓ / 2) = -1 := by
    have h1 : ((a ^ (ℓ / 2) % ℓ : ℕ) : ZMod ℓ) = ((ℓ - 1 : ℕ) : ZMod ℓ) := by rw [heuler]
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub hℓ.one_le, ZMod.natCast_self, Nat.cast_one,
      zero_sub] at h1
    exact h1
  have hodd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two (by omega))
  have hl2 : ℓ / 2 ≠ 0 := by omega
  obtain ⟨x, hx⟩ := hsq
  by_cases hx0 : x = 0
  · rw [hx, hx0, mul_zero, zero_pow hl2] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  · rw [hx, ← sq, ← pow_mul, show 2 * (ℓ / 2) = ℓ - 1 by omega,
      ZMod.pow_card_sub_one_eq_one hx0] at hneg
    exact ZMod.neg_one_ne_one hneg.symm

/-- `anyJ` 판정 (j ∈ [1, J], J < p) 이 참이고 `m ≡ r (mod ℓ)` 이면 `m` 은 죽는다. -/
theorem not_sqModCyclo_of_anyJ {p ℓ z r J : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ)
    (hz : z ^ p % ℓ = 1) (hz1 : z % ℓ ≠ 1) (hJ : J < p) (h : anyJ ℓ p z r J = true)
    {m : ℤ} (hm : (m : ZMod ℓ) = r) : ¬ SqModCyclo p m := by
  obtain ⟨j, hj1, hj2, hj3⟩ := anyJ_spec h
  exact not_sqModCyclo_of_tst hp hℓ hℓ2 hz hz1 hj1 (by omega) hj3 hm

/-- 법 ℓ 의 모든 잉여에서 판정이 참이면 모든 `m` 이 죽는다. -/
theorem not_sqModCyclo_of_chk {p ℓ z : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : 2 < ℓ)
    (hz : z ^ p % ℓ = 1) (hz1 : z % ℓ ≠ 1) (hc : chk ℓ p z 0 ℓ = true) (m : ℤ) :
    ¬ SqModCyclo p m := by
  have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hr0 : 0 ≤ m % (ℓ : ℤ) := Int.emod_nonneg _ hℓ0.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = m % (ℓ : ℤ) := ⟨_, Int.toNat_of_nonneg hr0⟩
  have hrl : r < ℓ := by
    have h1 : (r : ℤ) < ℓ := by rw [hr]; exact Int.emod_lt_of_pos m hℓ0
    exact_mod_cast h1
  have hm : (m : ZMod ℓ) = r := by
    rw [← ZMod.intCast_mod m ℓ, ← hr, Int.cast_natCast]
  have h := chk_spec hc r hrl
  rw [Nat.zero_add] at h
  have hp2 := hp.two_le
  exact not_sqModCyclo_of_anyJ hp hℓ hℓ2 hz hz1 (by omega) h hm

end EvenExcess2
