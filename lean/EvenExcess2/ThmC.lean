import EvenExcess2.ThmCData.D01
import EvenExcess2.ThmCData.D02

/-!
# 정리 C (유한 판정)

* `thmC` : 11 ≤ p ≤ 457, p ≠ 13 인 소수 p 와 모든 정수 m 에 대해 `m − 4λ_p` 는 `ℤ[ζ_p]` 에서
  제곱이 아니다. 각 p 마다 소수 ℓ ≡ 1 (mod p) 와 원시 p 제곱근 z (mod ℓ) 로 법 ℓ 의 모든
  잉여를 Euler 판정으로 죽인다 (ThmCData, 커널 계산).
* `p7_small` : p = 7, 29 ≤ m < 290, m ≡ 5 (mod 8) 이면 죽는다 (ℓ = 29, 43).
-/

namespace EvenExcess2

theorem p7_chk : ∀ n < 290, n % 8 = 5 → 29 ≤ n →
    (anyJ 29 7 16 n 3 || anyJ 43 7 41 n 3) = true := by
  decide +kernel

theorem p7_small (m : ℤ) (hm : 29 ≤ m) (hm' : m < 290) (h8 : m % 8 = 5) :
    ¬ SqModCyclo 7 m := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg (by omega)⟩
  have h := p7_chk n (by omega) (by omega) (by omega)
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h1
  · exact not_sqModCyclo_of_anyJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 (Int.cast_natCast n)
  · exact not_sqModCyclo_of_anyJ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h1 (Int.cast_natCast n)

set_option linter.unusedTactic false in
theorem thmC (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) (h457 : p ≤ 457) (h13 : p ≠ 13) (m : ℤ) :
    ¬ SqModCyclo p m := by
  interval_cases p
  all_goals first
    | (norm_num at hp; done)
    | exact absurd rfl h13
    | skip
  exacts [ThmCData.kill_11 m, ThmCData.kill_17 m, ThmCData.kill_19 m, ThmCData.kill_23 m, ThmCData.kill_29 m, ThmCData.kill_31 m,
    ThmCData.kill_37 m, ThmCData.kill_41 m, ThmCData.kill_43 m, ThmCData.kill_47 m, ThmCData.kill_53 m, ThmCData.kill_59 m,
    ThmCData.kill_61 m, ThmCData.kill_67 m, ThmCData.kill_71 m, ThmCData.kill_73 m, ThmCData.kill_79 m, ThmCData.kill_83 m,
    ThmCData.kill_89 m, ThmCData.kill_97 m, ThmCData.kill_101 m, ThmCData.kill_103 m, ThmCData.kill_107 m, ThmCData.kill_109 m,
    ThmCData.kill_113 m, ThmCData.kill_127 m, ThmCData.kill_131 m, ThmCData.kill_137 m, ThmCData.kill_139 m, ThmCData.kill_149 m,
    ThmCData.kill_151 m, ThmCData.kill_157 m, ThmCData.kill_163 m, ThmCData.kill_167 m, ThmCData.kill_173 m, ThmCData.kill_179 m,
    ThmCData.kill_181 m, ThmCData.kill_191 m, ThmCData.kill_193 m, ThmCData.kill_197 m, ThmCData.kill_199 m, ThmCData.kill_211 m,
    ThmCData.kill_223 m, ThmCData.kill_227 m, ThmCData.kill_229 m, ThmCData.kill_233 m, ThmCData.kill_239 m, ThmCData.kill_241 m,
    ThmCData.kill_251 m, ThmCData.kill_257 m, ThmCData.kill_263 m, ThmCData.kill_269 m, ThmCData.kill_271 m, ThmCData.kill_277 m,
    ThmCData.kill_281 m, ThmCData.kill_283 m, ThmCData.kill_293 m, ThmCData.kill_307 m, ThmCData.kill_311 m, ThmCData.kill_313 m,
    ThmCData.kill_317 m, ThmCData.kill_331 m, ThmCData.kill_337 m, ThmCData.kill_347 m, ThmCData.kill_349 m, ThmCData.kill_353 m,
    ThmCData.kill_359 m, ThmCData.kill_367 m, ThmCData.kill_373 m, ThmCData.kill_379 m, ThmCData.kill_383 m, ThmCData.kill_389 m,
    ThmCData.kill_397 m, ThmCData.kill_401 m, ThmCData.kill_409 m, ThmCData.kill_419 m, ThmCData.kill_421 m, ThmCData.kill_431 m,
    ThmCData.kill_433 m, ThmCData.kill_439 m, ThmCData.kill_443 m, ThmCData.kill_449 m, ThmCData.kill_457 m]

end EvenExcess2
