import EvenExcess2.ThmCKernel

/-! 정리 C 증명서 자료 (scripts/gen_thmc.py 가 생성, 손으로 고치지 말 것).
각 `chk_p_k` 는 커널 계산 (`decide +kernel`) 으로만 확인한다. -/

set_option maxHeartbeats 0

namespace EvenExcess2.ThmCData

theorem chk_349_0 : chk 3491 349 1024 0 3491 = true := by decide +kernel

theorem kill_349 (m : ℤ) : ¬ SqModCyclo 349 m :=
  not_sqModCyclo_of_chk (ℓ := 3491) (z := 1024) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_349_0 m

theorem chk_353_0 : chk 4943 353 4107 0 4943 = true := by decide +kernel

theorem kill_353 (m : ℤ) : ¬ SqModCyclo 353 m :=
  not_sqModCyclo_of_chk (ℓ := 4943) (z := 4107) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_353_0 m

theorem chk_359_0 : chk 719 359 121 0 719 = true := by decide +kernel

theorem kill_359 (m : ℤ) : ¬ SqModCyclo 359 m :=
  not_sqModCyclo_of_chk (ℓ := 719) (z := 121) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_359_0 m

theorem chk_367_0 : chk 2203 367 204 0 2203 = true := by decide +kernel

theorem kill_367 (m : ℤ) : ¬ SqModCyclo 367 m :=
  not_sqModCyclo_of_chk (ℓ := 2203) (z := 204) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_367_0 m

theorem chk_373_0 : chk 2239 373 729 0 2239 = true := by decide +kernel

theorem kill_373 (m : ℤ) : ¬ SqModCyclo 373 m :=
  not_sqModCyclo_of_chk (ℓ := 2239) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_373_0 m

theorem chk_379_0 : chk 6823 379 3726 0 6823 = true := by decide +kernel

theorem kill_379 (m : ℤ) : ¬ SqModCyclo 379 m :=
  not_sqModCyclo_of_chk (ℓ := 6823) (z := 3726) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_379_0 m

theorem chk_383_0 : chk 11491 383 9197 0 11491 = true := by decide +kernel

theorem kill_383 (m : ℤ) : ¬ SqModCyclo 383 m :=
  not_sqModCyclo_of_chk (ℓ := 11491) (z := 9197) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_383_0 m

theorem chk_389_0 : chk 14783 389 14235 0 14783 = true := by decide +kernel

theorem kill_389 (m : ℤ) : ¬ SqModCyclo 389 m :=
  not_sqModCyclo_of_chk (ℓ := 14783) (z := 14235) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_389_0 m

theorem chk_397_0 : chk 2383 397 1327 0 2383 = true := by decide +kernel

theorem kill_397 (m : ℤ) : ¬ SqModCyclo 397 m :=
  not_sqModCyclo_of_chk (ℓ := 2383) (z := 1327) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_397_0 m

theorem chk_401_0 : chk 7219 401 2260 0 7219 = true := by decide +kernel

theorem kill_401 (m : ℤ) : ¬ SqModCyclo 401 m :=
  not_sqModCyclo_of_chk (ℓ := 7219) (z := 2260) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_401_0 m

theorem chk_409_0 : chk 4091 409 1024 0 4091 = true := by decide +kernel

theorem kill_409 (m : ℤ) : ¬ SqModCyclo 409 m :=
  not_sqModCyclo_of_chk (ℓ := 4091) (z := 1024) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_409_0 m

theorem chk_419_0 : chk 839 419 121 0 839 = true := by decide +kernel

theorem kill_419 (m : ℤ) : ¬ SqModCyclo 419 m :=
  not_sqModCyclo_of_chk (ℓ := 839) (z := 121) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_419_0 m

theorem chk_421_0 : chk 4211 421 427 0 4211 = true := by decide +kernel

theorem kill_421 (m : ℤ) : ¬ SqModCyclo 421 m :=
  not_sqModCyclo_of_chk (ℓ := 4211) (z := 427) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_421_0 m

theorem chk_431_0 : chk 863 431 25 0 863 = true := by decide +kernel

theorem kill_431 (m : ℤ) : ¬ SqModCyclo 431 m :=
  not_sqModCyclo_of_chk (ℓ := 863) (z := 25) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_431_0 m

theorem chk_433_0 : chk 14723 433 12728 0 14723 = true := by decide +kernel

theorem kill_433 (m : ℤ) : ¬ SqModCyclo 433 m :=
  not_sqModCyclo_of_chk (ℓ := 14723) (z := 12728) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_433_0 m

theorem chk_439_0 : chk 4391 439 2109 0 4391 = true := by decide +kernel

theorem kill_439 (m : ℤ) : ¬ SqModCyclo 439 m :=
  not_sqModCyclo_of_chk (ℓ := 4391) (z := 2109) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_439_0 m

theorem chk_443_0 : chk 887 443 25 0 887 = true := by decide +kernel

theorem kill_443 (m : ℤ) : ¬ SqModCyclo 443 m :=
  not_sqModCyclo_of_chk (ℓ := 887) (z := 25) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_443_0 m

theorem chk_449_0 : chk 6287 449 2916 0 6287 = true := by decide +kernel

theorem kill_449 (m : ℤ) : ¬ SqModCyclo 449 m :=
  not_sqModCyclo_of_chk (ℓ := 6287) (z := 2916) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_449_0 m

theorem chk_457_0 : chk 13711 457 4801 0 13711 = true := by decide +kernel

theorem kill_457 (m : ℤ) : ¬ SqModCyclo 457 m :=
  not_sqModCyclo_of_chk (ℓ := 13711) (z := 4801) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_457_0 m


end EvenExcess2.ThmCData
