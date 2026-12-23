import EvenExcess2.ThmCKernel

/-! 정리 C 증명서 자료 (scripts/gen_thmc.py 가 생성, 손으로 고치지 말 것).
각 `chk_p_k` 는 커널 계산 (`decide +kernel`) 으로만 확인한다. -/

set_option maxHeartbeats 0

namespace EvenExcess2.ThmCData

theorem chk_11_0 : chk 23 11 2 0 23 = true := by decide +kernel

theorem kill_11 (m : ℤ) : ¬ SqModCyclo 11 m :=
  not_sqModCyclo_of_chk (ℓ := 23) (z := 2) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_11_0 m

theorem chk_17_0 : chk 103 17 72 0 103 = true := by decide +kernel

theorem kill_17 (m : ℤ) : ¬ SqModCyclo 17 m :=
  not_sqModCyclo_of_chk (ℓ := 103) (z := 72) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_17_0 m

theorem chk_19_0 : chk 191 19 52 0 191 = true := by decide +kernel

theorem kill_19 (m : ℤ) : ¬ SqModCyclo 19 m :=
  not_sqModCyclo_of_chk (ℓ := 191) (z := 52) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_19_0 m

theorem chk_23_0 : chk 47 23 25 0 47 = true := by decide +kernel

theorem kill_23 (m : ℤ) : ¬ SqModCyclo 23 m :=
  not_sqModCyclo_of_chk (ℓ := 47) (z := 25) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_23_0 m

theorem chk_29_0 : chk 59 29 4 0 59 = true := by decide +kernel

theorem kill_29 (m : ℤ) : ¬ SqModCyclo 29 m :=
  not_sqModCyclo_of_chk (ℓ := 59) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_29_0 m

theorem chk_31_0 : chk 311 31 260 0 311 = true := by decide +kernel

theorem kill_31 (m : ℤ) : ¬ SqModCyclo 31 m :=
  not_sqModCyclo_of_chk (ℓ := 311) (z := 260) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_31_0 m

theorem chk_37_0 : chk 223 37 60 0 223 = true := by decide +kernel

theorem kill_37 (m : ℤ) : ¬ SqModCyclo 37 m :=
  not_sqModCyclo_of_chk (ℓ := 223) (z := 60) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_37_0 m

theorem chk_41_0 : chk 83 41 4 0 83 = true := by decide +kernel

theorem kill_41 (m : ℤ) : ¬ SqModCyclo 41 m :=
  not_sqModCyclo_of_chk (ℓ := 83) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_41_0 m

theorem chk_43_0 : chk 431 43 4 0 431 = true := by decide +kernel

theorem kill_43 (m : ℤ) : ¬ SqModCyclo 43 m :=
  not_sqModCyclo_of_chk (ℓ := 431) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_43_0 m

theorem chk_47_0 : chk 283 47 163 0 283 = true := by decide +kernel

theorem kill_47 (m : ℤ) : ¬ SqModCyclo 47 m :=
  not_sqModCyclo_of_chk (ℓ := 283) (z := 163) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_47_0 m

theorem chk_53_0 : chk 107 53 4 0 107 = true := by decide +kernel

theorem kill_53 (m : ℤ) : ¬ SqModCyclo 53 m :=
  not_sqModCyclo_of_chk (ℓ := 107) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_53_0 m

theorem chk_59_0 : chk 827 59 671 0 827 = true := by decide +kernel

theorem kill_59 (m : ℤ) : ¬ SqModCyclo 59 m :=
  not_sqModCyclo_of_chk (ℓ := 827) (z := 671) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_59_0 m

theorem chk_61_0 : chk 367 61 47 0 367 = true := by decide +kernel

theorem kill_61 (m : ℤ) : ¬ SqModCyclo 61 m :=
  not_sqModCyclo_of_chk (ℓ := 367) (z := 47) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_61_0 m

theorem chk_67_0 : chk 2011 67 1116 0 2011 = true := by decide +kernel

theorem kill_67 (m : ℤ) : ¬ SqModCyclo 67 m :=
  not_sqModCyclo_of_chk (ℓ := 2011) (z := 1116) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_67_0 m

theorem chk_71_0 : chk 1279 71 1157 0 1279 = true := by decide +kernel

theorem kill_71 (m : ℤ) : ¬ SqModCyclo 71 m :=
  not_sqModCyclo_of_chk (ℓ := 1279) (z := 1157) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_71_0 m

theorem chk_73_0 : chk 439 73 331 0 439 = true := by decide +kernel

theorem kill_73 (m : ℤ) : ¬ SqModCyclo 73 m :=
  not_sqModCyclo_of_chk (ℓ := 439) (z := 331) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_73_0 m

theorem chk_79_0 : chk 1423 79 201 0 1423 = true := by decide +kernel

theorem kill_79 (m : ℤ) : ¬ SqModCyclo 79 m :=
  not_sqModCyclo_of_chk (ℓ := 1423) (z := 201) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_79_0 m

theorem chk_83_0 : chk 167 83 25 0 167 = true := by decide +kernel

theorem kill_83 (m : ℤ) : ¬ SqModCyclo 83 m :=
  not_sqModCyclo_of_chk (ℓ := 167) (z := 25) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_83_0 m

theorem chk_89_0 : chk 179 89 4 0 179 = true := by decide +kernel

theorem kill_89 (m : ℤ) : ¬ SqModCyclo 89 m :=
  not_sqModCyclo_of_chk (ℓ := 179) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_89_0 m

theorem chk_97_0 : chk 971 97 64 0 971 = true := by decide +kernel

theorem kill_97 (m : ℤ) : ¬ SqModCyclo 97 m :=
  not_sqModCyclo_of_chk (ℓ := 971) (z := 64) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_97_0 m

theorem chk_101_0 : chk 607 101 122 0 607 = true := by decide +kernel

theorem kill_101 (m : ℤ) : ¬ SqModCyclo 101 m :=
  not_sqModCyclo_of_chk (ℓ := 607) (z := 122) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_101_0 m

theorem chk_103_0 : chk 619 103 64 0 619 = true := by decide +kernel

theorem kill_103 (m : ℤ) : ¬ SqModCyclo 103 m :=
  not_sqModCyclo_of_chk (ℓ := 619) (z := 64) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_103_0 m

theorem chk_107_0 : chk 643 107 96 0 643 = true := by decide +kernel

theorem kill_107 (m : ℤ) : ¬ SqModCyclo 107 m :=
  not_sqModCyclo_of_chk (ℓ := 643) (z := 96) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_107_0 m

theorem chk_109_0 : chk 1091 109 1024 0 1091 = true := by decide +kernel

theorem kill_109 (m : ℤ) : ¬ SqModCyclo 109 m :=
  not_sqModCyclo_of_chk (ℓ := 1091) (z := 1024) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_109_0 m

theorem chk_113_0 : chk 227 113 4 0 227 = true := by decide +kernel

theorem kill_113 (m : ℤ) : ¬ SqModCyclo 113 m :=
  not_sqModCyclo_of_chk (ℓ := 227) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_113_0 m

theorem chk_127_0 : chk 2287 127 64 0 2287 = true := by decide +kernel

theorem kill_127 (m : ℤ) : ¬ SqModCyclo 127 m :=
  not_sqModCyclo_of_chk (ℓ := 2287) (z := 64) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_127_0 m

theorem chk_131_0 : chk 263 131 25 0 263 = true := by decide +kernel

theorem kill_131 (m : ℤ) : ¬ SqModCyclo 131 m :=
  not_sqModCyclo_of_chk (ℓ := 263) (z := 25) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_131_0 m

theorem chk_137_0 : chk 823 137 729 0 823 = true := by decide +kernel

theorem kill_137 (m : ℤ) : ¬ SqModCyclo 137 m :=
  not_sqModCyclo_of_chk (ℓ := 823) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_137_0 m

theorem chk_139_0 : chk 2503 139 1143 0 2503 = true := by decide +kernel

theorem kill_139 (m : ℤ) : ¬ SqModCyclo 139 m :=
  not_sqModCyclo_of_chk (ℓ := 2503) (z := 1143) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_139_0 m

theorem chk_149_0 : chk 2087 149 645 0 2087 = true := by decide +kernel

theorem kill_149 (m : ℤ) : ¬ SqModCyclo 149 m :=
  not_sqModCyclo_of_chk (ℓ := 2087) (z := 645) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_149_0 m

theorem chk_151_0 : chk 907 151 64 0 907 = true := by decide +kernel

theorem kill_151 (m : ℤ) : ¬ SqModCyclo 151 m :=
  not_sqModCyclo_of_chk (ℓ := 907) (z := 64) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_151_0 m

theorem chk_157_0 : chk 1571 157 1024 0 1571 = true := by decide +kernel

theorem kill_157 (m : ℤ) : ¬ SqModCyclo 157 m :=
  not_sqModCyclo_of_chk (ℓ := 1571) (z := 1024) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_157_0 m

theorem chk_163_0 : chk 7499 163 3054 0 7499 = true := by decide +kernel

theorem kill_163 (m : ℤ) : ¬ SqModCyclo 163 m :=
  not_sqModCyclo_of_chk (ℓ := 7499) (z := 3054) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_163_0 m

theorem chk_167_0 : chk 2339 167 11 0 2339 = true := by decide +kernel

theorem kill_167 (m : ℤ) : ¬ SqModCyclo 167 m :=
  not_sqModCyclo_of_chk (ℓ := 2339) (z := 11) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_167_0 m

theorem chk_173_0 : chk 347 173 4 0 347 = true := by decide +kernel

theorem kill_173 (m : ℤ) : ¬ SqModCyclo 173 m :=
  not_sqModCyclo_of_chk (ℓ := 347) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_173_0 m

theorem chk_179_0 : chk 359 179 49 0 359 = true := by decide +kernel

theorem kill_179 (m : ℤ) : ¬ SqModCyclo 179 m :=
  not_sqModCyclo_of_chk (ℓ := 359) (z := 49) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_179_0 m

theorem chk_181_0 : chk 1087 181 729 0 1087 = true := by decide +kernel

theorem kill_181 (m : ℤ) : ¬ SqModCyclo 181 m :=
  not_sqModCyclo_of_chk (ℓ := 1087) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_181_0 m

theorem chk_191_0 : chk 383 191 25 0 383 = true := by decide +kernel

theorem kill_191 (m : ℤ) : ¬ SqModCyclo 191 m :=
  not_sqModCyclo_of_chk (ℓ := 383) (z := 25) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_191_0 m

theorem chk_193_0 : chk 1931 193 1024 0 1931 = true := by decide +kernel

theorem kill_193 (m : ℤ) : ¬ SqModCyclo 193 m :=
  not_sqModCyclo_of_chk (ℓ := 1931) (z := 1024) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_193_0 m

theorem chk_197_0 : chk 3547 197 3213 0 3547 = true := by decide +kernel

theorem kill_197 (m : ℤ) : ¬ SqModCyclo 197 m :=
  not_sqModCyclo_of_chk (ℓ := 3547) (z := 3213) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_197_0 m

theorem chk_199_0 : chk 3583 199 1448 0 3583 = true := by decide +kernel

theorem kill_199 (m : ℤ) : ¬ SqModCyclo 199 m :=
  not_sqModCyclo_of_chk (ℓ := 3583) (z := 1448) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_199_0 m

theorem chk_211_0 : chk 2111 211 228 0 2111 = true := by decide +kernel

theorem kill_211 (m : ℤ) : ¬ SqModCyclo 211 m :=
  not_sqModCyclo_of_chk (ℓ := 2111) (z := 228) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_211_0 m

theorem chk_223_0 : chk 6691 223 3599 0 6691 = true := by decide +kernel

theorem kill_223 (m : ℤ) : ¬ SqModCyclo 223 m :=
  not_sqModCyclo_of_chk (ℓ := 6691) (z := 3599) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_223_0 m

theorem chk_227_0 : chk 5903 227 1097 0 5903 = true := by decide +kernel

theorem kill_227 (m : ℤ) : ¬ SqModCyclo 227 m :=
  not_sqModCyclo_of_chk (ℓ := 5903) (z := 1097) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_227_0 m

theorem chk_229_0 : chk 5039 229 4573 0 5039 = true := by decide +kernel

theorem kill_229 (m : ℤ) : ¬ SqModCyclo 229 m :=
  not_sqModCyclo_of_chk (ℓ := 5039) (z := 4573) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_229_0 m

theorem chk_233_0 : chk 467 233 4 0 467 = true := by decide +kernel

theorem kill_233 (m : ℤ) : ¬ SqModCyclo 233 m :=
  not_sqModCyclo_of_chk (ℓ := 467) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_233_0 m

theorem chk_239_0 : chk 479 239 169 0 479 = true := by decide +kernel

theorem kill_239 (m : ℤ) : ¬ SqModCyclo 239 m :=
  not_sqModCyclo_of_chk (ℓ := 479) (z := 169) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_239_0 m

theorem chk_241_0 : chk 1447 241 729 0 1447 = true := by decide +kernel

theorem kill_241 (m : ℤ) : ¬ SqModCyclo 241 m :=
  not_sqModCyclo_of_chk (ℓ := 1447) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_241_0 m

theorem chk_251_0 : chk 503 251 25 0 503 = true := by decide +kernel

theorem kill_251 (m : ℤ) : ¬ SqModCyclo 251 m :=
  not_sqModCyclo_of_chk (ℓ := 503) (z := 25) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_251_0 m

theorem chk_257_0 : chk 1543 257 195 0 1543 = true := by decide +kernel

theorem kill_257 (m : ℤ) : ¬ SqModCyclo 257 m :=
  not_sqModCyclo_of_chk (ℓ := 1543) (z := 195) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_257_0 m

theorem chk_263_0 : chk 1579 263 729 0 1579 = true := by decide +kernel

theorem kill_263 (m : ℤ) : ¬ SqModCyclo 263 m :=
  not_sqModCyclo_of_chk (ℓ := 1579) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_263_0 m

theorem chk_269_0 : chk 3767 269 3739 0 3767 = true := by decide +kernel

theorem kill_269 (m : ℤ) : ¬ SqModCyclo 269 m :=
  not_sqModCyclo_of_chk (ℓ := 3767) (z := 3739) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_269_0 m

theorem chk_271_0 : chk 1627 271 729 0 1627 = true := by decide +kernel

theorem kill_271 (m : ℤ) : ¬ SqModCyclo 271 m :=
  not_sqModCyclo_of_chk (ℓ := 1627) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_271_0 m

theorem chk_277_0 : chk 1663 277 729 0 1663 = true := by decide +kernel

theorem kill_277 (m : ℤ) : ¬ SqModCyclo 277 m :=
  not_sqModCyclo_of_chk (ℓ := 1663) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_277_0 m

theorem chk_281_0 : chk 563 281 4 0 563 = true := by decide +kernel

theorem kill_281 (m : ℤ) : ¬ SqModCyclo 281 m :=
  not_sqModCyclo_of_chk (ℓ := 563) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_281_0 m

theorem chk_283_0 : chk 1699 283 729 0 1699 = true := by decide +kernel

theorem kill_283 (m : ℤ) : ¬ SqModCyclo 283 m :=
  not_sqModCyclo_of_chk (ℓ := 1699) (z := 729) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_283_0 m

theorem chk_293_0 : chk 587 293 4 0 587 = true := by decide +kernel

theorem kill_293 (m : ℤ) : ¬ SqModCyclo 293 m :=
  not_sqModCyclo_of_chk (ℓ := 587) (z := 4) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_293_0 m

theorem chk_307_0 : chk 5527 307 1925 0 5527 = true := by decide +kernel

theorem kill_307 (m : ℤ) : ¬ SqModCyclo 307 m :=
  not_sqModCyclo_of_chk (ℓ := 5527) (z := 1925) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_307_0 m

theorem chk_311_0 : chk 1867 311 64 0 1867 = true := by decide +kernel

theorem kill_311 (m : ℤ) : ¬ SqModCyclo 311 m :=
  not_sqModCyclo_of_chk (ℓ := 1867) (z := 64) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_311_0 m

theorem chk_313_0 : chk 1879 313 1560 0 1879 = true := by decide +kernel

theorem kill_313 (m : ℤ) : ¬ SqModCyclo 313 m :=
  not_sqModCyclo_of_chk (ℓ := 1879) (z := 1560) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_313_0 m

theorem chk_317_0 : chk 8243 317 2601 0 8243 = true := by decide +kernel

theorem kill_317 (m : ℤ) : ¬ SqModCyclo 317 m :=
  not_sqModCyclo_of_chk (ℓ := 8243) (z := 2601) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_317_0 m

theorem chk_331_0 : chk 1987 331 64 0 1987 = true := by decide +kernel

theorem kill_331 (m : ℤ) : ¬ SqModCyclo 331 m :=
  not_sqModCyclo_of_chk (ℓ := 1987) (z := 64) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_331_0 m

theorem chk_337_0 : chk 3371 337 1024 0 3371 = true := by decide +kernel

theorem kill_337 (m : ℤ) : ¬ SqModCyclo 337 m :=
  not_sqModCyclo_of_chk (ℓ := 3371) (z := 1024) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_337_0 m

theorem chk_347_0 : chk 2083 347 64 0 2083 = true := by decide +kernel

theorem kill_347 (m : ℤ) : ¬ SqModCyclo 347 m :=
  not_sqModCyclo_of_chk (ℓ := 2083) (z := 64) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num)
    chk_347_0 m


end EvenExcess2.ThmCData
