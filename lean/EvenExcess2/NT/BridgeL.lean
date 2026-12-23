import EvenExcess2.NT.TwoAdic

/-!
# 일반 `L` 의 다리: 그래프 자료 ⇒ `SqModCyclo L m`

`D · s = 2c + 4 Σ_j ρ(j) ζ_L^j` (`D ≠ 0` 정수) 이고 `s² = m − 4(ζ_L + ζ_L⁻¹)` 이면
`s` 는 대수적 정수, 따라서 (`𝓞(ℚ(ζ_L)) = ℤ[ζ_L]`, Mathlib 의 일반 `n` 정리) `s = R(ζ_L)` 이고
`Φ_L ∣ R² − m + 4X + 4X^{L−1}`.
-/

namespace EvenExcess2

namespace BridgeL

open Polynomial Finset

theorem sqModCyclo_of_graph_L {L : ℕ} [NeZero L] (m D cc : ℤ) (hD : D ≠ 0)
    (ρ : ZMod L → ℕ) (s : ℂ)
    (hs : (D : ℂ) * s = 2 * cc + 4 * ∑ j : ZMod L, (ρ j : ℂ) * zeta L ^ j.val)
    (hs2 : s ^ 2 = m - 4 * (zeta L + (zeta L)⁻¹)) : SqModCyclo L m := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  set ζ := zeta L with hζdef
  have hprim : IsPrimitiveRoot ζ L := zeta_isPrimitiveRoot
  have hzL : ζ ^ L = 1 := hprim.pow_eq_one
  have hinv : ζ ^ (L - 1) = ζ⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hL, hzL]
  have hζi : IsIntegral ℤ ζ := hprim.isIntegral hL
  set β : ℤ[X] := C (2 * cc) + 4 * ∑ j : ZMod L, C (ρ j : ℤ) * X ^ j.val with hβ
  have hβζ : aeval ζ β = 2 * cc + 4 * ∑ j : ZMod L, (ρ j : ℂ) * ζ ^ j.val := by
    simp only [hβ, map_add, map_mul, map_sum, map_pow, aeval_X, map_ofNat,
      eq_intCast, map_intCast]
    push_cast; ring
  have hint : IsIntegral ℤ s := by
    refine IsIntegral.of_pow two_pos ?_
    rw [hs2, ← hinv]
    have hm' : IsIntegral ℤ (m : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := m))
    have h4 : IsIntegral ℤ (4 : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 4))
    exact hm'.sub (h4.mul (hζi.add (hζi.pow _)))
  obtain ⟨R, hR⟩ := TwoAdic.exists_poly_of_isIntegral (L := L) β D hD s
    (by rw [hs, hβζ]) hint
  refine ⟨R, ?_⟩
  rw [cyclotomic_eq_minpoly hprim hL]
  refine minpoly.isIntegrallyClosed_dvd hζi ?_
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat,
    eq_intCast, map_intCast]
  rw [← hR, hs2, hinv]
  ring

end BridgeL

end EvenExcess2
