import Mathlib

/-!
# 공용 정의 (인터페이스) — 에이전트들은 이 파일을 고치지 않는다.

정의를 바꿔야 하면 조율자에게 보고한다.
-/

namespace EvenExcess2

open Polynomial Finset

/-- `m − 4λ_p` 이 `ℤ[ζ_p]` 에서 제곱수 (λ_p = ζ + ζ⁻¹) 라는 조건을 다항식 나눗셈으로 쓴 것.
`ℤ[ζ_p] ≅ ℤ[X]/(Φ_p)` 이고 `ζ⁻¹ = ζ^{p−1}` 이므로 `s = P(ζ)` 와 `s² = m − 4ζ − 4ζ^{p−1}` 에 해당. -/
def SqModCyclo (p : ℕ) (m : ℤ) : Prop :=
  ∃ P : ℤ[X], cyclotomic p ℤ ∣ P ^ 2 - C m + 4 * X + 4 * X ^ (p - 1)

/-- 복소 원시 p 제곱근 `exp(2πi/p)`. -/
noncomputable def zeta (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)

/-- `θ_p(a) = 2 cos(2π a / p)` (a 는 `ZMod p` 의 대표 `a.val`). -/
noncomputable def theta (p : ℕ) (a : ZMod p) : ℝ := 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / p)

/-- ZMod p 위 실함수의 푸리에 변환 `Ĥ(a) = Σ_x H(x) ζ^{a x}`. -/
noncomputable def fhat {p : ℕ} [NeZero p] (H : ZMod p → ℝ) (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, (H x : ℂ) * zeta p ^ (a.val * x.val)

end EvenExcess2
