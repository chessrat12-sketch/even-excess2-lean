import EvenExcess2.NT.Bridge
import EvenExcess2.NT.TwentyFive
import EvenExcess2.NT.BridgeL
import EvenExcess2.ThmD

/-! 조립 검사: `Bridge.hN_bound` 가 `thmD_core` 의 `hN` 을 그대로 채운다. -/

namespace EvenExcess2

open Finset

example (p : ℕ) [Fact p.Prime] (hp461 : 461 ≤ p) (m : ℤ) (hmo : Odd m) (hm : (29 : ℝ) ≤ m)
    (H : ZMod p → ℝ) (hH : ∀ x, 0 ≤ H x) (hmass : ∑ x ∈ univ.erase 0, H x ≤ 4 * H 0)
    (S : ZMod p → ℝ) (hS : ∀ a ≠ 0, fhat H a = (S a : ℂ))
    (hS2 : ∀ a ≠ 0, S a ^ 2 = m - 4 * theta p a)
    (D cc : ℤ) (hD : D ≠ 0) (ρ : ZMod p → ℕ)
    (hDS : ∀ a ≠ 0, (D : ℂ) * S a = 2 * cc + 4 * ∑ j, (ρ j : ℂ) * zeta p ^ (a.val * j.val))
    (c : ZMod p) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hc2 : c ≠ -1) : False :=
  thmD_core p hp461 (m : ℝ) hm H hH hmass S hS hS2 c hc0 hc1 hc2
    (Bridge.hN_bound m hmo D cc hD ρ S hDS hS2 c hc0 hc1 hc2)

end EvenExcess2

#print axioms EvenExcess2.Bridge.hN_bound
#print axioms EvenExcess2.Bridge.hN_bound_both
#print axioms EvenExcess2.Bridge.hN_lower
#print axioms EvenExcess2.Bridge.two_adic_form
#print axioms EvenExcess2.Bridge.sqModCyclo_of_graph
#print axioms EvenExcess2.TwoAdic.not_split_two_pow_mul_five
#print axioms EvenExcess2.TwoAdic.not_split_two_pow_mul_fifteen
#print axioms EvenExcess2.TwentyFive.not_split_25
#print axioms EvenExcess2.BridgeL.sqModCyclo_of_graph_L
