import EvenExcess2.Main

/-!
Final check, run by `.github/workflows/lean.yml` after `lake build`:
`lake env lean CheckStatement.lean` succeeds only if both checks below pass.
-/

/-- The main theorem, restated using Mathlib definitions only. -/
example : ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ), 6 ≤ k → Even k → G.IsRegularOfDegree k →
    Fintype.card V = k ^ 2 + 3 → 5 ≤ G.egirth → False :=
  EvenExcess2.no_excess_two_girth_five_even

/-- info: 'EvenExcess2.no_excess_two_girth_five_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms EvenExcess2.no_excess_two_girth_five_even
