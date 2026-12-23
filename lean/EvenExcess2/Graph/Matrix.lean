import EvenExcess2.Graph.Basic

/-!
# G2: matrix identities for the excess graph

For a `k`-regular graph `G` of girth five, with `A = G.adjMatrix α`, `X = (exGraph G).adjMatrix α`
and `J` the all-ones matrix (over any commutative ring `α`):

* `adjMatrix_sq_add_adjMatrix` : `A * A + A - (k - 1) • 1 = J - X`,
* `adjMatrix_mul_exGraph_comm` : `A * X = X * A`.

(No hypothesis on `Fintype.card V` is needed here.)
-/

namespace EvenExcess2

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {α : Type*} [CommRing α]

/-- Off the diagonal, `(A²)_{uv}` is the indicator of having a common neighbour. -/
lemma adjMatrix_mul_self_apply_of_ne (hG : GirthFive G) {u v : V} (huv : u ≠ v) :
    (G.adjMatrix α * G.adjMatrix α) u v = if ∃ w, G.Adj u w ∧ G.Adj w v then 1 else 0 := by
  rw [adjMatrix_mul_apply]
  split_ifs with h
  · obtain ⟨w, huw, hwv⟩ := h
    rw [Finset.sum_eq_single w]
    · rw [adjMatrix_apply, if_pos hwv]
    · intro x hx hxw
      rw [adjMatrix_apply, if_neg]
      intro hxv
      exact hxw (hG.2 u v x w huv ((G.mem_neighborFinset u x).mp hx) hxv huw hwv)
    · intro hw
      exact absurd ((G.mem_neighborFinset u w).mpr huw) hw
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [adjMatrix_apply, if_neg]
    intro hxv
    exact h ⟨x, (G.mem_neighborFinset u x).mp hx, hxv⟩

/-- **G2 matrix identity.** `A² + A − (k − 1)I = J − X`. -/
theorem adjMatrix_sq_add_adjMatrix (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix α * G.adjMatrix α + G.adjMatrix α - ((k : α) - 1) • (1 : Matrix V V α) =
      Matrix.of (fun _ _ => (1 : α)) - (exGraph G).adjMatrix α := by
  ext u v
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [adjMatrix_mul_self_apply_self, hreg.degree_eq, if_pos rfl, if_neg G.irrefl,
      if_neg (exGraph G).irrefl]
    ring
  · rw [adjMatrix_mul_self_apply_of_ne G hG huv, if_neg huv]
    by_cases hadj : G.Adj u v
    · have hno : ¬ ∃ w, G.Adj u w ∧ G.Adj w v := fun ⟨w, huw, hwv⟩ =>
        hG.1 u w v huw hwv hadj.symm
      have hX : ¬ (exGraph G).Adj u v := fun h => h.2.1 hadj
      rw [if_neg hno, if_pos hadj, if_neg hX]
      ring
    · by_cases hex : ∃ w, G.Adj u w ∧ G.Adj w v
      · have hX : ¬ (exGraph G).Adj u v := fun h => by
          obtain ⟨w, hw⟩ := hex
          exact h.2.2 w hw
        rw [if_pos hex, if_neg hadj, if_neg hX]
        ring
      · have hX : (exGraph G).Adj u v := ⟨huv, hadj, fun w hw => hex ⟨w, hw⟩⟩
        rw [if_neg hex, if_neg hadj, if_pos hX]
        ring

/-- `A J = k J`. -/
lemma adjMatrix_mul_allOnes {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix α * Matrix.of (fun _ _ => (1 : α)) = (k : α) • Matrix.of (fun _ _ => (1 : α)) := by
  ext u v
  rw [adjMatrix_mul_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, Finset.sum_const, card_neighborFinset_eq_degree,
    hreg.degree_eq, nsmul_eq_mul, smul_eq_mul, mul_one]

/-- `J A = k J`. -/
lemma allOnes_mul_adjMatrix {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    Matrix.of (fun _ _ => (1 : α)) * G.adjMatrix α = (k : α) • Matrix.of (fun _ _ => (1 : α)) := by
  ext u v
  rw [mul_adjMatrix_apply]
  simp only [Matrix.smul_apply, Matrix.of_apply, Finset.sum_const, card_neighborFinset_eq_degree,
    hreg.degree_eq, nsmul_eq_mul, smul_eq_mul, mul_one]

/-- **G2.** `A X = X A`. -/
theorem adjMatrix_mul_exGraph_comm (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix α * (exGraph G).adjMatrix α = (exGraph G).adjMatrix α * G.adjMatrix α := by
  have hX : (exGraph G).adjMatrix α = Matrix.of (fun _ _ => (1 : α)) -
      (G.adjMatrix α * G.adjMatrix α + G.adjMatrix α - ((k : α) - 1) • (1 : Matrix V V α)) := by
    rw [adjMatrix_sq_add_adjMatrix G hG hreg, sub_sub_cancel]
  have hJ : Commute (G.adjMatrix α) (Matrix.of (fun _ _ => (1 : α))) :=
    (adjMatrix_mul_allOnes G hreg).trans (allOnes_mul_adjMatrix G hreg).symm
  have hA : Commute (G.adjMatrix α) (G.adjMatrix α) := Commute.refl _
  have hP : Commute (G.adjMatrix α)
      (G.adjMatrix α * G.adjMatrix α + G.adjMatrix α - ((k : α) - 1) • (1 : Matrix V V α)) :=
    ((hA.mul_right hA).add_right hA).sub_right ((Commute.one_right _).smul_right _)
  rw [hX]
  exact (hJ.sub_right hP).eq

/-! ### The integer versions requested in the blueprint -/

theorem adjMatrix_sq_add_adjMatrix_int (hG : GirthFive G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℤ * G.adjMatrix ℤ + G.adjMatrix ℤ - (k - 1 : ℤ) • (1 : Matrix V V ℤ) =
      Matrix.of (fun _ _ => (1 : ℤ)) - (exGraph G).adjMatrix ℤ :=
  adjMatrix_sq_add_adjMatrix G hG hreg

theorem adjMatrix_mul_exGraph_comm_int (hG : GirthFive G) {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℤ * (exGraph G).adjMatrix ℤ = (exGraph G).adjMatrix ℤ * G.adjMatrix ℤ :=
  adjMatrix_mul_exGraph_comm G hG hreg

end EvenExcess2
