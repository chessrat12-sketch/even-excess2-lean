import EvenExcess2.Graph.Matrix
import EvenExcess2.Graph.Orient

/-!
# G4, step 1: the local identity on an excess cycle

If `π` orients the excess graph (`(exGraph G).Adj u v ↔ v = π u ∨ u = π v`), then the
`X`-neighbours of `v` are exactly `π v, π⁻¹ v`, and `A X = X A` reads entrywise

  `A (π u) v + A (π⁻¹ u) v = A u (π v) + A u (π⁻¹ v)`.

On an orbit `z_i = (π ^ i) z₀` this is `f(i−1,j) + f(i+1,j) = f(i,j−1) + f(i,j+1)`.
-/

namespace EvenExcess2

open Finset SimpleGraph

variable {V : Type*}

/-- A permutation orienting `H` (the conclusion of `exists_orient`). -/
def IsOrientation (H : SimpleGraph V) (π : Equiv.Perm V) : Prop :=
  (∀ u, π u ≠ u) ∧ (∀ u, π (π u) ≠ u) ∧ ∀ u v, H.Adj u v ↔ (v = π u ∨ u = π v)

variable [Fintype V] [DecidableEq V]

lemma exists_isOrientation (H : SimpleGraph V) [DecidableRel H.Adj]
    (h2 : H.IsRegularOfDegree 2) : ∃ π, IsOrientation H π :=
  exists_orient H h2

variable {H : SimpleGraph V} [DecidableRel H.Adj] {π : Equiv.Perm V}

lemma IsOrientation.apply_ne_inv (hπ : IsOrientation H π) (v : V) : π v ≠ π⁻¹ v := fun h =>
  hπ.2.1 v (Equiv.Perm.eq_inv_iff_eq.mp h)

lemma IsOrientation.neighborFinset_eq (hπ : IsOrientation H π) (v : V) :
    H.neighborFinset v = {π v, π⁻¹ v} := by
  ext w
  rw [mem_neighborFinset, hπ.2.2, Finset.mem_insert, Finset.mem_singleton,
    Equiv.Perm.eq_inv_iff_eq]
  exact or_congr_right eq_comm

variable {α : Type*} [CommRing α]

lemma IsOrientation.mul_adjMatrix_apply (hπ : IsOrientation H π) (M : Matrix V V α) (u v : V) :
    (M * H.adjMatrix α) u v = M u (π v) + M u (π⁻¹ v) := by
  rw [SimpleGraph.mul_adjMatrix_apply, hπ.neighborFinset_eq, Finset.sum_pair (hπ.apply_ne_inv v)]

lemma IsOrientation.adjMatrix_mul_apply (hπ : IsOrientation H π) (M : Matrix V V α) (u v : V) :
    (H.adjMatrix α * M) u v = M (π u) v + M (π⁻¹ u) v := by
  rw [SimpleGraph.adjMatrix_mul_apply, hπ.neighborFinset_eq, Finset.sum_pair (hπ.apply_ne_inv u)]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **G4 step 1** (vertex form). -/
theorem rotation_identity (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (u v : V) :
    G.adjMatrix α (π u) v + G.adjMatrix α (π⁻¹ u) v =
      G.adjMatrix α u (π v) + G.adjMatrix α u (π⁻¹ v) := by
  have h : (G.adjMatrix α * (exGraph G).adjMatrix α) u v =
      ((exGraph G).adjMatrix α * G.adjMatrix α) u v := by
    rw [adjMatrix_mul_exGraph_comm G hG hreg]
  rw [hπ.mul_adjMatrix_apply, hπ.adjMatrix_mul_apply] at h
  exact h.symm

/-- **G4 step 1** (orbit form): with `z i = (π ^ i) z₀` and `f i j = A (z i) (z j)`,
`f (i-1) j + f (i+1) j = f i (j-1) + f i (j+1)`. -/
theorem rotation_identity_orbit (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (z₀ : V) (i j : ℤ) :
    G.adjMatrix α ((π ^ (i - 1)) z₀) ((π ^ j) z₀) + G.adjMatrix α ((π ^ (i + 1)) z₀) ((π ^ j) z₀) =
      G.adjMatrix α ((π ^ i) z₀) ((π ^ (j - 1)) z₀) +
        G.adjMatrix α ((π ^ i) z₀) ((π ^ (j + 1)) z₀) := by
  have hs : ∀ n : ℤ, (π ^ (n + 1)) z₀ = π ((π ^ n) z₀) := fun n => by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  have hp : ∀ n : ℤ, (π ^ (n - 1)) z₀ = π⁻¹ ((π ^ n) z₀) := fun n => by
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
  simp only [hs, hp]
  exact (add_comm _ _).trans
    ((rotation_identity G hG hreg hπ ((π ^ i) z₀) ((π ^ j) z₀)).trans (add_comm _ _))

end EvenExcess2
