import Mathlib

/-!
# G1–G2: girth five and the excess relation `X`

* `GirthFive G` : no triangles, and two distinct vertices have at most one common neighbour.
* `girthFive_of_egirth` : `5 ≤ G.egirth → GirthFive G`.
* `ExAdj G u v` : `u ≠ v`, not adjacent, no common neighbour (distance ≥ 3); `exGraph G`.
* `exGraph_regular` : for a `k`-regular graph of girth five on `k² + 3` vertices,
  `exGraph G` is 2-regular.
-/

namespace EvenExcess2

open Finset SimpleGraph

section Defs

variable {V : Type*} (G : SimpleGraph V)

/-- Girth at least five, in elementary form: no triangle, and two distinct vertices have at most
one common neighbour (no 4-cycle). -/
def GirthFive : Prop :=
  (∀ u v w, G.Adj u v → G.Adj v w → ¬ G.Adj w u) ∧
  (∀ u v w w', u ≠ v → G.Adj u w → G.Adj w v → G.Adj u w' → G.Adj w' v → w = w')

/-- Extended girth at least five gives `GirthFive`. -/
theorem girthFive_of_egirth (h : 5 ≤ G.egirth) : GirthFive G := by
  have hcyc : ∀ (a : V) (w : G.Walk a a), w.IsCycle → 5 ≤ w.length := by
    intro a w hw
    have := h.trans hw.egirth_le_length
    exact_mod_cast this
  refine ⟨fun u v w huv hvw hwu => ?_, fun u v w w' huv huw hwv huw' hw'v => ?_⟩
  · have hc : (Walk.cons huv (Walk.cons hvw (Walk.cons hwu Walk.nil))).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      simp [Walk.cons_isPath_iff, Sym2.eq_iff, huv.ne, hvw.ne, hwu.ne, huv.ne', hvw.ne', hwu.ne']
    have := hcyc _ _ hc
    simp at this
  · by_contra hne
    have hc : (Walk.cons huw (Walk.cons hwv (Walk.cons hw'v.symm
        (Walk.cons huw'.symm Walk.nil)))).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      simp [Walk.cons_isPath_iff, Sym2.eq_iff, huw.ne, hwv.ne, hw'v.ne, huw'.ne, huw.ne',
        hwv.ne', hw'v.ne', huw'.ne', huv, Ne.symm huv, hne, Ne.symm hne]
    have := hcyc _ _ hc
    simp at this

/-- The excess relation: distinct, non-adjacent, without common neighbour. -/
def ExAdj (u v : V) : Prop :=
  u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w, ¬ (G.Adj u w ∧ G.Adj w v)

/-- The excess graph `X`. -/
def exGraph : SimpleGraph V where
  Adj := ExAdj G
  symm.symm u v h := ⟨h.1.symm, fun h' => h.2.1 h'.symm,
    fun w hw => h.2.2 w ⟨hw.2.symm, hw.1.symm⟩⟩
  loopless.irrefl u h := h.1 rfl

@[simp] lemma exGraph_adj {u v : V} : (exGraph G).Adj u v ↔ ExAdj G u v := Iff.rfl

lemma GirthFive.no_triangle {G : SimpleGraph V} (hG : GirthFive G) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) : ¬ G.Adj w u := hG.1 u v w huv hvw

lemma GirthFive.common_unique {G : SimpleGraph V} (hG : GirthFive G) {u v w w' : V}
    (huv : u ≠ v) (huw : G.Adj u w) (hwv : G.Adj w v) (huw' : G.Adj u w') (hw'v : G.Adj w' v) :
    w = w' := hG.2 u v w w' huv huw hwv huw' hw'v

end Defs

section Count

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

instance instDecidableRelExGraphAdj : DecidableRel (exGraph G).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ G.Adj u v ∧ ∀ w, ¬ (G.Adj u w ∧ G.Adj w v)))

/-- Vertices reached by a path `u ~ w ~ v` with `v ≠ u`. -/
def dist2 (u : V) : Finset V :=
  (G.neighborFinset u).biUnion fun w => (G.neighborFinset w).erase u

variable {G} in
lemma mem_dist2 {u v : V} : v ∈ dist2 G u ↔ v ≠ u ∧ ∃ w, G.Adj u w ∧ G.Adj w v := by
  simp only [dist2, Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset]
  constructor
  · rintro ⟨w, hw, hne, hwv⟩
    exact ⟨hne, w, hw, hwv⟩
  · rintro ⟨hne, w, hw, hwv⟩
    exact ⟨w, hw, hne, hwv⟩

lemma card_dist2 (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k) (u : V) :
    (dist2 G u).card = k * (k - 1) := by
  rw [dist2, Finset.card_biUnion]
  · have h1 : ∀ w ∈ G.neighborFinset u, ((G.neighborFinset w).erase u).card = k - 1 := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr hw.symm),
        card_neighborFinset_eq_degree, hreg.degree_eq]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, card_neighborFinset_eq_degree, hreg.degree_eq,
      smul_eq_mul]
  · intro w₁ hw₁ w₂ hw₂ hne
    show Disjoint ((G.neighborFinset w₁).erase u) ((G.neighborFinset w₂).erase u)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [Finset.mem_erase, mem_neighborFinset] at hv₁ hv₂
    simp only [Finset.mem_coe, mem_neighborFinset] at hw₁ hw₂
    exact hne (hG.2 u v w₁ w₂ hv₁.1.symm hw₁ hv₁.2 hw₂ hv₂.2)

/-- The `X`-neighbourhood of `u` is the complement of `{u} ∪ N(u) ∪ N₂(u)`. -/
lemma exGraph_neighborFinset (u : V) :
    (exGraph G).neighborFinset u = (insert u (G.neighborFinset u ∪ dist2 G u))ᶜ := by
  ext v
  simp only [mem_neighborFinset, Finset.mem_compl, Finset.mem_insert, Finset.mem_union, mem_dist2,
    exGraph_adj, ExAdj]
  constructor
  · rintro ⟨hne, hna, hnw⟩ (rfl | h | ⟨-, w, hw⟩)
    · exact hne rfl
    · exact hna h
    · exact hnw w hw
  · intro h
    refine ⟨fun huv => h (Or.inl huv.symm), fun hadj => h (Or.inr (Or.inl hadj)), fun w hw => ?_⟩
    exact h (Or.inr (Or.inr ⟨fun hvu => h (Or.inl hvu), w, hw.1, hw.2⟩))

/-- **G2 counting.** For a `k`-regular graph of girth five on `k² + 3` vertices, the excess graph
is 2-regular. -/
theorem exGraph_regular (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hcard : Fintype.card V = k ^ 2 + 3) : (exGraph G).IsRegularOfDegree 2 := by
  intro u
  have hu1 : u ∉ G.neighborFinset u ∪ dist2 G u := by
    rw [Finset.mem_union, not_or]
    exact ⟨G.notMem_neighborFinset_self u, fun h => (mem_dist2.mp h).1 rfl⟩
  have hdisj : Disjoint (G.neighborFinset u) (dist2 G u) := by
    rw [Finset.disjoint_left]
    intro v hv hv2
    obtain ⟨-, w, huw, hwv⟩ := mem_dist2.mp hv2
    rw [mem_neighborFinset] at hv
    exact hG.1 u w v huw hwv hv.symm
  have hT : (insert u (G.neighborFinset u ∪ dist2 G u)).card = k ^ 2 + 1 := by
    rw [Finset.card_insert_of_notMem hu1, Finset.card_union_of_disjoint hdisj,
      card_neighborFinset_eq_degree, hreg.degree_eq, card_dist2 G hG hreg]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  have := Finset.card_add_card_compl (insert u (G.neighborFinset u ∪ dist2 G u))
  rw [← exGraph_neighborFinset, hT, hcard] at this
  rw [← card_neighborFinset_eq_degree]
  omega

end Count

end EvenExcess2
