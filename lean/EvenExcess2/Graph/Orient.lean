import Mathlib

/-!
# G3: orienting a 2-regular graph

For any finite simple 2-regular graph `H` there is a permutation `π` of the vertices with
`π u ≠ u`, `π (π u) ≠ u` and `H.Adj u v ↔ v = π u ∨ u = π v` (`exists_orient`).

Proof: on darts, `next (a → b) = (b → c)` with `c` the other neighbour of `b` is a permutation,
and `next ((next d).symm) = d.symm`. From this, `next^n d ≠ d.symm` for all `n` (descent by two),
so a dart and its reverse lie in different `next`-orbits. Choosing, by a key separating orbits,
one orbit out of each reversed pair gives a set `S` of darts, closed under `next`, containing
exactly one of `d, d.symm`. Every vertex has exactly one `S`-dart leaving it; its head is `π u`.
-/

namespace EvenExcess2

open Finset SimpleGraph

/-! ### Choosing one orbit from each reversed pair (abstract) -/

section Half

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- An invariant of the `σ`-orbit of `d` which separates distinct orbits. -/
noncomputable def orbitKey (σ : Equiv.Perm α) (d : α) : WithBot (Fin (Fintype.card α)) :=
  ((Finset.univ.filter (σ.SameCycle d)).image (Fintype.equivFin α)).max

lemma orbitKey_eq (σ : Equiv.Perm α) {d d' : α} (h : σ.SameCycle d d') :
    orbitKey σ d = orbitKey σ d' := by
  unfold orbitKey
  rw [Finset.filter_congr (p := σ.SameCycle d) (q := σ.SameCycle d')
    (fun x _ => ⟨h.symm.trans, h.trans⟩)]

lemma sameCycle_of_orbitKey_eq (σ : Equiv.Perm α) {d d' : α}
    (h : orbitKey σ d = orbitKey σ d') : σ.SameCycle d d' := by
  unfold orbitKey at h
  have hd : Fintype.equivFin α d ∈
      (Finset.univ.filter (σ.SameCycle d)).image (Fintype.equivFin α) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl σ d⟩)
  obtain ⟨b, hb⟩ := Finset.max_of_mem hd
  have hb' := hb
  rw [h] at hb'
  obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp (Finset.mem_of_max hb)
  obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp (Finset.mem_of_max hb')
  have hxy : x = y := (Fintype.equivFin α).injective (hxb.trans hyb.symm)
  subst hxy
  rw [Finset.mem_filter] at hx hy
  exact hx.2.trans hy.2.symm

/-- Given a permutation `σ` and an involution `r` with `σ (r (σ d)) = r d` such that `d` and `r d`
are never in the same `σ`-orbit, there is a `σ`-invariant set containing exactly one of `d, r d`. -/
lemma exists_half (σ : Equiv.Perm α) (r : α → α) (hr : Function.Involutive r)
    (hconj : ∀ d, σ (r (σ d)) = r d) (hns : ∀ d, ¬ σ.SameCycle d (r d)) :
    ∃ S : Set α, (∀ d, σ d ∈ S ↔ d ∈ S) ∧ (∀ d, r d ∈ S ↔ d ∉ S) := by
  refine ⟨{d | orbitKey σ d < orbitKey σ (r d)}, fun d => ?_, fun d => ?_⟩
  · have h1 : orbitKey σ (σ d) = orbitKey σ d :=
      orbitKey_eq σ (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl σ d))
    have h2 : orbitKey σ (r (σ d)) = orbitKey σ (r d) := by
      apply orbitKey_eq σ
      rw [← hconj d]
      exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl σ _)
    simp only [Set.mem_setOf_eq, h1, h2]
  · have hne : orbitKey σ d ≠ orbitKey σ (r d) := fun h => hns d (sameCycle_of_orbitKey_eq σ h)
    simp only [Set.mem_setOf_eq, hr d, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm hne)⟩

end Half

/-! ### Darts of a 2-regular graph -/

namespace TwoRegular

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- In a 2-regular graph, `b` has exactly one neighbour other than a given neighbour `a`. -/
lemma exists_unique_other (h2 : H.IsRegularOfDegree 2) {a b : V} (hab : H.Adj a b) :
    ∃ c, H.Adj b c ∧ c ≠ a ∧ ∀ c', H.Adj b c' → c' ≠ a → c' = c := by
  have hc : ((H.neighborFinset b).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ((H.mem_neighborFinset b a).mpr hab.symm),
      card_neighborFinset_eq_degree, h2.degree_eq]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hc
  have hmem : ∀ x, x ∈ (H.neighborFinset b).erase a ↔ x ≠ a ∧ H.Adj b x := fun x => by
    rw [Finset.mem_erase, mem_neighborFinset]
  have hcm : c ∈ (H.neighborFinset b).erase a := by
    rw [hc]
    exact Finset.mem_singleton_self c
  rw [hmem] at hcm
  refine ⟨c, hcm.2, hcm.1, fun c' h1 h2' => ?_⟩
  have : c' ∈ (H.neighborFinset b).erase a := (hmem c').mpr ⟨h2', h1⟩
  rw [hc, Finset.mem_singleton] at this
  exact this

/-- The successor dart `(a → b) ↦ (b → c)`, `c` the other neighbour of `b`. -/
noncomputable def nextDart (h2 : H.IsRegularOfDegree 2) (d : H.Dart) : H.Dart :=
  ⟨(d.snd, (exists_unique_other h2 d.adj).choose), (exists_unique_other h2 d.adj).choose_spec.1⟩

variable (h2 : H.IsRegularOfDegree 2)

lemma nextDart_fst (d : H.Dart) : (nextDart h2 d).fst = d.snd := rfl

lemma nextDart_adj (d : H.Dart) : H.Adj d.snd (nextDart h2 d).snd :=
  (exists_unique_other h2 d.adj).choose_spec.1

lemma nextDart_snd_ne (d : H.Dart) : (nextDart h2 d).snd ≠ d.fst :=
  (exists_unique_other h2 d.adj).choose_spec.2.1

lemma nextDart_snd_eq (d : H.Dart) {c : V} (hc : H.Adj d.snd c) (hca : c ≠ d.fst) :
    c = (nextDart h2 d).snd :=
  (exists_unique_other h2 d.adj).choose_spec.2.2 c hc hca

/-- `next ((next d).symm) = d.symm`. -/
lemma nextDart_symm_nextDart (d : H.Dart) : nextDart h2 (nextDart h2 d).symm = d.symm :=
  Dart.ext _ _ (Prod.ext rfl
    (nextDart_snd_eq h2 (nextDart h2 d).symm d.adj.symm (nextDart_snd_ne h2 d).symm).symm)

/-- `next` as a permutation of darts. -/
noncomputable def nextPerm : Equiv.Perm H.Dart where
  toFun := nextDart h2
  invFun d := (nextDart h2 d.symm).symm
  left_inv d := by
    change (nextDart h2 (nextDart h2 d).symm).symm = d
    rw [nextDart_symm_nextDart, Dart.symm_symm]
  right_inv d := by
    change nextDart h2 (nextDart h2 d.symm).symm = d
    rw [nextDart_symm_nextDart, Dart.symm_symm]

lemma nextPerm_apply (d : H.Dart) : nextPerm h2 d = nextDart h2 d := rfl

lemma nextPerm_symm_nextPerm (d : H.Dart) : nextPerm h2 (nextPerm h2 d).symm = d.symm :=
  nextDart_symm_nextDart h2 d

lemma pow_apply_ne_symm_aux (n : ℕ) :
    (∀ d : H.Dart, (nextPerm h2 ^ n) d ≠ d.symm) ∧
      (∀ d : H.Dart, (nextPerm h2 ^ (n + 1)) d ≠ d.symm) := by
  induction n with
  | zero =>
    refine ⟨fun d hd => ?_, fun d hd => ?_⟩
    · rw [pow_zero, Equiv.Perm.one_apply] at hd
      exact d.symm_ne hd.symm
    rw [zero_add, pow_one] at hd
    exact nextDart_snd_ne h2 d (congrArg (fun e : H.Dart => e.snd) hd)
  | succ n ih =>
    refine ⟨ih.2, fun d hd => ?_⟩
    have e : (nextPerm h2 ^ (n + 1 + 1)) d = nextPerm h2 ((nextPerm h2 ^ n) (nextPerm h2 d)) := by
      rw [pow_succ', pow_succ]
      rfl
    rw [e, ← nextPerm_symm_nextPerm h2 d] at hd
    exact ih.1 (nextPerm h2 d) ((nextPerm h2).injective hd)

/-- `next^n d ≠ d.symm`. -/
lemma pow_apply_ne_symm (n : ℕ) (d : H.Dart) : (nextPerm h2 ^ n) d ≠ d.symm :=
  (pow_apply_ne_symm_aux h2 n).1 d

/-- A dart and its reverse are in different `next`-orbits. -/
lemma not_sameCycle_symm (d : H.Dart) : ¬ (nextPerm h2).SameCycle d d.symm := by
  intro h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  exact pow_apply_ne_symm h2 n d hn

end TwoRegular

open TwoRegular in
/-- **G3.** Every finite simple 2-regular graph can be oriented by a permutation `π`:
`π u ≠ u`, `π (π u) ≠ u`, and `u ~ v ↔ v = π u ∨ u = π v`. -/
theorem exists_orient {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (h2 : H.IsRegularOfDegree 2) :
    ∃ π : Equiv.Perm V, (∀ u, π u ≠ u) ∧ (∀ u, π (π u) ≠ u) ∧
      ∀ u v, H.Adj u v ↔ (v = π u ∨ u = π v) := by
  obtain ⟨S, hSσ, hSr⟩ := exists_half (nextPerm h2) Dart.symm Dart.symm_involutive
    (nextPerm_symm_nextPerm h2) (not_sameCycle_symm h2)
  -- at most one `S`-dart leaves a vertex
  have huniq : ∀ d₁ d₂ : H.Dart, d₁ ∈ S → d₂ ∈ S → d₁.fst = d₂.fst → d₁ = d₂ := by
    intro d₁ d₂ h₁ h₂ hfst
    by_contra hne
    have hsnd : d₂.snd ≠ d₁.snd := fun h => hne (Dart.ext _ _ (Prod.ext hfst h.symm))
    have hc : H.Adj d₁.fst d₂.snd := by
      rw [hfst]
      exact d₂.adj
    have key : nextPerm h2 d₁.symm = d₂ :=
      Dart.ext _ _ (Prod.ext hfst (nextDart_snd_eq h2 d₁.symm hc hsnd).symm)
    have h₁' : d₁.symm ∈ S := (hSσ d₁.symm).mp (by rw [key]; exact h₂)
    exact (hSr d₁).mp h₁' h₁
  -- at least one `S`-dart leaves a vertex
  have hex : ∀ u, ∃ d ∈ S, d.fst = u := by
    intro u
    have hpos : 0 < H.degree u := by
      rw [h2.degree_eq]
      norm_num
    obtain ⟨a, ha⟩ := (H.degree_pos_iff_exists_adj u).mp hpos
    by_cases hd : (⟨(u, a), ha⟩ : H.Dart) ∈ S
    · exact ⟨_, hd, rfl⟩
    · have hs : (⟨(u, a), ha⟩ : H.Dart).symm ∈ S := (hSr _).mpr hd
      exact ⟨nextPerm h2 (⟨(u, a), ha⟩ : H.Dart).symm, (hSσ _).mpr hs, rfl⟩
  choose out hout hfst using hex
  have hf_out : ∀ d ∈ S, d = out d.fst := fun d hd =>
    huniq d (out d.fst) hd (hout _) (hfst _).symm
  have hinj : Function.Injective (fun u => (out u).snd) := by
    intro u v huv
    have h1 : nextPerm h2 (out u) = nextPerm h2 (out v) :=
      huniq _ _ ((hSσ _).mpr (hout u)) ((hSσ _).mpr (hout v)) huv
    have h2' := (nextPerm h2).injective h1
    exact (hfst u).symm.trans ((congrArg (fun d : H.Dart => d.fst) h2').trans (hfst v))
  refine ⟨Equiv.ofBijective (fun u => (out u).snd) (Finite.injective_iff_bijective.mp hinj),
    fun u h => ?_, fun u h => ?_, fun u v => ?_⟩
  · exact (out u).fst_ne_snd ((hfst u).trans h.symm)
  · have heq : (out u).symm = out ((out u).snd) :=
      Dart.ext _ _ (Prod.ext (hfst (out u).snd).symm ((hfst u).trans h.symm))
    have hs : (out u).symm ∈ S := by
      rw [heq]
      exact hout _
    exact (hSr (out u)).mp hs (hout u)
  · constructor
    · intro hadj
      by_cases hd : (⟨(u, v), hadj⟩ : H.Dart) ∈ S
      · left
        exact congrArg (fun d : H.Dart => d.snd) (hf_out _ hd)
      · right
        have hd' : (⟨(u, v), hadj⟩ : H.Dart).symm ∈ S := (hSr _).mpr hd
        exact congrArg (fun d : H.Dart => d.snd) (hf_out _ hd')
    · rintro (h | h)
      · subst h
        have ha := (out u).adj
        rw [hfst u] at ha
        exact ha
      · subst h
        have ha := (out v).adj
        rw [hfst v] at ha
        exact ha.symm

end EvenExcess2
