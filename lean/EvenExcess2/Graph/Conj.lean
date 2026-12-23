import EvenExcess2.Graph.Trace

/-!
# G6: conjugation invariance of `D_L(a)²` (via irreducibility of `Φ_L`)

`β(X) = 2c + 4 ∑_j ρ(j) X^j ∈ ℤ[X]` and `Δ(X) = m - 4X - 4X^{L-1}`, so that
`β(ζ^a) = 2c + 4 ∑ ρ(j) ζ^{aj}` and `Δ(ζ^a) = m - 4θ_a` (`θ_a = 2cos(2πa/L)`).

* `conj_sq_eq` (abstract): if `D₁ √(m - 4θ₁) = β(ζ)` and `D_a √(m - 4θ_a) = β(ζ^a)` with
  `m - 4θ > 0`, then `Φ_L ∣ β² - D₁² Δ` and hence `D_a² = D₁²`.
* `harperD_sq_eq` : the graph version, for the integers `D` of (5.4) (`harper54`).
* `harperD_split` : if `D₁ ≠ 0` then `Φ_L ∣ β² - D₁² Δ` in `ℤ[X]` and
  `m - 4·2cos(2π/L) = (β(ζ_L)/D₁)²`.
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

open Polynomial Finset

/-- `β(X) = 2c + 4 ∑_j ρ(j) X^{j}`. -/
noncomputable def betaPoly {L : ℕ} [NeZero L] (c : ℕ) (ρ : ZMod L → ℕ) : ℤ[X] :=
  C (2 * (c : ℤ)) + 4 * ∑ j : ZMod L, C (ρ j : ℤ) * X ^ j.val

/-- `Δ(X) = m - 4X - 4X^{L-1}`. -/
noncomputable def discPoly (L : ℕ) (m : ℤ) : ℤ[X] := C m - 4 * X - 4 * X ^ (L - 1)

lemma aeval_betaPoly {L : ℕ} [NeZero L] (c : ℕ) (ρ : ZMod L → ℕ) (x : ℂ) :
    aeval x (betaPoly c ρ) = 2 * c + 4 * ∑ j : ZMod L, (ρ j : ℂ) * x ^ j.val := by
  simp [betaPoly, map_sum, map_ofNat]

lemma aeval_betaPoly_psi {L : ℕ} [NeZero L] (c : ℕ) (ρ : ZMod L → ℕ) (a : ZMod L) :
    aeval (psi L a) (betaPoly c ρ) =
      2 * c + 4 * ∑ j : ZMod L, (ρ j : ℂ) * zeta L ^ (a.val * j.val) := by
  rw [aeval_betaPoly]
  simp only [psi, ← pow_mul]

lemma aeval_discPoly_psi {L : ℕ} [NeZero L] (m : ℤ) (a : ZMod L) :
    aeval (psi L a) (discPoly L m) = (((m : ℝ) - 4 * theta L a : ℝ) : ℂ) := by
  have h1 : psi L a ^ (L - 1) = psi L (-a) := by
    rw [psi_neg, pow_pred_eq_inv (psi_pow_p a)]
  simp only [discPoly, map_sub, map_mul, aeval_C, aeval_X, map_pow, algebraMap_int_eq,
    eq_intCast, h1, map_intCast, map_ofNat]
  push_cast
  rw [theta_eq]
  ring

/-- **G6, abstract form.** -/
theorem conj_sq_eq {L : ℕ} [NeZero L] (hL : 2 ≤ L) (m : ℤ) (β : ℤ[X]) (a : (ZMod L)ˣ)
    (D₁ Da : ℤ) (h1pos : 0 < (m : ℝ) - 4 * theta L 1)
    (hapos : 0 < (m : ℝ) - 4 * theta L (a : ZMod L))
    (h1 : (D₁ : ℂ) * (Real.sqrt ((m : ℝ) - 4 * theta L 1) : ℂ) = aeval (zeta L) β)
    (ha : (Da : ℂ) * (Real.sqrt ((m : ℝ) - 4 * theta L (a : ZMod L)) : ℂ) =
      aeval (psi L (a : ZMod L)) β) :
    cyclotomic L ℤ ∣ β ^ 2 - C (D₁ ^ 2) * discPoly L m ∧ Da ^ 2 = D₁ ^ 2 := by
  have hLpos : 0 < L := by omega
  have hprim1 : IsPrimitiveRoot (zeta L) L := zeta_isPrimitiveRoot
  have hz : zeta L = psi L 1 := by
    haveI : Fact (1 < L) := ⟨by omega⟩
    rw [psi, ZMod.val_one, pow_one]
  have hsq : ∀ x : ℝ, 0 ≤ x → ((Real.sqrt x : ℂ)) ^ 2 = (x : ℂ) := fun x hx => by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx]
  have hQ1 : aeval (zeta L) (β ^ 2 - C (D₁ ^ 2) * discPoly L m) = 0 := by
    rw [map_sub, map_mul, map_pow, ← h1, hz, aeval_discPoly_psi, aeval_C, algebraMap_int_eq,
      eq_intCast, mul_pow, hsq _ h1pos.le]
    push_cast
    ring
  have hdvd : cyclotomic L ℤ ∣ β ^ 2 - C (D₁ ^ 2) * discPoly L m := by
    rw [cyclotomic_eq_minpoly hprim1 hLpos]
    exact minpoly.isIntegrallyClosed_dvd (hprim1.isIntegral hLpos) hQ1
  refine ⟨hdvd, ?_⟩
  have hQa : aeval (psi L (a : ZMod L)) (β ^ 2 - C (D₁ ^ 2) * discPoly L m) = 0 := by
    obtain ⟨R, hR⟩ := hdvd
    rw [hR, map_mul]
    have hroot : IsRoot (cyclotomic L ℂ) (psi L (a : ZMod L)) :=
      (psi_isPrimitiveRoot a).isRoot_cyclotomic hLpos
    have : aeval (psi L (a : ZMod L)) (cyclotomic L ℤ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
      exact hroot
    rw [this, zero_mul]
  rw [map_sub, map_mul, map_pow, ← ha, aeval_discPoly_psi, aeval_C, algebraMap_int_eq,
    eq_intCast, mul_pow, hsq _ hapos.le] at hQa
  have hx : ((((m : ℝ) - 4 * theta L (a : ZMod L) : ℝ)) : ℂ) ≠ 0 := by
    exact_mod_cast hapos.ne'
  have : ((Da ^ 2 - D₁ ^ 2 : ℤ) : ℂ) * (((m : ℝ) - 4 * theta L (a : ZMod L) : ℝ) : ℂ) = 0 := by
    push_cast at hQa ⊢
    linear_combination hQa
  rcases mul_eq_zero.mp this with h | h
  · have : Da ^ 2 - D₁ ^ 2 = 0 := by exact_mod_cast h
    linarith
  · exact absurd h hx

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {π : Equiv.Perm V}

/-- (5.4) at `a = 1`, written with `ζ_L^j`. -/
theorem harper54_one (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    ∃ D : ℤ, |D| ≤ 2 * cL π L ∧
      (D : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L 1) : ℂ) =
        2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ j.val := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨D, hD, h⟩ := harper54 hG hk hreg hπ L hL 1
  refine ⟨D, hD, ?_⟩
  simpa only [Units.val_one, ZMod.val_one, one_mul] using h

/-- **G6.** For the integers of (5.4): `D_L(a)² = D_L(1)²`. -/
theorem harperD_sq_eq (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a : (ZMod L)ˣ)
    (D₁ Da : ℤ)
    (h1 : (D₁ : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L 1) : ℂ) =
        2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ j.val)
    (ha : (Da : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L a) : ℂ) =
        2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ ((a : ZMod L).val * j.val)) :
    Da ^ 2 = D₁ ^ 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : ((4 * k - 3 : ℤ) : ℝ) = 4 * (k : ℝ) - 3 := by push_cast; ring
  have hpos : ∀ b : ZMod L, 0 < ((4 * k - 3 : ℤ) : ℝ) - 4 * theta L b := fun b => by
    rw [hm]; linarith [theta_le L b]
  refine (conj_sq_eq (by omega) (4 * k - 3) (betaPoly (cL π L) (rhoL G π L)) a D₁ Da (hpos 1)
    (hpos _) ?_ ?_).2
  · rw [hm, aeval_betaPoly, h1]
  · rw [hm, aeval_betaPoly_psi, ha]

/-- **G6, split case.** If `D_L(1) ≠ 0`, then `Φ_L ∣ β² - D₁² (m - 4X - 4X^{L-1})` in `ℤ[X]`, and
`m - 4 λ_L = (β(ζ_L) / D₁)²` with `λ_L = 2 cos(2π/L)`. -/
theorem harperD_split (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (D₁ : ℤ) (hD₁ : D₁ ≠ 0)
    (h1 : (D₁ : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L 1) : ℂ) =
        2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ j.val) :
    cyclotomic L ℤ ∣ betaPoly (cL π L) (rhoL G π L) ^ 2 -
        C (D₁ ^ 2) * discPoly L (4 * k - 3) ∧
      (((4 * k - 3 : ℝ) - 4 * theta L 1 : ℝ) : ℂ) =
        (aeval (zeta L) (betaPoly (cL π L) (rhoL G π L)) / D₁) ^ 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hm : ((4 * k - 3 : ℤ) : ℝ) = 4 * (k : ℝ) - 3 := by push_cast; ring
  have hpos : ∀ b : ZMod L, 0 < ((4 * k - 3 : ℤ) : ℝ) - 4 * theta L b := fun b => by
    rw [hm]; linarith [theta_le L b]
  have h1' : (D₁ : ℂ) * (Real.sqrt (((4 * k - 3 : ℤ) : ℝ) - 4 * theta L 1) : ℂ) =
      aeval (zeta L) (betaPoly (cL π L) (rhoL G π L)) := by
    rw [hm, aeval_betaPoly, h1]
  have hz : zeta L = psi L ((1 : (ZMod L)ˣ) : ZMod L) := by
    haveI : Fact (1 < L) := ⟨by omega⟩
    rw [Units.val_one, psi, ZMod.val_one, pow_one]
  have h1'' := h1'
  rw [hz] at h1''
  refine ⟨(conj_sq_eq (by omega) (4 * k - 3) (betaPoly (cL π L) (rhoL G π L)) 1 D₁ D₁ (hpos 1)
    (hpos _) h1' (by rw [Units.val_one] at h1'' ⊢; exact h1'')).1, ?_⟩
  rw [← h1', hm]
  have hD : (D₁ : ℂ) ≠ 0 := by exact_mod_cast hD₁
  rw [mul_div_cancel_left₀ _ hD, ← Complex.ofReal_pow, Real.sq_sqrt (by rw [← hm]; exact (hpos 1).le)]

#print axioms EvenExcess2.harperD_sq_eq
#print axioms EvenExcess2.harperD_split

end EvenExcess2
