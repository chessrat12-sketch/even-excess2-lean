import EvenExcess2.Graph.Prop36
import EvenExcess2.Sec6
import EvenExcess2.NT.TwoAdic

/-!
# Assembly, part 1: from graph data to "split or (5.5)"

* `sqModCyclo_of_split` : general `L` bridge: `m - 4θ_L(1) = (β(ζ)/D)²` with `D ≠ 0` gives
  `SqModCyclo L m` (integral closure of `ℤ[ζ_L]`).
* `split_or_eq55` : for every `L ≥ 3`, either `D_L(1) ≠ 0` and `SqModCyclo L (4k-3)`, or
  `D_L(1) = 0` and (5.5) holds (`Sec6.Eq55`).
* `graph_S` : for a prime `p` with `D_p(1) ≠ 0`, real numbers `S a` with
  `D₁ S a = 2c + 4 ∑ ρ ζ^{aj}`, `S a² = m - 4θ(a)`, `S (-a) = S a`.
* counting relations `cL_mono`, `rhoL_le_of_dvd`, and `cycLen_le_card`.
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

namespace Assembly

open Polynomial Finset

/-! ### The general `L` bridge -/

lemma theta_one_eq {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    (theta L 1 : ℂ) = zeta L + (zeta L)⁻¹ := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  rw [theta_eq, psi_neg, psi, ZMod.val_one, pow_one]

theorem sqModCyclo_of_split {L : ℕ} [NeZero L] (hL : 3 ≤ L) (m : ℤ) (β : ℤ[X]) (D : ℤ)
    (hD : D ≠ 0) (h : ((((m : ℝ) - 4 * theta L 1 : ℝ)) : ℂ) = (aeval (zeta L) β / D) ^ 2) :
    SqModCyclo L m := by
  have hLpos : 0 < L := by omega
  have hprim : IsPrimitiveRoot (zeta L) L := zeta_isPrimitiveRoot
  have hζL : zeta L ^ L = 1 := hprim.pow_eq_one
  have hinv : zeta L ^ (L - 1) = (zeta L)⁻¹ := pow_pred_eq_inv hζL
  set s : ℂ := aeval (zeta L) β / D with hsdef
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hs : (D : ℂ) * s = aeval (zeta L) β := by rw [hsdef]; field_simp
  have hs2' : s ^ 2 = (m : ℂ) - 4 * zeta L - 4 * zeta L ^ (L - 1) := by
    rw [← h, hinv]
    push_cast
    rw [theta_one_eq (by omega)]
    ring
  have hs2 : s ^ 2 = aeval (zeta L) (C m - 4 * X - 4 * X ^ (L - 1)) := by
    rw [hs2']
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_pow, algebraMap_int_eq, eq_intCast,
      map_ofNat, map_intCast]
  have hζint : IsIntegral ℤ (zeta L) := hprim.isIntegral hLpos
  have hint : IsIntegral ℤ s := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [hs2']
    have hm : IsIntegral ℤ (m : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := m))
    have h4 : IsIntegral ℤ (4 : ℂ) := by
      simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := 4))
    exact (hm.sub (h4.mul hζint)).sub (h4.mul (hζint.pow _))
  obtain ⟨R, hR⟩ := TwoAdic.exists_poly_of_isIntegral β D hD s hs hint
  refine ⟨R, ?_⟩
  have hroot : aeval (zeta L) (R ^ 2 - C m + 4 * X + 4 * X ^ (L - 1)) = 0 := by
    have : aeval (zeta L) (R ^ 2 - C m + 4 * X + 4 * X ^ (L - 1)) =
        s ^ 2 - aeval (zeta L) (C m - 4 * X - 4 * X ^ (L - 1)) := by
      rw [hR]
      simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, map_ofNat]
      ring
    rw [this, hs2, sub_self]
  rw [cyclotomic_eq_minpoly hprim hLpos]
  exact minpoly.isIntegrallyClosed_dvd hζint hroot

/-! ### Graph data -/

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {π : Equiv.Perm V}

/-- `D_L(1) = 0` gives (5.5). -/
theorem eq55_of_D_zero (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (h1 : (0 : ℂ) = 2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ j.val) :
    Sec6.Eq55 L (cL π L) (rhoL G π L) := by
  intro a ha
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨Da, -, hDa⟩ := harper54 hG hk hreg hπ L hL u
  have hsq := harperD_sq_eq hG hk hreg hπ L hL u 0 Da (by rw [Int.cast_zero, zero_mul]; exact h1)
    hDa
  rw [zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at hsq
  rw [hsq, Int.cast_zero, zero_mul] at hDa
  exact hDa.symm

/-- `D_L(1) ≠ 0` gives `SqModCyclo L (4k - 3)`. -/
theorem split_of_D_ne_zero (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k)
    (hreg : G.IsRegularOfDegree k) (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L]
    (hL : 3 ≤ L) (D₁ : ℤ) (hD : D₁ ≠ 0)
    (h1 : (D₁ : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L 1) : ℂ) =
        2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ j.val) :
    SqModCyclo L (4 * k - 3) := by
  obtain ⟨-, h2⟩ := harperD_split hG hk hreg hπ L hL D₁ hD h1
  refine sqModCyclo_of_split hL _ (betaPoly (cL π L) (rhoL G π L)) D₁ hD ?_
  rw [← h2]
  push_cast
  ring

/-- **Split or (5.5).** -/
theorem split_or_eq55 (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    SqModCyclo L (4 * k - 3) ∨ Sec6.Eq55 L (cL π L) (rhoL G π L) := by
  obtain ⟨D₁, -, h1⟩ := harper54_one hG hk hreg hπ L hL
  by_cases hD : D₁ = 0
  · right
    refine eq55_of_D_zero hG hk hreg hπ L hL ?_
    rw [← h1, hD, Int.cast_zero, zero_mul]
  · exact Or.inl (split_of_D_ne_zero hG hk hreg hπ L hL D₁ hD h1)

/-- Real `S` for a prime `p` with `D_p(1) ≠ 0`. -/
theorem graph_S (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (D₁ : ℤ)
    (hD : D₁ ≠ 0)
    (h1 : (D₁ : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta p 1) : ℂ) =
        2 * cL π p + 4 * ∑ j : ZMod p, (rhoL G π p j : ℂ) * zeta p ^ j.val) :
    ∃ S : ZMod p → ℝ,
      (∀ a ≠ 0, (D₁ : ℂ) * S a =
        2 * ((cL π p : ℤ) : ℂ) + 4 * ∑ j, (rhoL G π p j : ℂ) * zeta p ^ (a.val * j.val)) ∧
      (∀ a ≠ 0, S a ^ 2 = (((4 * k - 3 : ℤ)) : ℝ) - 4 * theta p a) ∧ (∀ a, S (-a) = S a) := by
  set Rf : ZMod p → ℂ := fun a =>
    2 * ((cL π p : ℤ) : ℂ) + 4 * ∑ j, (rhoL G π p j : ℂ) * zeta p ^ (a.val * j.val) with hRf
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : ∀ a : ZMod p, 0 < (4 * k - 3 - 4 * theta p a : ℝ) := fun a => by
    linarith [theta_le p a]
  have hreal : ∀ a ≠ (0 : ZMod p), ∃ Da : ℤ, Da ^ 2 = D₁ ^ 2 ∧
      Rf a = ((Da * Real.sqrt (4 * k - 3 - 4 * theta p a) : ℝ) : ℂ) := by
    intro a ha
    set u := Units.mk0 a ha
    obtain ⟨Da, -, hDa⟩ := harper54 hG hk hreg hπ p (by omega) u
    have hsq := harperD_sq_eq hG hk hreg hπ p (by omega) u D₁ Da h1 hDa
    refine ⟨Da, hsq, ?_⟩
    rw [hRf]
    simp only [u, Units.val_mk0] at hDa
    push_cast
    rw [hDa]
  set S : ZMod p → ℝ := fun a => (Rf a).re / D₁ with hSdef
  have hDr : (D₁ : ℝ) ≠ 0 := by exact_mod_cast hD
  refine ⟨S, fun a ha => ?_, fun a ha => ?_, fun a => ?_⟩
  · obtain ⟨Da, -, hDa⟩ := hreal a ha
    show (D₁ : ℂ) * (((Rf a).re / D₁ : ℝ) : ℂ) = Rf a
    rw [hDa, Complex.ofReal_re]
    push_cast
    field_simp
  · obtain ⟨Da, hsq, hDa⟩ := hreal a ha
    show ((Rf a).re / D₁) ^ 2 = _
    rw [hDa, Complex.ofReal_re, div_pow, mul_pow, Real.sq_sqrt (hpos a).le]
    have : ((Da : ℝ)) ^ 2 = (D₁ : ℝ) ^ 2 := by exact_mod_cast hsq
    rw [this]
    field_simp
    push_cast
    ring
  · show (Rf (-a)).re / D₁ = (Rf a).re / D₁
    congr 2
    rw [hRf]
    simp only
    congr 2
    simp only [zeta_pow_val_mul]
    refine Fintype.sum_equiv (Equiv.neg (ZMod p)) _ _ fun j => ?_
    simp only [Equiv.neg_apply, rhoL_neg]
    congr 2
    ring

/-! ### Counting relations -/

lemma cL_mono {M L : ℕ} (h : M ∣ L) : cL π L ≤ cL π M := by
  unfold cL
  exact Finset.card_le_card fun Z hZ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ ⊢
    exact h.trans hZ

lemma rhoL_le_of_dvd {M L : ℕ} (h : M ∣ L) (j : ZMod L) :
    rhoL G π L j ≤ rhoL G π M (ZMod.castHom h (ZMod M) j) := by
  unfold rhoL rotPairs
  refine Finset.card_le_card fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, true_and] at hx ⊢
  obtain ⟨⟨hL, hr⟩, hj⟩ := hx
  refine ⟨⟨h.trans hL, hr⟩, ?_⟩
  rw [← hj, map_natCast]

lemma cycLen_le_card (u : V) : cycLen π u ≤ Fintype.card V :=
  Function.minimalPeriod_le_card

lemma exists_cyc_of_cL {L : ℕ} (h : 1 ≤ cL π L) : ∃ Z : Cyc π, L ∣ Z.len π := by
  unfold cL at h
  obtain ⟨Z, hZ⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ
  exact ⟨Z, hZ⟩

end Assembly

end EvenExcess2
