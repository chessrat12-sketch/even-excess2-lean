import EvenExcess2.Graph.Conj

/-!
# G7: Harper's Prop 3.6, even `k`

Setting: `G` is `k`-regular with girth five on `k² + 3` vertices, `k` even, `k ≥ 4`, and `π` is an
orientation of the excess graph.

Write `B = 2A + I`, `w(μ) = tr(B Q_μ)` (`Q_μ` the averaging projector of `Trace.lean`, for
`N = 6·ord π`).  From `tr A = tr X = tr(XA) = 0` and `∑_μ Q_μ = I`:
`∑_μ (2 + c(μ + μ⁻¹)) w(μ) = 2n` for every `c`.

* if `μ⁶ ≠ 1`, `w(μ) = 0` unless the conclusion holds (order 4: `√m` irrational; order `L ≥ 5`,
  `L ≠ 6`: (5.4) + G6);
* `w(1) = 2k + 1`, `w(-1) = 0` (the traces are rational and `m ∓ 8` are not squares);
* the orders 3 and 6 then give `D₃ √(4k+1) = (k²+2k+4)/2`, `D₆ √(4k-7) = (k²-6k)/2`: impossible.

Main result: `prop36_even`.
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

open Finset SimpleGraph Matrix

/-! ### Arithmetic -/

lemma not_isSquare_of_mod8 {q : ℕ} (h : q % 8 = 5) : ¬ IsSquare q := by
  rintro ⟨s, rfl⟩
  have h2 : s * s % 8 = (s % 8) * (s % 8) % 8 := Nat.mul_mod _ _ _
  have : s % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases hs : s % 8 <;> omega

lemma isSquare_of_mul_sqrt {q : ℕ} {D : ℤ} (hD : D ≠ 0) {x : ℚ}
    (h : (D : ℝ) * Real.sqrt q = x) : IsSquare q := by
  by_contra hq
  exact ((irrational_sqrt_natCast_iff.mpr hq).intCast_mul hD).ne_rat x h

lemma eq_zero_of_mul_sqrt {q : ℕ} (hq : q % 8 = 5) {D : ℤ} {x : ℚ}
    (h : (D : ℝ) * Real.sqrt q = x) : D = 0 := by
  by_contra hD
  exact not_isSquare_of_mod8 hq (isSquare_of_mul_sqrt hD h)

lemma eq_zero_of_mul_sqrt_complex {q : ℕ} (hq : q % 8 = 5) {D : ℤ} {x : ℚ}
    (h : (D : ℂ) * (Real.sqrt q : ℂ) = (x : ℂ)) : D = 0 := by
  refine eq_zero_of_mul_sqrt hq (x := x) ?_
  have : (((D : ℝ) * Real.sqrt q : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by push_cast; exact h
  exact_mod_cast this

/-- The final Diophantine contradiction. -/
lemma final_contra {k : ℕ} (hk : 4 ≤ k) (D₃ D₆ : ℤ)
    (h3 : (D₃ : ℝ) * Real.sqrt (4 * k + 1) = ((k : ℝ) ^ 2 + 2 * k + 4) / 2)
    (h6 : (D₆ : ℝ) * Real.sqrt (4 * k - 7) = ((k : ℝ) ^ 2 - 6 * k) / 2) : False := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hD3 : D₃ ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul] at h3
    nlinarith
  have e3 : ((4 * k + 1 : ℕ) : ℝ) = 4 * k + 1 := by push_cast; ring
  obtain ⟨s, hs⟩ : IsSquare (4 * k + 1) :=
    isSquare_of_mul_sqrt hD3 (x := ((k : ℚ) ^ 2 + 2 * k + 4) / 2) (by rw [e3]; push_cast; exact h3)
  have hs' : (s : ℝ) = Real.sqrt (4 * k + 1) := by
    rw [← e3, hs]; push_cast; rw [Real.sqrt_mul_self (Nat.cast_nonneg _)]
  rw [← hs'] at h3
  have h3i : 2 * D₃ * s = (k : ℤ) ^ 2 + 2 * k + 4 := by
    have : (2 * D₃ * s : ℝ) = (k : ℝ) ^ 2 + 2 * k + 4 := by linarith
    exact_mod_cast this
  by_cases hk8 : k < 8
  · have hs6 : s ≤ 6 := by nlinarith
    interval_cases k <;> interval_cases s <;> omega
  · push_neg at hk8
    have hk8' : (8 : ℝ) ≤ k := by exact_mod_cast hk8
    have hD6 : D₆ ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul] at h6
      nlinarith
    have e6 : ((4 * k - 7 : ℕ) : ℝ) = 4 * k - 7 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    obtain ⟨t, ht⟩ : IsSquare (4 * k - 7) :=
      isSquare_of_mul_sqrt hD6 (x := ((k : ℚ) ^ 2 - 6 * k) / 2) (by rw [e6]; push_cast; exact h6)
    have hst : s * s = t * t + 8 := by omega
    have h1 : t < s := by nlinarith
    have h2 : s ≤ t + 2 := by nlinarith
    obtain rfl | rfl : s = t + 1 ∨ s = t + 2 := by omega
    · have : 2 * t + 1 = 8 := by nlinarith
      omega
    · have : t = 1 := by nlinarith
      subst this
      omega

/-! ### Traces -/

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {π : Equiv.Perm V}

variable (G π) in
/-- `w(μ) = tr((2A + I) Q_μ)`. -/
noncomputable def wt (N : ℕ) [NeZero N] (μ : ℂ) : ℂ :=
  (((2 : ℂ) • G.adjMatrix ℂ + 1) * Qm π N μ).trace

variable (G π) in
/-- The conclusion of Prop 3.6 (even case). -/
def Prop36Concl (k : ℕ) : Prop :=
  ∃ (L : ℕ) (_ : NeZero L), 5 ≤ L ∧ L ≠ 6 ∧ 1 ≤ cL π L ∧ ∃ D : ℤ, D ≠ 0 ∧ |D| ≤ 2 * cL π L ∧
    (D : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L 1) : ℂ) =
      2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ j.val

lemma trace_exGraph_mul_adj : ((exGraph G).adjMatrix ℂ * G.adjMatrix ℂ).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [adjMatrix_apply, adjMatrix_apply]
  by_cases h : (exGraph G).Adj u v
  · rw [if_neg (show ¬ G.Adj v u from fun h' => h.2.1 h'.symm), mul_zero]
  · rw [if_neg h, zero_mul]

lemma trace_identity (c : ℂ) :
    (((2 : ℂ) • (1 : Matrix V V ℂ) + c • (exGraph G).adjMatrix ℂ) *
      ((2 : ℂ) • G.adjMatrix ℂ + 1)).trace = 2 * Fintype.card V := by
  have e : ((2 : ℂ) • (1 : Matrix V V ℂ) + c • (exGraph G).adjMatrix ℂ) *
      ((2 : ℂ) • G.adjMatrix ℂ + 1) = (4 : ℂ) • G.adjMatrix ℂ + (2 : ℂ) • 1 +
        (2 * c) • ((exGraph G).adjMatrix ℂ * G.adjMatrix ℂ) + c • (exGraph G).adjMatrix ℂ := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    module
  rw [e]
  simp only [Matrix.trace_add, Matrix.trace_smul, trace_adjMatrix, trace_exGraph_mul_adj,
    Matrix.trace_one, smul_eq_mul]
  ring

variable {N : ℕ} [NeZero N]

lemma trace_sum (hN : π ^ N = 1) (hπ : IsOrientation (exGraph G) π) {ω : ℂ}
    (hω : IsPrimitiveRoot ω N) (c : ℂ) :
    ∑ s : ZMod N, (2 + c * (ω ^ s.val + (ω ^ s.val)⁻¹)) * wt G π N (ω ^ s.val) =
      2 * Fintype.card V := by
  rw [← trace_identity (G := G) c]
  set P := ((2 : ℂ) • (1 : Matrix V V ℂ) + c • (exGraph G).adjMatrix ℂ) *
      ((2 : ℂ) • G.adjMatrix ℂ + 1) with hP
  rw [show P = P * ∑ s : ZMod N, Qm π N (ω ^ s.val) by rw [sum_Qm hN hω, Matrix.mul_one],
    Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hμ : (ω ^ s.val) ^ N = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  set μ := ω ^ s.val
  set B := (2 : ℂ) • G.adjMatrix ℂ + 1
  have hX : ((exGraph G).adjMatrix ℂ * (B * Qm π N μ)).trace = (μ + μ⁻¹) * (B * Qm π N μ).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Qm_mul_X hN G hπ hμ, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
  rw [hP, Matrix.mul_assoc, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.one_mul, hX, smul_eq_mul, smul_eq_mul, wt]
  ring

lemma wt_eq (hN : π ^ N = 1) (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) (hμ2 : μ ^ 2 ≠ 1) :
    wt G π N μ = cmu π μ + 2 * sigmaMu G π μ := by
  unfold wt
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_mul_comm, trace_Qm_mul_adj N hN hG hreg hπ hμ hμ2, sigmaMu_inv,
    trace_Qm N hN hμ, smul_eq_mul]
  ring

lemma wt_inv (hN : π ^ N = 1) (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) (hμ2 : μ ^ 2 ≠ 1) :
    wt G π N μ⁻¹ = wt G π N μ := by
  have hμ' : μ⁻¹ ^ N = 1 := by rw [inv_pow, hμ, inv_one]
  have hμ2' : μ⁻¹ ^ 2 ≠ 1 := by rw [inv_pow, Ne, inv_eq_one]; exact hμ2
  rw [wt_eq hN hG hreg hπ hμ' hμ2', wt_eq hN hG hreg hπ hμ hμ2, cmu_inv, sigmaMu_inv]

lemma wt_two (hN : π ^ N = 1) (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k)
    (hreg : G.IsRegularOfDegree k) (hπ : IsOrientation (exGraph G) π) {μ : ℂ} {L : ℕ}
    (hL : 0 < L) (hμL : μ ^ L = 1) (hμ : μ ^ N = 1) (hμ2 : μ ^ 2 ≠ 1) :
    ∃ D : ℤ, (D : ℂ) * (Real.sqrt (4 * k - 3 - 8 * μ.re) : ℂ) = 2 * wt G π N μ := by
  obtain ⟨D, -, hD⟩ := trace_Em hG hk hreg hπ hL hμL hμ2
  refine ⟨D, ?_⟩
  rw [hD, wt_eq hN hG hreg hπ hμ hμ2]
  ring

lemma wt_rat (ε : ℤ) : ∃ q : ℚ, wt G π N (ε : ℂ) = q := by
  refine ⟨(N : ℚ)⁻¹ * ∑ t : ZMod N, (ε : ℚ) ^ (-t).val *
      ∑ u, (((2 * (if G.Adj ((π ^ t.val) u) u then 1 else 0) +
        (if (π ^ t.val) u = u then 1 else 0) : ℕ)) : ℚ), ?_⟩
  unfold wt Qm
  rw [Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum, smul_eq_mul]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, trace_Pm_mul]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, adjMatrix_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp_all [Equiv.Perm.coe_pow]

lemma isSquare_mod8_helper {k : ℕ} (hk : 4 ≤ k) (hkev : Even k) :
    (4 * k - 3) % 8 = 5 ∧ (4 * k - 11) % 8 = 5 ∧ (4 * k + 5) % 8 = 5 := by
  obtain ⟨j, rfl⟩ := hkev
  omega

/-- `w(1) = 2k + 1`. -/
lemma wt_one (hN : π ^ N = 1) (hG : GirthFive G) {k : ℕ} (hk : 4 ≤ k) (hkev : Even k)
    (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 3)
    (hπ : IsOrientation (exGraph G) π) : wt G π N 1 = 2 * k + 1 := by
  have hn : (Fintype.card V : ℂ) ≠ 0 := by rw [hcard]; positivity
  have h1 : (1 : ℂ) ^ N = 1 := one_pow N
  have hQQ : Qm π N 1 * Qm π N 1 = Qm π N 1 := by rw [Qm_mul_Qm hN h1 h1, if_pos rfl]
  have hQJ : Qm π N 1 * Jm = Jm := by rw [Qm_mul_Jm hN h1, if_pos rfl]
  have hJQ : Jm * Qm π N 1 = Jm := by rw [Jm_mul_Qm hN h1, if_pos rfl]
  have hJJ : (Jm : Matrix V V ℂ) * Jm = (Fintype.card V : ℂ) • Jm := Jm_mul_Jm
  have hE : (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) * (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) =
      Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hQQ, hQJ, hJQ, hJJ, smul_smul]
    rw [show (Fintype.card V : ℂ)⁻¹ * ((Fintype.card V : ℂ)⁻¹ * Fintype.card V) =
      (Fintype.card V : ℂ)⁻¹ by field_simp]
    abel
  have hAQ : G.adjMatrix ℂ * Qm π N 1 = Qm π N 1 * G.adjMatrix ℂ := by
    have h := (commute_adj_Em hN G hG hreg hπ h1).eq
    rw [Em, inv_one, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ (Qm π N 1 * G.adjMatrix ℂ)] at h
    exact smul_right_injective _ two_ne_zero h
  have hAJ : G.adjMatrix ℂ * Jm = (k : ℂ) • Jm := adjMatrix_mul_allOnes G hreg
  have hJA : Jm * G.adjMatrix ℂ = (k : ℂ) • Jm := allOnes_mul_adjMatrix G hreg
  have hAE : G.adjMatrix ℂ * (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) =
      (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) * G.adjMatrix ℂ := by
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAQ, hAJ, hJA]
  have hXQ : (exGraph G).adjMatrix ℂ * Qm π N 1 = (2 : ℂ) • Qm π N 1 := by
    rw [X_mul_Qm hN G hπ h1]; norm_num
  have hXJ : (exGraph G).adjMatrix ℂ * Jm = (2 : ℂ) • Jm := by
    rw [exGraph_adjMatrix_eq hN G hπ, add_mul, Pm_mul_Jm, Pm_mul_Jm, two_smul]
  have hJE : Jm * (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) = 0 := by
    rw [mul_sub, Matrix.mul_smul, hJQ, hJJ, smul_smul, inv_mul_cancel₀ hn, one_smul, sub_self]
  have hXE : (exGraph G).adjMatrix ℂ * (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) =
      (2 : ℂ) • (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) := by
    rw [mul_sub, Matrix.mul_smul, hXQ, hXJ, smul_sub, smul_smul, smul_smul, mul_comm]
  have hsq : G.adjMatrix ℂ * G.adjMatrix ℂ + G.adjMatrix ℂ - ((k : ℂ) - 1) • 1 =
      Jm - (exGraph G).adjMatrix ℂ := adjMatrix_sq_add_adjMatrix G hG hreg
  have hAA : G.adjMatrix ℂ * G.adjMatrix ℂ + G.adjMatrix ℂ =
      ((k : ℂ) - 1) • 1 + Jm - (exGraph G).adjMatrix ℂ := by
    rw [add_sub_assoc, ← hsq]; abel
  have hrel : G.adjMatrix ℂ * G.adjMatrix ℂ * (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) +
      G.adjMatrix ℂ * (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) =
      ((k : ℂ) - 3) • (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm) := by
    rw [← add_mul, hAA, sub_mul, add_mul, hJE, hXE, Matrix.smul_mul, Matrix.one_mul]
    module
  obtain ⟨hm1, hm2, hm3⟩ := isSquare_mod8_helper hk hkev
  have e11 : ((4 * k - 11 : ℕ) : ℝ) = 4 * k - 11 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < ((4 * k - 11 : ℕ) : ℝ) := by rw [e11]; linarith
  obtain ⟨D, e, -, -, htr⟩ := core_trace (G.adjMatrix ℂ) _ hE hAE ((k : ℂ) - 3) hrel
    (Real.sqrt ((4 * k - 11 : ℕ) : ℝ)) (Real.sqrt_pos.mpr hpos) (by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, e11]; push_cast; ring)
  have hJt : (Jm : Matrix V V ℂ).trace = (Fintype.card V : ℂ) := by simp [Matrix.trace, Jm]
  have hBJ : (((2 : ℂ) • G.adjMatrix ℂ + 1) * Jm).trace =
      (2 * (k : ℂ) + 1) * (Fintype.card V : ℂ) := by
    rw [Matrix.add_mul, Matrix.smul_mul, hAJ, Matrix.one_mul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, hJt, smul_eq_mul, smul_eq_mul]
    ring
  have htrE : (((2 : ℂ) • G.adjMatrix ℂ + 1) * (Qm π N 1 - (Fintype.card V : ℂ)⁻¹ • Jm)).trace =
      wt G π N 1 - (2 * k + 1) := by
    rw [mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hBJ, smul_eq_mul]
    unfold wt
    field_simp
  obtain ⟨q, hq⟩ := wt_rat (G := G) (π := π) (N := N) 1
  rw [Int.cast_one] at hq
  have hD : D = 0 := by
    refine eq_zero_of_mul_sqrt_complex hm2 (x := q - (2 * k + 1)) ?_
    rw [← htr, htrE, hq]
    push_cast
    ring
  rw [hD, Int.cast_zero, zero_mul, htrE] at htr
  linear_combination htr

/-- `w(-1) = 0`. -/
lemma wt_neg_one (hN : π ^ N = 1) (hNev : Even N) (hG : GirthFive G) {k : ℕ} (hk : 4 ≤ k)
    (hkev : Even k) (hreg : G.IsRegularOfDegree k) (hπ : IsOrientation (exGraph G) π) :
    wt G π N (-1) = 0 := by
  have h1 : (-1 : ℂ) ^ N = 1 := hNev.neg_one_pow
  have hinv : (-1 : ℂ)⁻¹ = -1 := by norm_num
  have hQQ : Qm π N (-1) * Qm π N (-1) = Qm π N (-1) := by rw [Qm_mul_Qm hN h1 h1, if_pos rfl]
  have hJQ : Jm * Qm π N (-1) = 0 := by rw [Jm_mul_Qm hN h1, if_neg (by norm_num)]
  have hAQ : G.adjMatrix ℂ * Qm π N (-1) = Qm π N (-1) * G.adjMatrix ℂ := by
    have h := (commute_adj_Em hN G hG hreg hπ h1).eq
    rw [Em, hinv, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ (Qm π N (-1) * G.adjMatrix ℂ)] at h
    exact smul_right_injective _ two_ne_zero h
  have hXQ : (exGraph G).adjMatrix ℂ * Qm π N (-1) = (-2 : ℂ) • Qm π N (-1) := by
    rw [X_mul_Qm hN G hπ h1, hinv]; norm_num
  have hsq : G.adjMatrix ℂ * G.adjMatrix ℂ + G.adjMatrix ℂ - ((k : ℂ) - 1) • 1 =
      Jm - (exGraph G).adjMatrix ℂ := adjMatrix_sq_add_adjMatrix G hG hreg
  have hAA : G.adjMatrix ℂ * G.adjMatrix ℂ + G.adjMatrix ℂ =
      ((k : ℂ) - 1) • 1 + Jm - (exGraph G).adjMatrix ℂ := by
    rw [add_sub_assoc, ← hsq]; abel
  have hrel : G.adjMatrix ℂ * G.adjMatrix ℂ * Qm π N (-1) + G.adjMatrix ℂ * Qm π N (-1) =
      ((k : ℂ) + 1) • Qm π N (-1) := by
    rw [← add_mul, hAA, sub_mul, add_mul, hJQ, hXQ, Matrix.smul_mul, Matrix.one_mul]
    module
  obtain ⟨hm1, hm2, hm3⟩ := isSquare_mod8_helper hk hkev
  have e5 : ((4 * k + 5 : ℕ) : ℝ) = 4 * k + 5 := by push_cast; ring
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < ((4 * k + 5 : ℕ) : ℝ) := by rw [e5]; linarith
  obtain ⟨D, e, -, -, htr⟩ := core_trace (G.adjMatrix ℂ) _ hQQ hAQ ((k : ℂ) + 1) hrel
    (Real.sqrt ((4 * k + 5 : ℕ) : ℝ)) (Real.sqrt_pos.mpr hpos) (by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, e5]; push_cast; ring)
  obtain ⟨q, hq⟩ := wt_rat (G := G) (π := π) (N := N) (-1)
  rw [Int.cast_neg, Int.cast_one] at hq
  have hD : D = 0 := by
    refine eq_zero_of_mul_sqrt_complex hm3 (x := q) ?_
    rw [← htr, ← hq]
    rfl
  rw [hD, Int.cast_zero, zero_mul] at htr
  exact htr

/-- If `μ⁶ ≠ 1` and the conclusion fails, `w(μ) = 0`. -/
lemma wt_bad (hN : π ^ N = 1) (hG : GirthFive G) {k : ℕ} (hk : 4 ≤ k) (hkev : Even k)
    (hreg : G.IsRegularOfDegree k) (hπ : IsOrientation (exGraph G) π)
    (hneg : ¬ Prop36Concl G π k) {μ : ℂ} (hμ : μ ^ N = 1) (hμ6 : μ ^ 6 ≠ 1) :
    wt G π N μ = 0 := by
  obtain ⟨L, hL⟩ : ∃ L, orderOf μ = L := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot μ L := hL ▸ IsPrimitiveRoot.orderOf μ
  have hLpos : 0 < L := by
    rw [← hL]
    exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, NeZero.pos N, hμ⟩)
  have hnd : ¬ L ∣ 6 := fun h => hμ6 ((hprim.pow_eq_one_iff_dvd 6).mpr h)
  have hμ2 : μ ^ 2 ≠ 1 := fun h =>
    hnd (dvd_trans ((hprim.pow_eq_one_iff_dvd 2).mp h) (by norm_num))
  rw [wt_eq hN hG hreg hπ hμ hμ2]
  suffices h : 2 * (cmu π μ : ℂ) + 4 * sigmaMu G π μ = 0 by linear_combination h / 2
  have hcase : L = 4 ∨ (5 ≤ L ∧ L ≠ 6) := by
    by_contra hc
    apply hnd
    rcases (show L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 6 by omega) with h | h | h | h <;> rw [h] <;>
      norm_num
  obtain ⟨hm1, hm2, hm3⟩ := isSquare_mod8_helper hk hkev
  rcases hcase with hL4 | ⟨hL5, hL6⟩
  · -- order 4
    subst hL4
    have hμ4 : μ ^ 4 = 1 := hprim.pow_eq_one
    obtain ⟨D, -, hD⟩ := trace_Em hG (by omega : 3 ≤ k) hreg hπ (by norm_num : 0 < 4) hμ4 hμ2
    have hsq : μ ^ 2 = -1 := by
      have : (μ ^ 2 - 1) * (μ ^ 2 + 1) = 0 := by linear_combination hμ4
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hμ2
      · exact eq_neg_of_add_eq_zero_left h
    have hre0 : μ.re = 0 := by
      have : (μ - Complex.I) * (μ + Complex.I) = 0 := by
        linear_combination hsq - Complex.I_sq
      rcases mul_eq_zero.mp this with h | h
      · simp [sub_eq_zero.mp h]
      · simp [eq_neg_of_add_eq_zero_left h]
    have hpw : ∀ r : ℕ, ∃ m : ℤ, (μ ^ r).re = m := by
      intro r
      have : μ ^ r = 1 ∨ μ ^ r = μ ∨ μ ^ r = -1 ∨ μ ^ r = -μ := by
        induction r with
        | zero => left; rw [pow_zero]
        | succ r ih =>
          rw [pow_succ]
          rcases ih with h | h | h | h <;> rw [h]
          · right; left; ring
          · right; right; left; rw [← sq, hsq]
          · right; right; right; ring
          · left; linear_combination -hsq
      rcases this with h | h | h | h <;> rw [h]
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hre0]⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp [hre0]⟩
    have hadd : ∀ a b : ℂ, (∃ m : ℤ, a.re = m) → (∃ m : ℤ, b.re = m) →
        ∃ m : ℤ, (a + b).re = m := by
      rintro a b ⟨m1, h1⟩ ⟨m2, h2⟩
      exact ⟨m1 + m2, by simp [h1, h2]⟩
    have hσ : ∃ m : ℤ, (sigmaMu G π μ).re = m := by
      unfold sigmaMu
      refine Finset.sum_induction _ (fun z : ℂ => ∃ m : ℤ, z.re = m) hadd ⟨0, by simp⟩ ?_
      intro Z _
      split_ifs
      · exact Finset.sum_induction _ (fun z : ℂ => ∃ m : ℤ, z.re = m) hadd ⟨0, by simp⟩
          fun r _ => hpw r
      · exact ⟨0, by simp⟩
    obtain ⟨m, hm⟩ := hσ
    have hre := congrArg Complex.re hD
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.add_re, Complex.natCast_re,
      Complex.natCast_im, hm, hre0] at hre
    norm_num at hre
    have e3 : ((4 * k - 3 : ℕ) : ℝ) = 4 * k - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hD0 : D = 0 := by
      refine eq_zero_of_mul_sqrt hm1 (x := 2 * cmu π μ + 4 * m) ?_
      rw [e3]
      push_cast
      linarith
    rw [hD0, Int.cast_zero, zero_mul] at hD
    exact hD.symm
  · -- order `L ≥ 5`, `L ≠ 6`
    haveI : NeZero L := ⟨hLpos.ne'⟩
    obtain ⟨i, hi, hzi⟩ := (zeta_isPrimitiveRoot (p := L)).eq_pow_of_pow_eq_one hprim.pow_eq_one
    have hcop : i.Coprime L :=
      ((zeta_isPrimitiveRoot (p := L)).pow_iff_coprime hLpos i).mp (hzi ▸ hprim)
    set a := ZMod.unitOfCoprime i hcop
    have ha : psi L (a : ZMod L) = μ := by
      rw [ZMod.coe_unitOfCoprime, psi, ZMod.val_natCast, Nat.mod_eq_of_lt hi, hzi]
    obtain ⟨D₁, hD₁le, hD₁⟩ := harper54_one hG (by omega : 3 ≤ k) hreg hπ L (by omega)
    have hD₁0 : D₁ = 0 := by
      by_contra h
      apply hneg
      refine ⟨L, inferInstance, hL5, hL6, ?_, D₁, h, hD₁le, hD₁⟩
      by_contra hc
      have h0 : cL π L = 0 := by omega
      rw [h0] at hD₁le
      exact h (abs_nonpos_iff.mp (by exact_mod_cast hD₁le))
    obtain ⟨Da, -, hDa⟩ := harper54 hG (by omega : 3 ≤ k) hreg hπ L (by omega) a
    have hsq := harperD_sq_eq hG (by omega : 3 ≤ k) hreg hπ L (by omega) a D₁ Da hD₁ hDa
    rw [hD₁0, zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at hsq
    rw [hsq, Int.cast_zero, zero_mul, ← sigmaMu_psi a, ← cmu_psi a, ha] at hDa
    exact hDa.symm

end Graph

/-! ### The main theorem -/

section Main

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {π : Equiv.Perm V}

/-- **Prop 3.6, even `k`.** For a `k`-regular graph of girth five on `k² + 3` vertices with `k`
even, `k ≥ 4`, and any orientation `π` of its excess graph, some `L ≥ 5`, `L ≠ 6`, has `c_L ≥ 1`
and a nonzero integer `D = D_L(1)` with `|D| ≤ 2 c_L` and
`D √(4k - 3 - 4·2cos(2π/L)) = 2 c_L + 4 ∑_j ρ_L(j) ζ_L^j`. -/
theorem prop36_even (hG : GirthFive G) {k : ℕ} (hk : 4 ≤ k) (hkev : Even k)
    (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 3)
    (hπ : IsOrientation (exGraph G) π) :
    ∃ (L : ℕ) (_ : NeZero L), 5 ≤ L ∧ L ≠ 6 ∧ 1 ≤ cL π L ∧ ∃ D : ℤ, D ≠ 0 ∧
      |D| ≤ 2 * cL π L ∧
      (D : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L 1) : ℂ) =
        2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ j.val := by
  by_contra hneg
  obtain ⟨M, hMdef⟩ : ∃ M, orderOf π = M := ⟨_, rfl⟩
  have hM : 0 < M := hMdef ▸ orderOf_pos π
  obtain ⟨N, hNdef⟩ : ∃ N, N = M * 6 := ⟨_, rfl⟩
  haveI : NeZero N := ⟨by rw [hNdef]; positivity⟩
  have hN : π ^ N = 1 := by rw [hNdef, pow_mul, ← hMdef, pow_orderOf_eq_one, one_pow]
  have hNev : Even N := ⟨M * 3, by rw [hNdef]; ring⟩
  have hω : IsPrimitiveRoot (zeta N) N := zeta_isPrimitiveRoot
  set ω := zeta N
  have hωN : ∀ n : ℕ, (ω ^ n) ^ N = 1 := fun n => by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  -- reduce the trace sum to the six `6`-th roots of unity
  have hred : ∀ c : ℂ, ∑ q ∈ range 6, (2 + c * ((ω ^ M) ^ q + ((ω ^ M) ^ q)⁻¹)) *
      wt G π N ((ω ^ M) ^ q) = 2 * Fintype.card V := by
    intro c
    have e := sum_zmod_val (p := N) (fun n => (2 + c * (ω ^ n + (ω ^ n)⁻¹)) * wt G π N (ω ^ n))
    rw [← trace_sum hN hπ hω c, e, show range N = range (M * 6) by rw [hNdef],
      sum_range_mul_block]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single 0]
    · rw [add_zero, pow_mul]
    · intro i hi hi0
      rw [wt_bad hN hG hk hkev hreg hπ hneg (hωN _), mul_zero]
      rw [Ne, ← pow_mul, hω.pow_eq_one_iff_dvd, hNdef]
      intro hd
      have h1 : M ∣ M * q + i := Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 6) hd
      have h2 : M ∣ i := (Nat.dvd_add_right (Dvd.intro q rfl)).mp h1
      have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) h2
      have h4 := Finset.mem_range.mp hi
      omega
    · intro h
      exact absurd (Finset.mem_range.mpr hM) h
  -- the primitive sixth root `ζ`
  set ζ := ω ^ M with hζ
  have hζN : ∀ q : ℕ, (ζ ^ q) ^ N = 1 := fun q => by rw [hζ, ← pow_mul ω M q]; exact hωN _
  have hζ6 : ζ ^ 6 = 1 := by rw [hζ, ← pow_mul, ← hNdef]; exact hω.pow_eq_one
  have hζne : ∀ j, 0 < j → j < 6 → ζ ^ j ≠ 1 := by
    intro j h0 h6 h
    rw [hζ, ← pow_mul, hω.pow_eq_one_iff_dvd, hNdef] at h
    have := Nat.le_of_dvd (by positivity) h
    nlinarith
  have h3 : ζ ^ 3 = -1 := by
    have : (ζ ^ 3 - 1) * (ζ ^ 3 + 1) = 0 := by linear_combination hζ6
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) (hζne 3 (by norm_num) (by norm_num))
    · exact eq_neg_of_add_eq_zero_left h
  have hquad : ζ ^ 2 - ζ + 1 = 0 := by
    have : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp this with h | h
    · exfalso
      apply hζne 2 (by norm_num) (by norm_num)
      rw [eq_neg_of_add_eq_zero_left h]; norm_num
    · exact h
  have hζ0 : ζ ≠ 0 := by rintro h; rw [h] at hquad; norm_num at hquad
  have hm1 : (1 - ζ) * ζ = 1 := by linear_combination -hquad
  have hinv1 : ζ⁻¹ = 1 - ζ := (eq_inv_of_mul_eq_one_left hm1).symm
  have hp2 : ζ ^ 2 = ζ - 1 := by linear_combination hquad
  have hp4 : ζ ^ 4 = -ζ := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, h3]; ring
  have hp5 : ζ ^ 5 = 1 - ζ := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, h3, hp2]; ring
  have hm2 : (-ζ) * (ζ - 1) = 1 := by linear_combination -hquad
  have hinv2 : (ζ - 1)⁻¹ = -ζ := (eq_inv_of_mul_eq_one_left hm2).symm
  have hinv4 : (-ζ)⁻¹ = ζ - 1 := by rw [← hinv2, inv_inv]
  have hinv5 : (1 - ζ)⁻¹ = ζ := by rw [← hinv1, inv_inv]
  have hθ0 : ζ ^ 0 + (ζ ^ 0)⁻¹ = 2 := by norm_num
  have hθ1 : ζ ^ 1 + (ζ ^ 1)⁻¹ = 1 := by rw [pow_one, hinv1]; ring
  have hθ2 : ζ ^ 2 + (ζ ^ 2)⁻¹ = -1 := by rw [hp2, hinv2]; ring
  have hθ3 : ζ ^ 3 + (ζ ^ 3)⁻¹ = -2 := by rw [h3]; norm_num
  have hθ4 : ζ ^ 4 + (ζ ^ 4)⁻¹ = -1 := by rw [hp4, hinv4]; ring
  have hθ5 : ζ ^ 5 + (ζ ^ 5)⁻¹ = 1 := by rw [hp5, hinv5]; ring
  have hsq2 : (ζ ^ 2) ^ 2 ≠ 1 := by rw [← pow_mul]; exact hζne 4 (by norm_num) (by norm_num)
  have hsq1 : ζ ^ 2 ≠ 1 := hζne 2 (by norm_num) (by norm_num)
  have hw4 : wt G π N (ζ ^ 4) = wt G π N (ζ ^ 2) := by
    have hm : ζ ^ 4 * ζ ^ 2 = 1 := by rw [← pow_add]; exact hζ6
    have : ζ ^ 4 = (ζ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hm
    rw [this, wt_inv hN hG hreg hπ (hζN 2) hsq2]
  have hw5 : wt G π N (ζ ^ 5) = wt G π N (ζ ^ 1) := by
    have hm : ζ ^ 5 * ζ ^ 1 = 1 := by rw [← pow_add]; exact hζ6
    have : ζ ^ 5 = (ζ ^ 1)⁻¹ := eq_inv_of_mul_eq_one_left hm
    rw [this, wt_inv hN hG hreg hπ (hζN 1) (by rw [pow_one]; exact hsq1)]
  have hw0 : wt G π N (ζ ^ 0) = 2 * k + 1 := by
    rw [pow_zero]; exact wt_one hN hG hk hkev hreg hcard hπ
  have hw3 : wt G π N (ζ ^ 3) = 0 := by
    rw [h3]; exact wt_neg_one hN hNev hG hk hkev hreg hπ
  have eqA := hred (-1)
  have eqB := hred 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at eqA eqB
  rw [hθ0, hθ1, hθ2, hθ3, hθ4, hθ5, hw4, hw5, hw0, hw3, hcard] at eqA eqB
  push_cast at eqA eqB
  -- the two remaining unknowns
  have hnorm : ∀ q : ℕ, ‖ζ ^ q‖ = 1 := fun q =>
    Complex.norm_eq_one_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hζ6, one_pow])
      (by norm_num : 6 ≠ 0)
  have hre1 : (ζ ^ 1).re = 1 / 2 := by
    have h := (add_inv_eq_two_re (hnorm 1)).symm.trans hθ1
    have : (2 * (ζ ^ 1).re : ℝ) = 1 := by exact_mod_cast h
    linarith
  have hre2 : (ζ ^ 2).re = -1 / 2 := by
    have h := (add_inv_eq_two_re (hnorm 2)).symm.trans hθ2
    have : (2 * (ζ ^ 2).re : ℝ) = -1 := by exact_mod_cast h
    linarith
  obtain ⟨D₆, hD₆⟩ := wt_two hN hG (by omega : 3 ≤ k) hreg hπ (by norm_num : 0 < 6)
    (by rw [← pow_mul]; exact hζ6) (hζN 1) (by rw [pow_one]; exact hsq1)
  obtain ⟨D₃, hD₃⟩ := wt_two hN hG (by omega : 3 ≤ k) hreg hπ (by norm_num : 0 < 3)
    (by rw [← pow_mul]; exact hζ6) (hζN 2) hsq2
  rw [hre1, show (4 * (k : ℝ) - 3 - 8 * (1 / 2)) = 4 * k - 7 by ring] at hD₆
  rw [hre2, show (4 * (k : ℝ) - 3 - 8 * (-1 / 2)) = 4 * k + 1 by ring] at hD₃
  have hx : (D₃ : ℂ) * (Real.sqrt (4 * k + 1) : ℂ) = ((k : ℂ) ^ 2 + 2 * k + 4) / 2 := by
    rw [hD₃]
    linear_combination (3 / 8 : ℂ) * eqA - (1 / 8 : ℂ) * eqB
  have hy : (D₆ : ℂ) * (Real.sqrt (4 * k - 7) : ℂ) = ((k : ℂ) ^ 2 - 6 * k) / 2 := by
    rw [hD₆]
    linear_combination (3 / 8 : ℂ) * eqB - (1 / 8 : ℂ) * eqA
  refine final_contra hk D₃ D₆ ?_ ?_
  · have hx' : ((D₃ * Real.sqrt (4 * k + 1) : ℝ) : ℂ) = ((((k : ℝ) ^ 2 + 2 * k + 4) / 2 : ℝ) : ℂ) := by
      push_cast; exact hx
    exact Complex.ofReal_injective hx'
  · have hy' : ((D₆ * Real.sqrt (4 * k - 7) : ℝ) : ℂ) = ((((k : ℝ) ^ 2 - 6 * k) / 2 : ℝ) : ℂ) := by
      push_cast; exact hy
    exact Complex.ofReal_injective hy'

/-- **Prop 3.6, even `k`**, with the orientation supplied. -/
theorem prop36_even' (hG : GirthFive G) {k : ℕ} (hk : 4 ≤ k) (hkev : Even k)
    (hreg : G.IsRegularOfDegree k) (hcard : Fintype.card V = k ^ 2 + 3) :
    ∃ π : Equiv.Perm V, IsOrientation (exGraph G) π ∧ Prop36Concl G π k := by
  obtain ⟨π, hπ⟩ := exists_orient (exGraph G) (exGraph_regular G hG hreg hcard)
  exact ⟨π, hπ, prop36_even hG hk hkev hreg hcard hπ⟩

end Main

#print axioms EvenExcess2.prop36_even
#print axioms EvenExcess2.prop36_even'

end EvenExcess2
