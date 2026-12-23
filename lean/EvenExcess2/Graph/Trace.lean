import EvenExcess2.Graph.Harper51
import EvenExcess2.Fourier

/-!
# G5: the averaging projectors of the excess cycles and Harper's (5.4)

For a permutation `π` with `π ^ N = 1` and `μ ^ N = 1` put
`Pm n = [v = π^n u]` (the permutation matrix of `π ^ n`) and

  `Qm μ = N⁻¹ ∑_{t : ZMod N} μ^{-t} Pm t`

(the projection onto the `μ`-eigenspace of `Pm 1`), and `Em μ = Qm μ + Qm μ⁻¹`.
If `π` orients the excess graph then `X = Pm 1 + Pm (N-1)`, so `X Em = (μ + μ⁻¹) Em`;
`Em` is a polynomial in `X` (Chebyshev), hence commutes with `A`.

* `trace_idem_nat` : the trace of an idempotent complex matrix is a natural number.
* `core_trace` : if `E² = E`, `AE = EA`, `(A² + A) E = c E` and `r > 0`, `r² = 4c + 1`, then
  `tr((2A+1)E) = D r` for an integer `D` with `|D| ≤ tr E ∈ ℕ`.
* `trace_Qm_mul_adj` : `tr(Qm μ A) = σ(μ⁻¹)` (`μ² ≠ 1`), via Harper 5.1 (a).
* `trace_Em` : the `μ`-form of (5.4).
* `harper54` : **(5.4)**: for `L ≥ 3`, `a ∈ (ZMod L)ˣ`, `θ = 2cos(2πa/L)`, there is an integer
  `D` with `|D| ≤ 2 c_L` and `D √(m - 4θ) = 2 c_L + 4 ∑_j ρ_L(j) ζ_L^{aj}`.
* `rhoL_neg`, `sum_rhoL_le` : `ρ_L(-j) = ρ_L(j)`, `∑_j ρ_L(j) ≤ 2 c_L`.
-/

set_option linter.unusedSectionVars false

namespace EvenExcess2

open Finset SimpleGraph Matrix

/-! ### Powers modulo `N` -/

section PowMod

lemma pow_mod_eq_of_pow_eq_one {M : Type*} [Monoid M] {N : ℕ} {g : M} (hg : g ^ N = 1)
    (n : ℕ) : g ^ (n % N) = g ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n N, pow_add, pow_mul, hg, one_pow, mul_one]

variable {N : ℕ} [NeZero N]

lemma pow_val_add {M : Type*} [Monoid M] {g : M} (hg : g ^ N = 1) (a b : ZMod N) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hg, pow_add]

lemma pow_val_natCast {M : Type*} [Monoid M] {g : M} (hg : g ^ N = 1) (n : ℕ) :
    g ^ (n : ZMod N).val = g ^ n := by
  rw [ZMod.val_natCast, pow_mod_eq_of_pow_eq_one hg]

lemma cpow_val_neg {μ : ℂ} (hμ : μ ^ N = 1) (a : ZMod N) : μ ^ (-a).val = μ⁻¹ ^ a.val := by
  rw [inv_pow]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_val_add hμ, neg_add_cancel, ZMod.val_zero, pow_zero]

lemma ne_zero_of_pow_eq_one {μ : ℂ} (hμ : μ ^ N = 1) : μ ≠ 0 := by
  rintro rfl
  rw [zero_pow (NeZero.ne N)] at hμ
  exact zero_ne_one hμ

lemma sum_pow_val {μ : ℂ} (hμ : μ ^ N = 1) :
    ∑ t : ZMod N, μ ^ t.val = if μ = 1 then (N : ℂ) else 0 := by
  rw [sum_zmod_val (fun n => μ ^ n)]
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, hμ, sub_self, zero_div]

lemma sum_pow_neg_val {μ : ℂ} (hμ : μ ^ N = 1) :
    ∑ t : ZMod N, μ ^ (-t).val = if μ = 1 then (N : ℂ) else 0 := by
  rw [← sum_pow_val hμ]
  exact Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun t => rfl)

end PowMod

lemma sum_range_mul_block {M : Type*} [AddCommMonoid M] (F : ℕ → M) (ℓ K : ℕ) :
    ∑ n ∈ range (ℓ * K), F n = ∑ q ∈ range K, ∑ i ∈ range ℓ, F (ℓ * q + i) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-! ### Idempotents -/

open LinearMap in
/-- The trace of an idempotent complex matrix is a natural number (its rank). -/
theorem trace_idem_nat {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ}
    (hP : P * P = P) : ∃ e : ℕ, P.trace = e := by
  have h : IsIdempotentElem (Matrix.toLin' P) := by
    show Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP]
  exact ⟨_, by rw [← Matrix.trace_toLin'_eq, h.isProj_range.trace]⟩

/-- **Core of Prop. 5.3.** Let `E` be idempotent, commuting with `A`, with
`(A² + A) E = c E`, and let `r > 0` with `r² = 4c + 1`. Then `tr E = e ∈ ℕ` and
`tr((2A+1)E) = D r` with `D ∈ ℤ`, `|D| ≤ e`. (Proof: `P = r⁻¹ (A - λ₋) E` is idempotent,
`λ₋ = (-1-r)/2`, and so is `E - P`.) -/
theorem core_trace {n : Type*} [Fintype n] [DecidableEq n] (A E : Matrix n n ℂ)
    (hE : E * E = E) (hAE : A * E = E * A) (c : ℂ) (hrel : A * A * E + A * E = c • E)
    (r : ℝ) (hr : 0 < r) (hr2 : (r : ℂ) ^ 2 = 4 * c + 1) :
    ∃ D : ℤ, ∃ e : ℕ, E.trace = e ∧ |D| ≤ e ∧ (((2 : ℂ) • A + 1) * E).trace = D * r := by
  have hR : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hc : c = ((r : ℂ) ^ 2 - 1) / 4 := by rw [hr2]; ring
  have hAA : A * A * E = c • E - A * E := eq_sub_of_add_eq hrel
  have h1 : E * (A * E) = A * E := by rw [← mul_assoc, ← hAE, mul_assoc, hE]
  have h2 : A * E * (A * E) = A * A * E := by rw [mul_assoc, h1, ← mul_assoc]
  have h3 : A * E * E = A * E := by rw [mul_assoc, hE]
  set l : ℂ := (-1 - (r : ℂ)) / 2 with hl
  set B : Matrix n n ℂ := A * E - l • E with hB
  have hEB : E * B = B := by rw [hB, mul_sub, h1, Matrix.mul_smul, hE]
  have hBE : B * E = B := by rw [hB, sub_mul, h3, Matrix.smul_mul, hE]
  have hBB : B * B = (r : ℂ) • B := by
    rw [hB, sub_mul, mul_sub, mul_sub, h2, Matrix.mul_smul, h3, Matrix.smul_mul, h1,
      Matrix.smul_mul, Matrix.mul_smul, hE, smul_smul, hAA, hl, hc]
    module
  set P : Matrix n n ℂ := (r : ℂ)⁻¹ • B with hP
  have hPP : P * P = P := by
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, hBB, smul_smul, smul_smul]
    congr 1
    field_simp
  have hEP : E * P = P := by rw [hP, Matrix.mul_smul, hEB]
  have hPE : P * E = P := by rw [hP, Matrix.smul_mul, hBE]
  have hQQ : (E - P) * (E - P) = E - P := by
    rw [sub_mul, mul_sub, mul_sub, hE, hEP, hPE, hPP]
    abel
  obtain ⟨e1, he1⟩ := trace_idem_nat hPP
  obtain ⟨e2, he2⟩ := trace_idem_nat hQQ
  have htE : E.trace = (e1 + e2 : ℕ) := by
    have : E = (E - P) + P := by abel
    rw [this, Matrix.trace_add, he1, he2]
    push_cast
    ring
  refine ⟨(e1 : ℤ) - e2, e1 + e2, htE, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> push_cast <;> omega
  · have htP : P.trace = (r : ℂ)⁻¹ * ((A * E).trace - l * E.trace) := by
      rw [hP, Matrix.trace_smul, hB, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul]
    rw [he1, htE] at htP
    have hAEt : (A * E).trace = (r : ℂ) * e1 + l * (e1 + e2 : ℕ) := by
      field_simp at htP
      linear_combination -htP
    rw [add_mul, Matrix.smul_mul, one_mul, Matrix.trace_add, Matrix.trace_smul, hAEt, htE, hl]
    push_cast
    ring

/-! ### Permutation matrices and the averaging projectors -/

section Perm

variable {V : Type*} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)

/-- The permutation matrix of `π ^ n`: `Pm n u v = [v = π^n u]`. -/
def Pm (n : ℕ) : Matrix V V ℂ := Matrix.of fun u v => if v = (π ^ n) u then 1 else 0

lemma Pm_apply (n : ℕ) (u v : V) : Pm π n u v = if v = (π ^ n) u then 1 else 0 := rfl

lemma Pm_mul (a b : ℕ) : Pm π a * Pm π b = Pm π (a + b) := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single ((π ^ a) u)]
  · simp only [Pm_apply, if_true, one_mul]
    rw [add_comm, pow_add, Equiv.Perm.mul_apply]
  · intro w _ hw
    simp [Pm_apply, hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Pm_zero : Pm π 0 = 1 := by
  ext u v
  simp [Pm_apply, Matrix.one_apply, eq_comm]

lemma Pm_pow (a n : ℕ) : Pm π a ^ n = Pm π (a * n) := by
  induction n with
  | zero => simp [Pm_zero]
  | succ n ih => rw [pow_succ, ih, Pm_mul, Nat.mul_succ]

lemma Pm_mod {N : ℕ} (hN : π ^ N = 1) (n : ℕ) : Pm π (n % N) = Pm π n := by
  unfold Pm
  rw [pow_mod_eq_of_pow_eq_one hN]

lemma Pm_comm (a b : ℕ) : Commute (Pm π a) (Pm π b) := by
  show Pm π a * Pm π b = Pm π b * Pm π a
  rw [Pm_mul, Pm_mul, add_comm]

lemma trace_Pm_mul (n : ℕ) (M : Matrix V V ℂ) :
    (Pm π n * M).trace = ∑ u, M ((π ^ n) u) u := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Pm_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The all-ones matrix. -/
def Jm : Matrix V V ℂ := Matrix.of fun _ _ => 1

omit [DecidableEq V] in
lemma Jm_mul_Jm : (Jm : Matrix V V ℂ) * Jm = (Fintype.card V : ℂ) • Jm := by
  ext u v
  simp [Jm, Matrix.mul_apply]

lemma Jm_mul_Pm (n : ℕ) : Jm * Pm π n = Jm := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single ((π ^ n)⁻¹ v)]
  · simp [Jm, Pm_apply]
  · intro w _ hw
    simp only [Jm, Pm_apply, Matrix.of_apply, one_mul]
    rw [if_neg]
    intro h
    exact hw (by rw [h]; simp)
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma Pm_mul_Jm (n : ℕ) : Pm π n * Jm = Jm := by
  ext u v
  rw [Matrix.mul_apply, Finset.sum_eq_single ((π ^ n) u)]
  · simp [Jm, Pm_apply]
  · intro w _ hw
    simp [Jm, Pm_apply, hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable (N : ℕ) [NeZero N]

/-- The averaging projector `Qm μ = N⁻¹ ∑_t μ^{-t} π^t`. -/
noncomputable def Qm (μ : ℂ) : Matrix V V ℂ :=
  (N : ℂ)⁻¹ • ∑ t : ZMod N, μ ^ (-t).val • Pm π t.val

/-- `Em μ = Qm μ + Qm μ⁻¹`. -/
noncomputable def Em (μ : ℂ) : Matrix V V ℂ := Qm π N μ + Qm π N μ⁻¹

variable {π N}

lemma Qm_mul (μ : ℂ) (M : Matrix V V ℂ) :
    Qm π N μ * M = (N : ℂ)⁻¹ • ∑ t : ZMod N, μ ^ (-t).val • (Pm π t.val * M) := by
  rw [Qm, Matrix.smul_mul, Finset.sum_mul]
  simp only [Matrix.smul_mul]

lemma mul_Qm (μ : ℂ) (M : Matrix V V ℂ) :
    M * Qm π N μ = (N : ℂ)⁻¹ • ∑ t : ZMod N, μ ^ (-t).val • (M * Pm π t.val) := by
  rw [Qm, Matrix.mul_smul, Finset.mul_sum]
  simp only [Matrix.mul_smul]

lemma Pm_commute_Qm (s : ℕ) (μ : ℂ) : Commute (Pm π s) (Qm π N μ) := by
  unfold Qm
  apply Commute.smul_right
  apply Commute.sum_right
  intro t _
  exact (Pm_comm π s t.val).smul_right _

variable (hN : π ^ N = 1)
include hN

lemma Pm_mul_Qm {μ : ℂ} (hμ : μ ^ N = 1) (s : ℕ) :
    Pm π s * Qm π N μ = μ ^ s • Qm π N μ := by
  rw [mul_Qm, Qm, smul_comm (μ ^ s)]
  congr 1
  rw [Finset.smul_sum]
  have key : ∀ t : ZMod N, μ ^ (-t).val • (Pm π s * Pm π t.val) =
      μ ^ s • (μ ^ (-((s : ZMod N) + t)).val • Pm π ((s : ZMod N) + t).val) := by
    intro t
    rw [Pm_mul, smul_smul, ← Pm_mod π hN (s + t.val)]
    congr 1
    · rw [← pow_val_natCast hμ s, ← pow_val_add hμ]
      congr 2
      ring
    · congr 1
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_add_mod]
  simp only [key]
  exact Fintype.sum_equiv (Equiv.addLeft (s : ZMod N)) _ _ (fun t => rfl)

lemma Qm_mul_Pm {μ : ℂ} (hμ : μ ^ N = 1) (s : ℕ) :
    Qm π N μ * Pm π s = μ ^ s • Qm π N μ := by
  rw [← (Pm_commute_Qm s μ).eq, Pm_mul_Qm hN hμ]

lemma Qm_mul_Qm {μ ν : ℂ} (hμ : μ ^ N = 1) (hν : ν ^ N = 1) :
    Qm π N μ * Qm π N ν = if μ = ν then Qm π N ν else 0 := by
  have hμ0 := ne_zero_of_pow_eq_one hμ
  rw [Qm_mul]
  simp only [Pm_mul_Qm hN hν, smul_smul, ← Finset.sum_smul]
  have h1 : ∀ t : ZMod N, μ ^ (-t).val * ν ^ t.val = (μ⁻¹ * ν) ^ t.val := by
    intro t; rw [cpow_val_neg hμ, mul_pow]
  have h2 : (μ⁻¹ * ν) ^ N = 1 := by rw [mul_pow, inv_pow, hμ, hν, inv_one, one_mul]
  simp only [h1, sum_pow_val h2, inv_mul_eq_one₀ hμ0]
  split_ifs
  · rw [inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N), one_smul]
  · simp

lemma sum_Qm {ω : ℂ} (hω : IsPrimitiveRoot ω N) :
    ∑ s : ZMod N, Qm π N (ω ^ s.val) = 1 := by
  simp only [Qm, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h : ∀ t : ZMod N, ∑ s : ZMod N, (ω ^ s.val) ^ (-t).val =
      if t = 0 then (N : ℂ) else 0 := by
    intro t
    have e : ∀ s : ZMod N, (ω ^ s.val) ^ (-t).val = (ω ^ (-t).val) ^ s.val := by
      intro s; rw [← pow_mul, ← pow_mul, mul_comm]
    simp only [e]
    have hx : (ω ^ (-t).val) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one,
      one_pow]
    rw [sum_pow_val hx]
    congr 1
    rw [hω.pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (ZMod.val_lt _),
      ZMod.val_eq_zero, neg_eq_zero]
  simp only [h, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    ZMod.val_zero, Pm_zero, smul_smul]
  rw [inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N), one_smul]

lemma Jm_mul_Qm {μ : ℂ} (hμ : μ ^ N = 1) : Jm * Qm π N μ = if μ = 1 then Jm else 0 := by
  rw [mul_Qm]
  simp only [Jm_mul_Pm, ← Finset.sum_smul, sum_pow_neg_val hμ]
  split_ifs
  · rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N), one_smul]
  · simp

lemma Qm_mul_Jm {μ : ℂ} (hμ : μ ^ N = 1) : Qm π N μ * Jm = if μ = 1 then Jm else 0 := by
  rw [Qm_mul]
  simp only [Pm_mul_Jm, ← Finset.sum_smul, sum_pow_neg_val hμ]
  split_ifs
  · rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N), one_smul]
  · simp


omit hN in
lemma pow_pred_eq_inv {μ : ℂ} (hμ : μ ^ N = 1) : μ ^ (N - 1) = μ⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel NeZero.one_le, hμ]

/-- `Em μ` as a combination of the symmetric matrices `Pm t + Pm (-t)`. -/
lemma Em_eq {μ : ℂ} (hμ : μ ^ N = 1) :
    Em π N μ = (N : ℂ)⁻¹ • ∑ t : ZMod N, μ ^ (-t).val • (Pm π t.val + Pm π (-t).val) := by
  have hμ' : μ⁻¹ ^ N = 1 := by rw [inv_pow, hμ, inv_one]
  have h2 : ∑ t : ZMod N, μ⁻¹ ^ (-t).val • Pm π t.val =
      ∑ t : ZMod N, μ ^ (-t).val • Pm π (-t).val := by
    refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ (fun t => ?_)
    simp only [Equiv.neg_apply, neg_neg]
    rw [cpow_val_neg hμ' t, inv_inv]
  rw [Em, Qm, Qm, h2, ← smul_add, ← Finset.sum_add_distrib]
  simp only [smul_add]

lemma Pm_neg_val (t : ZMod N) : Pm π (-t).val = Pm π (N - 1) ^ t.val := by
  rw [Pm_pow, ← Pm_mod π hN ((N - 1) * t.val)]
  congr 1
  have : (((N - 1) * t.val : ℕ) : ZMod N) = -t := by
    rw [Nat.cast_mul, Nat.cast_sub NeZero.one_le, ZMod.natCast_self, ZMod.natCast_zmod_val]
    ring
  rw [← this, ZMod.val_natCast]

lemma Pm_one_mul_Pm_pred : Pm π 1 * Pm π (N - 1) = 1 := by
  rw [Pm_mul, show 1 + (N - 1) = N by have := NeZero.ne N; omega, ← Pm_mod π hN, Nat.mod_self,
    Pm_zero]

lemma Pm_pred_mul_Pm_one : Pm π (N - 1) * Pm π 1 = 1 := by
  rw [← (Pm_comm π 1 (N - 1)).eq, Pm_one_mul_Pm_pred hN]

omit hN in
/-- Chebyshev: `u^n + w^n` commutes with everything commuting with `u + w`, if `uw = wu = 1`. -/
lemma commute_pow_add_pow {R : Type*} [Ring R] {a u w : R} (huw : u * w = 1) (hwu : w * u = 1)
    (ha : Commute a (u + w)) (n : ℕ) : Commute a (u ^ n + w ^ n) := by
  have key : ∀ n : ℕ, Commute a (u ^ n + w ^ n) ∧ Commute a (u ^ (n + 1) + w ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, zero_add, pow_one]
      exact ⟨(Commute.one_right a).add_right (Commute.one_right a), ha⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : u * w ^ (n + 1) = w ^ n := by rw [pow_succ', ← mul_assoc, huw, one_mul]
      have e2 : w * u ^ (n + 1) = u ^ n := by rw [pow_succ', ← mul_assoc, hwu, one_mul]
      have e3 : u * u ^ (n + 1) = u ^ (n + 1 + 1) := (pow_succ' u (n + 1)).symm
      have e4 : w * w ^ (n + 1) = w ^ (n + 1 + 1) := (pow_succ' w (n + 1)).symm
      have h : u ^ (n + 1 + 1) + w ^ (n + 1 + 1) =
          (u + w) * (u ^ (n + 1) + w ^ (n + 1)) - (u ^ n + w ^ n) := by
        rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]
        abel
      rw [h]
      exact (ha.mul_right ih.2).sub_right ih.1
  exact (key n).1

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If `π` orients the excess graph, `X = Pm 1 + Pm (N - 1)`. -/
lemma exGraph_adjMatrix_eq (hπ : IsOrientation (exGraph G) π) :
    (exGraph G).adjMatrix ℂ = Pm π 1 + Pm π (N - 1) := by
  have hinv : π ^ (N - 1) = π⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, Nat.sub_add_cancel NeZero.one_le, hN]
  ext u v
  simp only [adjMatrix_apply, Matrix.add_apply, Pm_apply, pow_one, hinv]
  by_cases h1 : v = π u
  · subst h1
    have h2 : π u ≠ π⁻¹ u := hπ.apply_ne_inv u
    have h3 : (exGraph G).Adj u (π u) := (hπ.2.2 u (π u)).mpr (Or.inl rfl)
    rw [if_pos h3, if_pos rfl, if_neg h2, add_zero]
  · by_cases h2 : v = π⁻¹ u
    · subst h2
      have h3 : (exGraph G).Adj u (π⁻¹ u) :=
        (hπ.2.2 u _).mpr (Or.inr (by simp))
      rw [if_pos h3, if_neg h1, if_pos rfl, zero_add]
    · have h3 : ¬ (exGraph G).Adj u v := by
        rw [hπ.2.2]
        rintro (h | h)
        · exact h1 h
        · exact h2 (by rw [h]; simp)
      rw [if_neg h3, if_neg h1, if_neg h2, add_zero]

lemma X_mul_Qm (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) :
    (exGraph G).adjMatrix ℂ * Qm π N μ = (μ + μ⁻¹) • Qm π N μ := by
  rw [exGraph_adjMatrix_eq hN G hπ, add_mul, Pm_mul_Qm hN hμ, Pm_mul_Qm hN hμ, ← add_smul,
    pow_one, pow_pred_eq_inv hμ]

lemma Qm_mul_X (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) :
    Qm π N μ * (exGraph G).adjMatrix ℂ = (μ + μ⁻¹) • Qm π N μ := by
  rw [exGraph_adjMatrix_eq hN G hπ, mul_add, Qm_mul_Pm hN hμ, Qm_mul_Pm hN hμ, ← add_smul,
    pow_one, pow_pred_eq_inv hμ]

lemma commute_adj_Em (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) :
    Commute (G.adjMatrix ℂ) (Em π N μ) := by
  rw [Em_eq hN hμ]
  refine (Commute.sum_right _ _ _ fun t _ => ?_).smul_right _
  refine Commute.smul_right ?_ _
  rw [Pm_neg_val hN, show Pm π t.val = Pm π 1 ^ t.val by rw [Pm_pow, one_mul]]
  refine commute_pow_add_pow (Pm_one_mul_Pm_pred hN) (Pm_pred_mul_Pm_one hN) ?_ _
  rw [← exGraph_adjMatrix_eq hN G hπ]
  exact adjMatrix_mul_exGraph_comm G hG hreg

/-! ### Traces -/

lemma trace_Qm_mul_eq (μ : ℂ) (M : Matrix V V ℂ) :
    (Qm π N μ * M).trace =
      ∑ u, ∑ t : ZMod N, (N : ℂ)⁻¹ * (μ ^ (-t).val * M ((π ^ t.val) u) u) := by
  rw [Qm_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
  simp only [Matrix.trace_smul, trace_Pm_mul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Averaging along the `π`-orbit of `u`. -/
lemma avg_vertex {μ : ℂ} (hμ : μ ^ N = 1) (u : V) (h : V → ℂ) :
    ∑ t : ZMod N, (N : ℂ)⁻¹ * (μ ^ (-t).val * h ((π ^ t.val) u)) =
      if μ ^ cycLen π u = 1 then
        (cycLen π u : ℂ)⁻¹ * ∑ i ∈ range (cycLen π u), μ⁻¹ ^ i * h ((π ^ i) u)
      else 0 := by
  obtain ⟨K, hK⟩ := cycLen_dvd_of_pow_eq_one π hN u
  have hK0 : (K : ℂ) ≠ 0 := by
    have : K ≠ 0 := by rintro rfl; rw [mul_zero] at hK; exact NeZero.ne N hK
    exact_mod_cast this
  have hl0 : (cycLen π u : ℂ) ≠ 0 := by exact_mod_cast (cycLen_pos π u).ne'
  rw [← Finset.mul_sum]
  simp only [cpow_val_neg hμ]
  rw [show (∑ t : ZMod N, μ⁻¹ ^ t.val * h ((π ^ t.val) u)) =
      ∑ n ∈ range N, μ⁻¹ ^ n * h ((π ^ n) u) from sum_zmod_val (fun n => μ⁻¹ ^ n * h ((π ^ n) u))]
  rw [hK, sum_range_mul_block]
  have hper : ∀ q i : ℕ, (π ^ (cycLen π u * q + i)) u = (π ^ i) u := by
    intro q i
    rw [pow_add, Equiv.Perm.mul_apply, (pow_apply_eq_self_iff π _ _).mpr (by
      rw [cycLen_pow_apply]; exact Dvd.intro q rfl)]
  have e : ∀ q i : ℕ, μ⁻¹ ^ (cycLen π u * q + i) * h ((π ^ (cycLen π u * q + i)) u) =
      (μ⁻¹ ^ cycLen π u) ^ q * (μ⁻¹ ^ i * h ((π ^ i) u)) := by
    intro q i; rw [hper, pow_add, pow_mul]; ring
  simp only [e, ← Finset.mul_sum, ← Finset.sum_mul]
  have hx : (μ⁻¹ ^ cycLen π u) ^ K = 1 := by rw [← pow_mul, ← hK, inv_pow, hμ, inv_one]
  have hx1 : μ⁻¹ ^ cycLen π u = 1 ↔ μ ^ cycLen π u = 1 := by rw [inv_pow, inv_eq_one]
  split_ifs with hc
  · rw [hx1.mpr hc]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    field_simp
  · rw [geom_sum_eq (fun h' => hc (hx1.mp h')), hx]
    simp

lemma trace_Qm_mul' {μ : ℂ} (hμ : μ ^ N = 1) (M : Matrix V V ℂ) :
    (Qm π N μ * M).trace = ∑ u, if μ ^ cycLen π u = 1 then
      (cycLen π u : ℂ)⁻¹ * ∑ i ∈ range (cycLen π u), μ⁻¹ ^ i * M ((π ^ i) u) u else 0 := by
  rw [trace_Qm_mul_eq hN]
  exact Finset.sum_congr rfl fun u _ => avg_vertex hN hμ u (fun w => M w u)

end Perm

section Counts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (π : Equiv.Perm V)

/-- `c(μ) = #{Z : μ ^ ℓ(Z) = 1}`. -/
noncomputable def cmu (μ : ℂ) : ℕ := (univ.filter fun Z : Cyc π => μ ^ Z.len π = 1).card

/-- `σ(μ) = ∑_{Z : μ^ℓ(Z) = 1} ∑_{r ∈ S_Z} μ^r`. -/
noncomputable def sigmaMu (μ : ℂ) : ℂ :=
  ∑ Z : Cyc π, if μ ^ Z.len π = 1 then ∑ r ∈ rotSet G π Z.out, μ ^ r else 0

/-- `c_L = #{Z : L ∣ ℓ(Z)}`. -/
noncomputable def cL (L : ℕ) : ℕ := (univ.filter fun Z : Cyc π => L ∣ Z.len π).card

/-- The pairs `(Z, r)` with `L ∣ ℓ(Z)`, `r ∈ S_Z`. -/
noncomputable def rotPairs (L : ℕ) : Finset (Σ _ : Cyc π, ℕ) :=
  (univ.filter fun Z : Cyc π => L ∣ Z.len π).sigma fun Z => rotSet G π Z.out

/-- `ρ_L(j) = #{(Z, r) : L ∣ ℓ(Z), r ∈ S_Z, r ≡ j (mod L)}`. -/
noncomputable def rhoL (L : ℕ) (j : ZMod L) : ℕ :=
  ((rotPairs G π L).filter fun x => ((x.2 : ℕ) : ZMod L) = j).card

variable {G π}

lemma cmu_inv (μ : ℂ) : cmu π μ⁻¹ = cmu π μ := by
  unfold cmu
  congr 1
  refine Finset.filter_congr fun Z _ => ?_
  rw [inv_pow, inv_eq_one]

lemma sigmaMu_inv (μ : ℂ) : sigmaMu G π μ⁻¹ = sigmaMu G π μ := by
  unfold sigmaMu
  refine Finset.sum_congr rfl fun Z _ => ?_
  have hc : μ⁻¹ ^ Z.len π = 1 ↔ μ ^ Z.len π = 1 := by rw [inv_pow, inv_eq_one]
  by_cases h : μ ^ Z.len π = 1
  · rw [if_pos (hc.mpr h), if_pos h]
    refine Finset.sum_nbij' (fun r => Z.len π - r) (fun r => Z.len π - r) ?_ ?_ ?_ ?_ ?_
    · intro r hr; exact sub_mem_rotSet Z.out hr
    · intro r hr; exact sub_mem_rotSet Z.out hr
    · intro r hr
      have := ((mem_rotSet Z.out).mp hr).1
      simp only [Cyc.len] at this ⊢
      omega
    · intro r hr
      have := ((mem_rotSet Z.out).mp hr).1
      simp only [Cyc.len] at this ⊢
      omega
    · intro r hr
      have hle : r ≤ Z.len π := ((mem_rotSet Z.out).mp hr).1.le
      rw [inv_pow]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, Nat.sub_add_cancel hle, h]
  · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]

variable (N : ℕ) [NeZero N] (hN : π ^ N = 1)
include hN

lemma trace_Qm {μ : ℂ} (hμ : μ ^ N = 1) : (Qm π N μ).trace = cmu π μ := by
  have h1 : (Qm π N μ).trace = (Qm π N μ * 1).trace := by rw [mul_one]
  rw [h1, trace_Qm_mul' hN hμ]
  have h2 : ∀ u : V, (∑ i ∈ range (cycLen π u), μ⁻¹ ^ i * (1 : Matrix V V ℂ) ((π ^ i) u) u) = 1 := by
    intro u
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, pow_zero, Equiv.Perm.one_apply, Matrix.one_apply_eq, one_mul]
    · intro i hi hi0
      rw [Matrix.one_apply_ne, mul_zero]
      intro h
      exact hi0 (pow_apply_injOn π u (Finset.mem_range.mp hi) (cycLen_pos π u) (by simpa using h))
    · intro h
      exact absurd (Finset.mem_range.mpr (cycLen_pos π u)) h
  simp only [h2, mul_one]
  have hinv : ∀ u : V, cycLen π (π u) = cycLen π u := fun u => by
    simpa using cycLen_pow_apply π u 1
  rw [sum_eq_sum_cyc_of_invariant π
    (fun u => if μ ^ cycLen π u = 1 then (cycLen π u : ℂ)⁻¹ else 0) (fun u => by simp only [hinv])]
  rw [cmu, Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun Z _ => ?_
  have : (cycLen π Z.out : ℂ) ≠ 0 := by exact_mod_cast (cycLen_pos π Z.out).ne'
  simp only [Cyc.len]
  by_cases h : μ ^ cycLen π Z.out = 1 <;> simp [h, nsmul_eq_mul, mul_inv_cancel₀ this]

lemma trace_Qm_mul_adj (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) (hμ2 : μ ^ 2 ≠ 1) :
    (Qm π N μ * G.adjMatrix ℂ).trace = sigmaMu G π μ⁻¹ := by
  rw [trace_Qm_mul' hN hμ, sum_eq_sum_cyc π]
  unfold sigmaMu
  refine Finset.sum_congr rfl fun Z _ => ?_
  simp only [cycLen_pow_apply, Cyc.len]
  have hc : μ⁻¹ ^ cycLen π Z.out = 1 ↔ μ ^ cycLen π Z.out = 1 := by rw [inv_pow, inv_eq_one]
  by_cases h : μ ^ cycLen π Z.out = 1
  · simp only [h, if_true, hc.mpr h]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hp : ∀ i : ℕ, ∑ j ∈ range (cycLen π Z.out),
        μ⁻¹ ^ i * G.adjMatrix ℂ ((π ^ i) ((π ^ j) Z.out)) ((π ^ j) Z.out) =
          (pZ G π Z.out i : ℂ) * μ⁻¹ ^ i := by
      intro i
      rw [← Finset.mul_sum, mul_comm, pZ, Finset.natCast_card_filter]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have e1 : (π ^ (((j : ℕ) : ℤ) + ((i : ℕ) : ℤ))) Z.out = (π ^ i) ((π ^ j) Z.out) := by
        rw [← Nat.cast_add, zpow_natCast, add_comm, pow_add, Equiv.Perm.mul_apply]
      have e2 : (π ^ ((j : ℕ) : ℤ)) Z.out = (π ^ j) Z.out := by rw [zpow_natCast]
      rw [e1, e2, adjMatrix_apply]
      simp only [G.adj_comm ((π ^ i) ((π ^ j) Z.out))]
    simp only [hp]
    have hμ' : μ⁻¹ ^ cycLen π Z.out = 1 := hc.mpr h
    have hμ2' : μ⁻¹ ^ 2 ≠ 1 := by rw [inv_pow, Ne, inv_eq_one]; exact hμ2
    rw [harper51_a hG hreg hπ Z.out hμ' hμ2', ← mul_assoc, inv_mul_cancel₀ (by
      exact_mod_cast (cycLen_pos π Z.out).ne'), one_mul]
  · have h' : ¬ μ⁻¹ ^ cycLen π Z.out = 1 := fun h' => h (hc.mp h')
    simp only [h, h', if_false, Finset.sum_const_zero]

end Counts

/-! ### The idempotent `Em` and the `μ`-form of (5.4) -/

section MuForm

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {π : Equiv.Perm V}

lemma add_inv_eq_two_re {μ : ℂ} (h : ‖μ‖ = 1) : μ + μ⁻¹ = ((2 * μ.re : ℝ) : ℂ) := by
  have h1 : μ⁻¹ = (starRingEnd ℂ) μ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]
    simp
  rw [h1, Complex.add_conj]
  all_goals push_cast
  all_goals ring

section
variable {N : ℕ} [NeZero N] (hN : π ^ N = 1)
include hN

lemma Em_idem {μ : ℂ} (hμ : μ ^ N = 1) (hμ2 : μ ^ 2 ≠ 1) :
    Em π N μ * Em π N μ = Em π N μ := by
  have hμ0 := ne_zero_of_pow_eq_one hμ
  have hμ' : μ⁻¹ ^ N = 1 := by rw [inv_pow, hμ, inv_one]
  have hne : μ ≠ μ⁻¹ := by
    intro h
    apply hμ2
    rw [sq]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ hμ0
  rw [Em, add_mul, mul_add, mul_add, Qm_mul_Qm hN hμ hμ, Qm_mul_Qm hN hμ hμ', Qm_mul_Qm hN hμ' hμ,
    Qm_mul_Qm hN hμ' hμ']
  simp [hne, hne.symm]

lemma trace_Em_eq {μ : ℂ} (hμ : μ ^ N = 1) : (Em π N μ).trace = 2 * cmu π μ := by
  have hμ' : μ⁻¹ ^ N = 1 := by rw [inv_pow, hμ, inv_one]
  rw [Em, Matrix.trace_add, trace_Qm N hN hμ, trace_Qm N hN hμ', cmu_inv]
  ring

lemma trace_adj_Em (hG : GirthFive G) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) (hμ2 : μ ^ 2 ≠ 1) :
    (G.adjMatrix ℂ * Em π N μ).trace = 2 * sigmaMu G π μ := by
  have hμ' : μ⁻¹ ^ N = 1 := by rw [inv_pow, hμ, inv_one]
  have hμ2' : μ⁻¹ ^ 2 ≠ 1 := by rw [inv_pow, Ne, inv_eq_one]; exact hμ2
  rw [Matrix.trace_mul_comm, Em, add_mul, Matrix.trace_add, trace_Qm_mul_adj N hN hG hreg hπ hμ hμ2,
    trace_Qm_mul_adj N hN hG hreg hπ hμ' hμ2', inv_inv, sigmaMu_inv]
  ring

lemma Jm_mul_Em {μ : ℂ} (hμ : μ ^ N = 1) (hμ2 : μ ^ 2 ≠ 1) :
    (Jm : Matrix V V ℂ) * Em π N μ = 0 := by
  have hμ' : μ⁻¹ ^ N = 1 := by rw [inv_pow, hμ, inv_one]
  have h1 : μ ≠ 1 := by rintro rfl; exact hμ2 (one_pow 2)
  have h2 : μ⁻¹ ≠ 1 := by rw [Ne, inv_eq_one]; exact h1
  rw [Em, mul_add, Jm_mul_Qm hN hμ, Jm_mul_Qm hN hμ', if_neg h1, if_neg h2, add_zero]

lemma X_mul_Em (hπ : IsOrientation (exGraph G) π) {μ : ℂ} (hμ : μ ^ N = 1) :
    (exGraph G).adjMatrix ℂ * Em π N μ = (μ + μ⁻¹) • Em π N μ := by
  have hμ' : μ⁻¹ ^ N = 1 := by rw [inv_pow, hμ, inv_one]
  rw [Em, mul_add, X_mul_Qm hN G hπ hμ, X_mul_Qm hN G hπ hμ', inv_inv, smul_add, add_comm μ⁻¹ μ]

end

/-- **(5.4), `μ`-form.** For a root of unity `μ` with `μ² ≠ 1`, there is an integer `D` with
`|D| ≤ 2 c(μ)` and `D √(m - 8 Re μ) = 2 c(μ) + 4 σ(μ)` (`m = 4k - 3`). -/
theorem trace_Em (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) {μ : ℂ} {L : ℕ} (hL : 0 < L) (hμL : μ ^ L = 1)
    (hμ2 : μ ^ 2 ≠ 1) :
    ∃ D : ℤ, |D| ≤ 2 * cmu π μ ∧
      (D : ℂ) * (Real.sqrt (4 * k - 3 - 8 * μ.re) : ℂ) = 2 * cmu π μ + 4 * sigmaMu G π μ := by
  set N := L * orderOf π with hNdef
  haveI : NeZero N := ⟨by have := orderOf_pos π; positivity⟩
  have hN : π ^ N = 1 := by rw [hNdef, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hμN : μ ^ N = 1 := by rw [hNdef, pow_mul, hμL, one_pow]
  have hnorm : ‖μ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hμL hL.ne'
  have hre : μ.re ≤ 1 := by
    have := Complex.re_le_norm μ
    rwa [hnorm] at this
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (4 * k - 3 - 8 * μ.re : ℝ) := by linarith
  have hθ := add_inv_eq_two_re hnorm
  have hrel : G.adjMatrix ℂ * G.adjMatrix ℂ * Em π N μ + G.adjMatrix ℂ * Em π N μ =
      ((k : ℂ) - 1 - (μ + μ⁻¹)) • Em π N μ := by
    have h := congrArg (· * Em π N μ) (adjMatrix_sq_add_adjMatrix G hG hreg (α := ℂ))
    rw [show (Matrix.of fun _ _ => (1 : ℂ) : Matrix V V ℂ) = Jm from rfl, sub_mul, add_mul,
      sub_mul, Matrix.smul_mul, one_mul, Jm_mul_Em hN hμN hμ2, X_mul_Em hN hπ hμN] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    module
  obtain ⟨D, e, htE, hDe, htr⟩ := core_trace (G.adjMatrix ℂ) (Em π N μ) (Em_idem hN hμN hμ2)
    (commute_adj_Em hN G hG hreg hπ hμN).eq _ hrel (Real.sqrt (4 * k - 3 - 8 * μ.re))
    (Real.sqrt_pos.mpr hpos) (by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le, hθ]
      push_cast
      ring)
  have he : e = 2 * cmu π μ := by
    have := htE.symm.trans (trace_Em_eq hN hμN)
    exact_mod_cast this
  refine ⟨D, by rw [he] at hDe; exact_mod_cast hDe, ?_⟩
  rw [← htr, add_mul, Matrix.smul_mul, one_mul, Matrix.trace_add, Matrix.trace_smul,
    trace_adj_Em hN hG hreg hπ hμN hμ2, trace_Em_eq hN hμN, smul_eq_mul]
  ring

end MuForm

/-! ### Harper's (5.4) -/

section Harper54

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {π : Equiv.Perm V}

lemma psi_isPrimitiveRoot {L : ℕ} [NeZero L] (a : (ZMod L)ˣ) :
    IsPrimitiveRoot (psi L (a : ZMod L)) L :=
  zeta_isPrimitiveRoot.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)

lemma cmu_psi {L : ℕ} [NeZero L] (a : (ZMod L)ˣ) : cmu π (psi L (a : ZMod L)) = cL π L := by
  unfold cmu cL
  congr 1
  refine Finset.filter_congr fun Z _ => ?_
  exact (psi_isPrimitiveRoot a).pow_eq_one_iff_dvd _

lemma sigmaMu_psi {L : ℕ} [NeZero L] (a : (ZMod L)ˣ) :
    sigmaMu G π (psi L (a : ZMod L)) =
      ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ ((a : ZMod L).val * j.val) := by
  have hprim := psi_isPrimitiveRoot a
  unfold sigmaMu
  simp only [hprim.pow_eq_one_iff_dvd]
  rw [← Finset.sum_filter]
  rw [show (∑ Z ∈ univ.filter (fun Z : Cyc π => L ∣ Z.len π), ∑ r ∈ rotSet G π Z.out,
      psi L (a : ZMod L) ^ r) = ∑ x ∈ rotPairs G π L, psi L (a : ZMod L) ^ x.2 from
    (Finset.sum_sigma (univ.filter fun Z : Cyc π => L ∣ Z.len π) (fun Z => rotSet G π Z.out)
      (fun x => psi L (a : ZMod L) ^ x.2)).symm]
  rw [← Finset.sum_fiberwise _ (fun x : (Σ _ : Cyc π, ℕ) => ((x.2 : ℕ) : ZMod L))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : ∀ x ∈ (rotPairs G π L).filter (fun x => ((x.2 : ℕ) : ZMod L) = j),
      psi L (a : ZMod L) ^ x.2 = zeta L ^ ((a : ZMod L).val * j.val) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [← hx.2, ZMod.val_natCast, pow_mul, ← psi,
      pow_mod_eq_of_pow_eq_one (psi_pow_p (a : ZMod L))]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, rhoL]

lemma natCast_len_eq_zero {L : ℕ} {Z : Cyc π} (h : L ∣ Z.len π) : ((Z.len π : ℕ) : ZMod L) = 0 := by
  obtain ⟨c, hc⟩ := h
  rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- `ρ_L(-j) = ρ_L(j)`. -/
theorem rhoL_neg (L : ℕ) (j : ZMod L) : rhoL G π L (-j) = rhoL G π L j := by
  unfold rhoL rotPairs
  refine Finset.card_nbij' (fun x => ⟨x.1, x.1.len π - x.2⟩) (fun x => ⟨x.1, x.1.len π - x.2⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨Z, r⟩ hx
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hx ⊢
    obtain ⟨⟨hL, hr⟩, hj⟩ := hx
    refine ⟨⟨hL, sub_mem_rotSet Z.out hr⟩, ?_⟩
    have hle : r ≤ Z.len π := ((mem_rotSet Z.out).mp hr).1.le
    rw [Nat.cast_sub hle, hj, natCast_len_eq_zero hL]
    ring
  · rintro ⟨Z, r⟩ hx
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hx ⊢
    obtain ⟨⟨hL, hr⟩, hj⟩ := hx
    refine ⟨⟨hL, sub_mem_rotSet Z.out hr⟩, ?_⟩
    have hle : r ≤ Z.len π := ((mem_rotSet Z.out).mp hr).1.le
    rw [Nat.cast_sub hle, hj, natCast_len_eq_zero hL]
    ring
  · rintro ⟨Z, r⟩ hx
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hx
    have hle : r < Z.len π := ((mem_rotSet Z.out).mp hx.1.2).1
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    omega
  · rintro ⟨Z, r⟩ hx
    simp only [Finset.coe_filter, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hx
    have hle : r < Z.len π := ((mem_rotSet Z.out).mp hx.1.2).1
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
    omega

/-- `∑_j ρ_L(j) ≤ 2 c_L` (from `|S_Z| ≤ 2`). -/
theorem sum_rhoL_le (hG : GirthFive G) (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L] :
    ∑ j : ZMod L, rhoL G π L j ≤ 2 * cL π L := by
  have h1 : ∑ j : ZMod L, rhoL G π L j = (rotPairs G π L).card := by
    unfold rhoL
    exact (Finset.card_eq_sum_card_fiberwise
      (f := fun x : (Σ _ : Cyc π, ℕ) => ((x.2 : ℕ) : ZMod L))
      (fun x _ => Finset.mem_univ _)).symm
  rw [h1, rotPairs, Finset.card_sigma, cL]
  calc ∑ Z ∈ univ.filter (fun Z : Cyc π => L ∣ Z.len π), (rotSet G π Z.out).card
      ≤ ∑ Z ∈ univ.filter (fun Z : Cyc π => L ∣ Z.len π), 2 :=
        Finset.sum_le_sum fun Z _ => (harper51_b Z.out hG hπ).2.2.2.2
    _ = 2 * (univ.filter fun Z : Cyc π => L ∣ Z.len π).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Harper (5.4).** For `L ≥ 3` and `a ∈ (ZMod L)ˣ`, with `θ = 2 cos(2πa/L)` and `m = 4k - 3`,
there is an integer `D` with `|D| ≤ 2 c_L` and
`D √(m - 4θ) = 2 c_L + 4 ∑_j ρ_L(j) ζ_L^{aj}`. -/
theorem harper54 (hG : GirthFive G) {k : ℕ} (hk : 3 ≤ k) (hreg : G.IsRegularOfDegree k)
    (hπ : IsOrientation (exGraph G) π) (L : ℕ) [NeZero L] (hL : 3 ≤ L) (a : (ZMod L)ˣ) :
    ∃ D : ℤ, |D| ≤ 2 * cL π L ∧
      (D : ℂ) * (Real.sqrt (4 * k - 3 - 4 * theta L a) : ℂ) =
        2 * cL π L + 4 * ∑ j : ZMod L, (rhoL G π L j : ℂ) * zeta L ^ ((a : ZMod L).val * j.val) := by
  have hprim := psi_isPrimitiveRoot a
  have hμ2 : psi L (a : ZMod L) ^ 2 ≠ 1 := by
    rw [Ne, hprim.pow_eq_one_iff_dvd]
    intro h
    have := Nat.le_of_dvd two_pos h
    omega
  obtain ⟨D, hD, hDeq⟩ := trace_Em hG hk hreg hπ (by omega : 0 < L) hprim.pow_eq_one hμ2
  have hre : 8 * (psi L (a : ZMod L)).re = 4 * theta L a := by
    rw [psi_eq_exp, Complex.exp_ofReal_mul_I_re, theta]
    ring
  refine ⟨D, by rwa [cmu_psi] at hD, ?_⟩
  rw [← cmu_psi a, ← sigmaMu_psi a, ← hre]
  exact hDeq

end Harper54

end EvenExcess2

#print axioms EvenExcess2.harper54
#print axioms EvenExcess2.harper51_a
#print axioms EvenExcess2.harper51_b
#print axioms EvenExcess2.rhoL_neg
#print axioms EvenExcess2.sum_rhoL_le
