# EvenExcess2 — Lean 4 formalization

Accompanies: Choigyungbin, *Girth-five regular graphs of excess two do not exist in even degree*
(2026), doi:10.5281/zenodo.25570861 (paper: `even_excess2.pdf`).

**Theorem.** For every even k ≥ 6 there is no k-regular graph of girth at least 5 on k² + 3 vertices
(i.e. no (k,5)-graph of excess 2).

```lean
theorem EvenExcess2.no_excess_two_girth_five_even
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 6 ≤ k) (hev : Even k) (hreg : G.IsRegularOfDegree k)
    (hcard : Fintype.card V = k ^ 2 + 3) (hg : 5 ≤ G.egirth) : False
```

The statement uses only Mathlib definitions:
`SimpleGraph.IsRegularOfDegree` (every vertex has degree k), `Fintype.card`,
and `SimpleGraph.egirth` (infimum of lengths of cycles, as an extended natural).

```
'EvenExcess2.no_excess_two_girth_five_even' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry`, no `native_decide`, no custom axioms. Finite computations (Theorem C certificates,
p = 13, p = 7) are checked by the Lean kernel (`decide +kernel`).

## Versions
- Lean `leanprover/lean4:v4.38.0-rc2` (see `lean-toolchain`)
- Mathlib commit `788cec44311d33059c33a64c5c1f032cd6768c64` (see `lakefile.toml`, `lake-manifest.json`)

## Build / check
```
lake exe cache get        # prebuilt Mathlib (about 9,200 files)
lake build                # builds EvenExcess2 and prints the axiom check of the main theorem
```
Checked on a fresh copy (Windows 11, 32 GB RAM): `lake build` compiled every module and printed the axiom check above.  `lake build` compiles several modules in
parallel, and each loads all of Mathlib; with less memory it can stop with
"failed to allocate ... bytes".  That is a memory error, not a proof error: build the modules one
at a time (`lake build EvenExcess2.Graph.Cycles`, …, `lake build EvenExcess2.Main`, in the order
of `scripts/rebuild_all.py`) or simply run `lake build` again, which resumes.
Alternatively: `lake env lean EvenExcess2/Main.lean`.

## Structure (≈ 7,200 lines)
| Part | Files |
|---|---|
| Graph basics: girth 5, excess graph X is 2-regular, A² + A − (k−1)I = J − X, AX = XA, orientation | `Graph/Basic, Matrix, Orient, Rotation` |
| Harper's Lemma 5.1 (rotation classes), identity (5.4), conjugate invariance of D, Prop 3.6 (even k) | `Graph/Cycles, Harper51, Trace, Conj, Prop36` |
| Harper §6 lemmas 6.1–6.4 (abstract form) | `Sec6` |
| Theorem D (new): sign-pattern / unit-norm argument, p ≥ 461 | `Fourier, ThmD` |
| Algebraic bridge: graph data ⇒ split, unit norm bounds, 2-adic form | `NT/Bridge, NT/BridgeL` |
| Theorem C: 11 ≤ p ≤ 457, p ≠ 13 (kernel-checked certificates) | `ThmCKernel, ThmCData/*, ThmC` |
| p = 13 (2-adic, F₂ computation), p = 7 | `P13, P7` |
| Smooth orders: 2^a·3^b, 2-adic for 2^a·5, 2^a·15; 25 | `Smooth, NT/TwoAdic, NT/TwentyFive` |
| Assembly | `Assembly/Split, Assembly/Primes, Main` |

Certificate generators: `scripts/` (`gen_thmc.py`, `p7_certs.py`, `p13_sim.py`); full rebuild check: `scripts/rebuild_all.py`.

## Credits and AI disclosure
The framework (excess graph, rotation classes, identity (5.4), Lemmas 6.1–6.4, odd k) is due to
E. M. Harper (Zenodo 25405325); here all of it is re-proved in Lean, not assumed.
The even-k argument (Theorem D and the even-k chain) and this formalization were produced with
AI assistance (Anthropic Claude); every step is machine-checked by Lean.
