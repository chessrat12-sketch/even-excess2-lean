# Girth-five regular graphs of excess two do not exist in even degree k ≥ 6

[![Lean proof check](https://github.com/chessrat12-sketch/even-excess2-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/chessrat12-sketch/even-excess2-lean/actions/workflows/lean.yml?query=branch%3Amain)

**Theorem.** For every even k ≥ 6 there is no k-regular graph of girth at least 5 on k² + 3 vertices.

Combined with Harper's theorem for odd degree (doi:10.5281/zenodo.25405325, not yet peer reviewed),
regular graphs of girth 5 and excess 2 exist only for k ∈ {2, 3, 4}. Consequently n(k,5) ≥ k² + 4
for every even k ≥ 6.

- Paper: [`even_excess2.pdf`](even_excess2.pdf) (LaTeX source: `even_excess2.tex`)
- Zenodo record (archived copy of release v1.0.2): https://doi.org/10.5281/zenodo.25570861
- Author: Choi Gyungbin, independent researcher, ORCID [0009-0001-8808-0492](https://orcid.org/0009-0001-8808-0492)

## Lean 4 formalization (`lean/`)
The complete proof, including all results used from Harper's framework, is formalized in Lean 4
(v4.38.0-rc2) with Mathlib (commit 788cec44). The main theorem
`EvenExcess2.no_excess_two_girth_five_even` depends only on `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry` and no `native_decide`.

```
cd lean
lake exe cache get
lake build        # prints the axiom check at the end
```
A fresh copy was built this way (Windows 11, 32 GB RAM). See `lean/README.md` for details and for
a one-module-at-a-time build if memory is short. File checksums: `SHA256SUMS.txt`.

## Disclosure
The new arguments and the formalization were developed with the assistance of an AI system
(Anthropic's Claude). The author directed the work and takes responsibility for it.

## License
Paper (`even_excess2.pdf`, `even_excess2.tex`): CC BY 4.0. Code (`lean/`): Apache-2.0.
