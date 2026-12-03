# Exact Enumeration of Generalised Tilting Modules over Homogeneous Linear Nakayama Algebras (MathOverflow 280307)

Self-contained, universe-polymorphic Lean 4 formalization and companion 20-page AMS paper resolving [MathOverflow question 280307](https://mathoverflow.net/questions/280307) (*"Number of generalised tilting modules"*, posed by `Mare` on September 4, 2017).

## Main Results

For an arbitrary field `K : Type u` and integers `2 <= l <= n`, let `A_n(K)` be the `K`-algebra of `n x n` upper triangular matrices over `K`, `J = Ring.jacobson A_n(K)` its Jacobson radical, and `B_{n, l}(K) = A_n(K) / J^l` the homogeneous linear Nakayama algebra of left global dimension `g`. Let `b_{n, l}` (`Mathoverflow280307.b K n l`) be the number of isomorphism classes of basic finitely generated left `B_{n, l}(K)`-modules `M` with `n` pairwise non-isomorphic indecomposable direct summands and `Ext^i_{B_{n, l}(K)}(M, M) = 0` for all `1 <= i <= g`.

Writing `q = n / l >= 1`, `r = n % l`, and `R_p(m, k) = m * C(p k + m, k) / (p k + m)` (`R_p(m, 0) = 1`), we prove in [`Mathoverflow280307.lean`](Mathoverflow280307.lean) (9,144 lines, 17 selective Mathlib imports, zero `sorry`, zero custom axioms, zero computational reflection):

| Result | Lean 4 declaration (`Mathoverflow280307.*`) | Line |
|---|---|---:|
| Exact left global dimension `g_{n, l}` | `globalDim_nakayamaAlgebra` | `#L3021` |
| Finiteness and graded noncrossing tree bijection | `b_eq_card_gradedNoncrossingTrees` | `#L4456` |
| Cross-universe field independence `b K n l = b L n l` | `b_field_independent` | `#L4467` |
| Equivalence with basic Miyashita tilting modules | `isGeneralisedTilting_iff_isMiyashitaTilting` | `#L5550` |
| Fuss-Catalan equation `F_p(Z) = 1 + Z F_p(Z)^p` | `fussCatalanSeries_eq` | `#L6841` |
| Bivariate GF `(Y - X F_{2q+2}(X) F_{2q}(Y)) G_q = F_{2q}(Y) - F_{2q+2}(X)` | `generatingFunction_identity` | `#L7636` |
| Universal Raney closed formula for `b_{n, l}` | `mathoverflow_280307` | `#L8128` |
| Quasi-polynomiality of period `l`, degree `l - 1`, leading term `(2n)^{l-1} / l!` | `b_quasiPolynomial` | `#L8249` |
| Four single-binomial Fuss-Catalan families (`r in {0, 1, l - 2, l - 1}`) | `b_fussCatalan_families` | `#L8327` |
| Hereditary diagonal `b_{n, n} = C_n` (OEIS A000108) | `b_diag_catalan` | `#L8544` |
| Radical-square-zero row `b_{n, 2} = n` | `b_two` | `#L8562` |
| Row `l = 3`: `b_{n, 3} = floor(n(2n - 1) / 3)` (OEIS A320259) | `b_three` | `#L8591` |
| Existence of the OEIS A022941 complementary sequence | `exists_isA022941` | `#L8641` |
| Refutation of A022941 conjecture (`b_{n, 3} = a(n)` for `3 <= n <= 10`, `77 != 76` at `n = 11`) | `b_three_a022941` | `#L8752` |
| Row `l = 4`: three-branch closed formula modulo `4` | `b_four` | `#L8843` |
| Proof of A071724 conjecture: `b_{n, n-1} = 3 C(2n - 2, n - 2) / (n + 1) = C_n - C_{n-1}` | `b_sub_one` | `#L8970` |
| Second subdiagonal `b_{n, n-2} = 2(n-3)(17n^2 - 48n + 40) C(2n-6, n-3) / ((n-2)(n-1)n(n+1))` | `b_sub_two` | `#L9018` |

## Repository Structure

- `Mathoverflow280307.lean` -- complete self-contained Lean 4 proof (9,144 lines).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- pure-Mathlib challenge specification (226 lines) and comparator configuration verifying all 17 exported theorems against `[propext, Classical.choice, Quot.sound]`.
- `paper/mathoverflow_280307.tex`, `paper/mathoverflow_280307.pdf` -- self-contained 20-page AMS paper.
- `formalization.yaml` -- schema v0.4 formalization metadata and theorem alignment.

## Building and Verification

Requires Lean `v4.35.0-rc2` (matching Mathlib `v4.35.0-rc2`):

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```

## Authors and License

- **Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
- **License:** Apache-2.0 (see [`LICENSE`](LICENSE))
