<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers, Lean 4 and nanoda. Statements compared with Comparator.**

Complete formalization for version 2: all 23 introductory results (Theorems 1.1–1.21 and Corollaries 1.9, 1.22, 1.23, including the stronger form of Theorem 1.1) together with three later graph-allocation theorems (Theorems 25.4, 27.2, 28.2) are proved in 35 statements using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked all 35 proved declarations without custom axioms. | Passed |
| nanoda | An independent checker accepted the exported proof terms for all 35 declarations. | Passed |
| Comparator | The 35 proved theorems match the stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_facet_directions/
<!-- LIVE-LINKS-END -->

# Every d-Dimensional Polytope with at Most d+2 Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions).

Lean proves all 23 introductory results of version 2 (Theorems 1.1–1.21 and Corollaries 1.9, 1.22, 1.23, including the stronger form of Theorem 1.1) plus three main structural theorems from the graph-allocation sections (Theorems 25.4, 27.2, 28.2) in 35 statements (35 direct, 0 conditional) using only Lean's three standard axioms. No step of the paper's own argument is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used.

## What is proved in Lean

| Statement | Conclusion in Lean | Assumptions |
| --- | --- | --- |
| Theorem 1.1 (`theorem_1_1`) | `I(K) ≤ 2^d`, with equality iff `K` is a parallelotope. | Real polytope `K` of affine dimension `d ≥ 1` in a finite-dimensional real normed space with at most `d + 2` facet directions. |
| Section 1, stronger Theorem 1.1 (`theorem_1_1_stronger`) | Omitting any cube corner maximizing excess beyond `[0, 1]` over remaining heights leaves `2^d - 1` strictly inward vectors in `vectorSpan ℝ K` illuminating `K`. | Non-parallelotope real `d`-polytope (`d ≥ 1`) with at most `d + 2` facet directions, normalized facet-direction heights, max-determinant coordinates, and a maximizing `(v₀, j₀)`. |
| Theorem 1.2 (`theorem_1_2`) | `dim K = m - g + 1` and `I(K) ≤ 2^(m - g + 1)`, with equality iff `K` is a parallelotope. | Common-value section of `[0, 1]^m` on `g ≥ 1` nonempty disjoint blocks with positive weights and every coordinate attaining both `0` and `1`. |
| Theorem 1.3 (`theorem_1_3`, `theorem_1_3_products`) | `I(K) = b + ν` with `b + ν` pairwise antipodal vertices; illumination numbers multiply in finite Cartesian products of admissible hyperplane sections and unit segments (`I(point) = 1`). | Single hyperplane section `∑ a_i x_i = c` of `[0, 1]^m` (`m ≥ 2`, `a_i > 0`, full coordinate range), and finite products with unit segments. |
| Theorem 1.4 (`theorem_1_4_local`, `theorem_1_4_global`, `theorem_1_4_uniform_count`) | Local simplicity splits `K` affinely into unit segments and Theorem 1.3 sections (`I(K) ≤ 2^d`, equality iff parallelotope); global simplicity makes section factors uniform `∑ x_i = k + θ` with `I = min(C(m, k), C(m, k + 1))`. | Three-level real `d`-polytope (`d ≥ 1`) whose every facet has a distinct parallel mate, with a locally simple vertex (or all vertices simple). |
| Theorem 1.5 (`theorem_1_5`) | `K = [0, 1]^d ∩ T⁻¹(Y)` is a `d`-dimensional convex body with `I(K) ≤ 2^d`, equality iff `Y = Q`, and `2^d - 1` open-orthant lights when `Y ≠ Q`. | Disjoint block-sum map `T` with normalized positive weights and compact convex `Y ⊆ Q = T([0, 1]^d)` containing a translate of `[0, 1]^g`. |
| Theorem 1.6 (`theorem_1_6`) | `2^d` inward lights illuminate `K` (`I(K) ≤ 2^d`), with equality iff `K` is an axis-parallel box; omitting any nonempty face `H` disjoint from `K` with `c ± a_i/2 ∈ A(C)` on fixed coordinates saves `2^(dim H)` lights (automatic when `c = 0` or `Y ⊆ A(C)`). | Surjective `A : ℝ^d → ℝ^r` (`1 ≤ r ≤ d`), compact convex `Y` with nonempty interior, `c ∈ A(int C)`, and basis-box containment `c + Z_B ⊆ Y`. |
| Theorem 1.7 (`theorem_1_7_exact`, `theorem_1_7_sharp`) | Under `c + 2 Z_B ⊆ Y`, `I(K) = τ(K)` (with `I(K) < 2^d` when `K ≠ C`); for every `1 ≤ λ < 2` and `r ≥ 1`, centered examples with `λ Z_B ⊆ Y` have `I(K) = 3^r` and `τ(K) = 2^r`. | Surjective `A : ℝ^d → ℝ^r` with doubled basis boxes (exact count); `1 ≤ λ < 2` and `r ≥ 1` (sharpness). |
| Theorem 1.8 (`theorem_1_8_bounds`, `theorem_1_8_sharp`) | In rank 1, `I(K) ≤ (d + 1) τ(K)` in general and `I(K) ≤ (1 + d/(d + 2)) τ(K)` when `c = 0` or `Y ⊆ A(C)`; for every `1 ≤ λ < 2`, both bounds are attained (every `d ≥ 1` / every even `2m` with ratio `2 - 1/(m + 1)`), and `r`-fold block-diagonal products attain `(2 - 1/(m + 1))^r` (tending to `2^r` as `m → ∞`). | Rank-one carrier body under `c + Z_B ⊆ Y` (bounds); `1 ≤ λ < 2` (sharpness and products). |
| Corollary 1.9 (`corollary_1_9_count`, `corollary_1_9_products`) | For `r ≤ 2` under `c + 2 Z_B ⊆ Y`, `I(K) = N + ν_edge` (`ν_edge = 0` for `r = 1`) with `N + ν_edge` pairwise antipodal points; illumination numbers multiply in finite Cartesian products of such bodies. | Doubled basis-box carrier body of rank `r ≤ 2`. |
| Theorem 1.10 (`theorem_1_10`) | Simultaneous omission of any missing-corner set `S` satisfying the neighbor-free face and shifted basis-box conditions saves $\lvert S\rvert$ inward lights; under `c ± a_i ∈ Y` for all `i`, any Hamming-distance-`≥ 2` subset `S` of missing corners may be omitted, and choosing the larger parity class saves at least $\lceil \lvert Z\rvert/2\rceil$ lights. | Carrier body under `c + Z_B ⊆ Y` (plus `c ± a_i ∈ Y` for the second part). |
| Theorem 1.11 (`theorem_1_11`) | Exists `η > 0` such that `I(K) ≤ 2^d` with equality iff `K = [0, 1]^d` (and omitting any corner maximizing `max_i dist(f_i(v), [0, 1])` saves a light when `K ≠ [0, 1]^d`) whenever $`\lvert a_{ij}\rvert \le 2/3 + \eta`$, or $`\lvert a_{ij}\rvert < 1`$ with $`\lvert a_{ij}\rvert + \lvert a_{ik}\rvert \le 1`$ for `j ≠ k`. | Normalized three-slab cube body `K`. |
| Theorem 1.12 (`theorem_1_12`) | `2^d` inward lights illuminate `K` (`I(K) ≤ 2^d`). | Normalized three-slab cube body with `0 < M_i < 1`, $`\lvert a_{ij}\rvert \le M_i`$, and either `M_i ≤ 8/11` for all `i`, or `R_0 + R_1 + R_2 + min R_i > 6 - (min R_i - 1)/20` (`R_i = M_i⁻¹`). |
| Theorem 1.13 (`theorem_1_13`) | `I(K) ≤ 2^(d'+1) - ⌈h/6 + f_0/8⌉` with equality `I(K) = 2^(d'+1)` iff `K` is a parallelotope when `c_j ≤ min s_i`; `I(K) ≤ 2^(d'+1) - ⌈(h + f_0)/3⌉` when `c_j < min s_i`. | Normalized four-moving-interval polytope `K` in `ℝ^(d'+1)`. |
| Theorem 1.14 (`theorem_1_14`) | `I(K) ≤ 2^(d'+1)` with equality iff `K` is a parallelotope, and `I(K) + (h + f_0) ≤ 2^(d'+1)`. | Normalized `m`-moving-interval polytope (`m ≥ 4`) with `θ > 0` satisfying the weighted spread criterion (1.4) and spread bound (1.5) on independent slope-difference column sets of size `≤ m - 2`. |
| Theorem 1.15 (`theorem_1_15`) | `I(K) ≤ 2^(d'+1)` with equality iff `K` is a parallelotope. | Normalized `m`-moving-interval polytope (`m ≥ 5`, `min s_i = 1`) satisfying the individual and independent-column spread-sum bounds. |
| Theorem 1.16 (`theorem_1_16_round_stmt`, `theorem_1_16_sharp_stmt`) | Under `W ≤ 1`, every `p ∈ [0, 1]^d` rounds to a corner `b` of `F(p)` with `M(b - p) ≤ 1` entrywise (strict if `W < 1`); for prescribed column `ℓ₁`-bounds `Λ_j ≥ 0`, universal weak rounding holds iff every `≤ min(d, m - 1)` weights `w(Λ_j)` sum to `≤ 1`. | `d ≥ 1`, `m ≥ 1`, real matrix `M ∈ ℝ^(m × d)` (or bounds `Λ_j ≥ 0`). |
| Theorem 1.17 (`theorem_1_17_general`, `theorem_1_17_explicit`) | `2^d` inward lights illuminate `K` (`I(K) ≤ 2^d`) under per-row witnesses with `W ≤ 1`; explicit column-sum bounds `(1 + 1/√ν)^2 / max(2, m - 1)` (general) and `(1 + 1/√ν)^2 / 2` (with central point `z ∈ K` satisfying `f_i(z) = 1/2`), `ν = min(d, m - 1)`. | Normalized `m`-slab cube body (`m ≥ 1` / `m ≥ 2`). |
| Theorem 1.18 (`theorem_1_18`) | `2^d` inward lights illuminate `K` (`I(K) ≤ 2^d`). | Normalized three-slab cube body with `v ≥ w ≥ 0`, `v + w/4 ≤ √(2v)`, two-largest column sum `≤ v` on all columns and `≤ w` on all but at most one column. |
| Theorem 1.19 (`theorem_1_19`) | Any Hamming-distance-`≥ 3` missing-corner subset `S` may be omitted, saving $\lvert S\rvert$ lights (giving $`I(K) + \lceil \lvert Z\rvert / 2^{\lceil\log_2(d+1)\rceil}\rceil \le 2^d`$ and equality `I(K) = 2^d` iff `K = [0, 1]^d`); with a common witness and the strict condition (b), any Hamming-distance-`≥ 2` subset `S` may be omitted, and choosing the larger parity class saves at least $\lceil \lvert Z\rvert/2\rceil$ lights. | Normalized `m`-slab cube body with per-row witnesses under (a) `colSumAbs ≤ 1` or (b) `W < 1 ∧ colTwoLargest + W_j < 1`. |
| Theorem 1.20 (`theorem_1_20`) | Reserve-face inward illumination; for `1 ≤ r ≤ d` under the `r`-column bound, `τ(K) ≤ I(K) ≤ τ_{<r}(K) + ⌊(2^d - τ_{<r}(K))/(r+1)⌋`; exact `I(K) = τ(K)` if every independent column set has absolute row sums `≤ 1`, or every independent set `S` of size `≤ rank(M)` satisfies `∑_{j ∈ S} Λ_j ≤ 1`. | Normalized `m`-slab cube body with common witness at thresholds `t_i ∈ (0, 1/2]`. |
| Theorem 1.21 (`theorem_1_21`) | `dim(G.body b) = G.dim ≥ 1`; Hadwiger (`I(K) ≤ 2^d`, equality iff parallelotope) holds if $\lvert V\rvert \le 6$, `Few b`, a non-alternating circular order exists, `Packing 9`, or `b = total(1/2)` with `Packing 4` (with strict `I(K) < 2^d` in the two packing cases). | Valid full-range graph allocation polytope `G.body b` on a connected loopless multigraph `G`. |
| Corollary 1.22 (`corollary_1_22`) | `affineDim K = m - r ≥ 1` and Hadwiger holds for `K`. | Full-range cube section `Ax = a` (`m ≥ 1`, `r ≤ 3`, linearly independent rows, equal-modulus nonzero `r × r` minors). |
| Corollary 1.23 (`corollary_1_23`) | `dim(heightRelations K h) = 3`, and if an independent triple of height relations has equal-modulus nonzero `3 × 3` minors then `I(K) ≤ 2^d` with equality iff `K` is a parallelotope. | Real `d`-polytope (`d ≥ 1`) with `d + 3` facet directions and normalized direction heights. |
| Theorems 25.4, 27.2, 28.2 (`theorem_25_4`, `theorem_27_2`, `theorem_28_2`) | Terminal-partition mass bound for Hadwiger; spanning-boundary basis selection preserving realizations for `F ⊆ G.options b k (terminals b)` and giving a covering basis of `G.options b k A` of size $\le C(\lvert A\rvert-1, k-1)$ when outside fractional mass `< 1`; disjoint terminal-block fractional packing estimate and strict `I < 2^d` at packing weight `22/5` with a singleton block or uncovered vertex. | Valid full-range graph allocation polytope `G.body b` with respective terminal-partition, boundary-span (`A ⊆ terminals b`), or disjoint-block ($`1 \le \lvert \iota\rvert`$, $`\sum \operatorname{frac}(b) = \lvert \iota\rvert`$, deficit `< 1`, strict proper-cut slack) packing hypotheses. |

- [Core definitions (Theorems 1.1–1.5)](SlabsIllumination/Defs.lean)
- [Version-2 definitions (Theorems 1.6–1.20)](SlabsIllumination/DefsV2.lean)
- [Graph-allocation definitions (Theorems 1.21–1.23, 25.4, 27.2, 28.2)](Networks/Defs.lean) (together with `heightRelations` in [Networks/FacetsStatement.lean](Networks/FacetsStatement.lean), `pMoment` in [Networks/CosMoment.lean](Networks/CosMoment.lean), and supporting predicates in [Networks/Statements.lean](Networks/Statements.lean), [Networks/Circular.lean](Networks/Circular.lean), [Networks/Extensions.lean](Networks/Extensions.lean), and [Networks/BasisStatement.lean](Networks/BasisStatement.lean))
- [Top-level theorem statements (1.1–1.5)](SlabsIllumination/Paper/Statements.lean)
- [Top-level theorem statements (1.6–1.23, 25.4, 27.2, 28.2)](SlabsIllumination/Paper/StatementsV2.lean)
- [Comparison statements (all 35 declarations)](RegistryChallenge.lean)
- [Proof guide and alternative proof routes](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. The toolchain and manifest pin Lean and Mathlib to `v4.37.1`. From this folder run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command checks the frozen statement checksums, scans all Lean files for prohibited constructs, builds the library, and confirms that the verified axiom report matches `CLAIM_MAP.tsv`, ending with `PASS Build, source scan and mapped declaration audit.` The second prints the theorem types and kernel axiom dependencies for all 35 declarations. The third compares all 35 proved theorems in [RegistrySolution.lean](RegistrySolution.lean) against the 35 intentionally open statements in [RegistryChallenge.lean](RegistryChallenge.lean) via [comparator.json](comparator.json), ending with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
