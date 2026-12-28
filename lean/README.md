<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers, Lean 4 and nanoda. Statements compared with Comparator.**

Partial proof for version 1: Theorems 1.1–1.5 (including the stronger form of Theorem 1.1) are proved in nine statements using only Lean's three standard axioms, with no external results assumed; Theorems 1.6–1.8, Corollary 1.9, and Theorem 1.10 are not formalized here.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel checked all nine proved declarations without custom axioms. | Passed |
| nanoda | An independent checker accepted the exported proof terms for all nine declarations. | Passed |
| Comparator | The nine proved theorems match the stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_facet_directions/
<!-- LIVE-LINKS-END -->

# Every d-Dimensional Polytope with at Most d+2 Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_illumination_facet_directions).

Lean proves Theorems 1.1–1.5, including the stronger form of Theorem 1.1, in nine statements (9 direct, 0 conditional) using only Lean's three standard axioms. No step of the paper's own argument is assumed, no external literature result is assumed, no custom Lean axiom is declared, and no external computer check is used. This proof does not cover Theorems 1.6–1.8, Corollary 1.9, or Theorem 1.10 on general linear measurements of a cube. The opening file comment in [SlabsIllumination/Paper/Statements.lean](SlabsIllumination/Paper/Statements.lean) describes the earlier five-result manuscript and refers only to Theorems 1.1–1.5 of version 1.

## What is proved in Lean

| Statement | Conclusion in Lean | Assumptions |
| --- | --- | --- |
| Theorem 1.1 (`theorem_1_1`) | `I(K) ≤ 2^d`, with equality iff `K` is a parallelotope. | Real polytope `K` of affine dimension `d ≥ 1` in a finite-dimensional real normed space with at most `d + 2` facet directions. |
| Section 1, stronger Theorem 1.1 (`theorem_1_1_stronger`) | Omitting any cube corner maximizing excess beyond `[0, 1]` over remaining heights leaves `2^d - 1` vectors in `vectorSpan ℝ K`, strictly inward at each remaining corner, with positive linear part on the maximizing extra height when its value at the omitted corner is `< 0` and negative linear part when it is `> 1` at every adjacent corner, illuminating `K`. | Non-parallelotope real `d`-polytope (`d ≥ 1`) in a finite-dimensional real normed space with at most `d + 2` facet directions, facet-direction heights normalized to `[0, 1]` on `K`, max-determinant coordinate choice, inverse affine map into `affineSpan ℝ K`, and a maximizing `(v₀, j₀)`. |
| Theorem 1.2 (`theorem_1_2`) | `dim K = m - g + 1` and `I(K) ≤ 2^(m - g + 1)`, with equality iff `K` is a parallelotope. | Common-value section of `[0, 1]^m` on `g ≥ 1` nonempty disjoint blocks with positive weights, real offsets, and every coordinate attaining both `0` and `1`. |
| Theorem 1.3, count and antipodality (`theorem_1_3`) | `I(K) = b + ν`, and `K` has `b + ν` pairwise antipodal vertices, where `b` counts cube corners on the hyperplane and `ν` is the maximum size of an endpoint-disjoint matching of cube edges with endpoint weights strictly below `c` and strictly above `c`. | Single hyperplane section `∑ a_i x_i = c` of `[0, 1]^m` with `m ≥ 2`, `a_i > 0`, and every coordinate attaining both `0` and `1`. |
| Theorem 1.3, products (`theorem_1_3_products`) | `I(∏ F_j) = ∏ I(F_j)`, with `I(point) = 1`. | Finite Cartesian product of admissible Theorem 1.3 hyperplane sections and unit segments `[0, 1]`. |
| Theorem 1.4, local (`theorem_1_4_local`) | `K` is affinely a product of unit segments and Theorem 1.3 hyperplane sections; hence `I(K) ≤ 2^d` with equality iff `K` is a parallelotope. | Three-level real `d`-polytope (`d ≥ 1`) in a finite-dimensional real normed space whose every facet has a distinct parallel mate, with a simple vertex whose edge neighbors are all simple. |
| Theorem 1.4, global (`theorem_1_4_global`) | `K` is affinely a product of unit segments and uniform hyperplane sections `∑_{i=1}^m x_i = k + θ` (`m ≥ 3`, `1 ≤ k ≤ m - 2`, `0 < θ < 1`). | Three-level real `d`-polytope (`d ≥ 1`) in a finite-dimensional real normed space whose every facet has a distinct parallel mate and whose every vertex is simple. |
| Theorem 1.4, uniform count (`theorem_1_4_uniform_count`) | `I(K) = min(C(m, k), C(m, k + 1))`. | Uniform simple hyperplane section `∑_{i=1}^m x_i = k + θ` with `m ≥ 3`, `1 ≤ k ≤ m - 2`, and `0 < θ < 1`. |
| Theorem 1.5 (`theorem_1_5`) | `K = [0, 1]^d ∩ T⁻¹(Y)` is a `d`-dimensional convex body with `I(K) ≤ 2^d`, equality iff `Y = Q`, and when `Y ≠ Q` one light in each of `2^d - 1` open coordinate orthants illuminates `K`. | `d ≥ 1`, `g ≥ 1`, surjective block partition, `T(x)_J = ∑_{i ∈ J} a_i x_i` with positive block weights normalized to `max_{i ∈ J} a_i = 1`, and compact convex `Y ⊆ Q = T([0, 1]^d)` containing an axis-parallel translate of `[0, 1]^g`. |

## What is not formalized in Lean

The following five main results of version 1 (on cube sections `K = C ∩ A⁻¹(Y)` cut out by a general surjective linear measurement map `A : ℝ^d → ℝ^r`), together with the supporting lemmas and examples in Sections 6–11, are not formalized in this package:

- **Theorem 1.6:** Illumination bound `I(K) ≤ 2^d`, equality for axis-parallel boxes, and single-face omission savings under the extra image condition `c ± a_i/2 ∈ A(C)` for every fixed coordinate `i` (including the centered and image-contained cases) for general surjective linear measurements `A : ℝ^d → ℝ^r` with a common translate `c + Z_B` of every column-basis box.
- **Theorem 1.7:** Equality `I(K) = τ(K)` with the corner hitting number under doubled basis boxes, strictness, and exponential-growth examples below doubling.
- **Theorem 1.8:** Rank-one ratios `I(K) ≤ (d + 1) τ(K)` in general and `I(K) ≤ (1 + d/(d + 2)) τ(K)` when `c = 0` or `Y ⊆ A(C)`, sharpness families, and product limits.
- **Corollary 1.9:** Exact matching formula (for cube edges meeting `K`), antipodal points, and product multiplicativity in ranks one and two under doubling.
- **Theorem 1.10:** Simultaneous omissions of multiple missing cube corners, separated-corner case, and saving at least half of the missing corners, rounded up, when `c ± a_i ∈ Y` for all `i`.
- **Supporting lemmas and examples:** For Theorem 1.3 the proof constructs a vertex cover of the same size as a given maximum matching (the direction of Lemma 4.1 used here); Lemma 4.1 has no separate comparison target. Lemmas 6.1 and 7.1 and the matrix/restricted-target examples and counterexamples in Sections 6–11 are not formalized here.

- [Core definitions](SlabsIllumination/Defs.lean)
- [Top-level theorem statements](SlabsIllumination/Paper/Statements.lean)
- [Comparison statements](RegistryChallenge.lean)
- [Proof guide and alternative proof routes](WHAT_TO_READ.md)
- [Claim map](CLAIM_MAP.tsv)

## How to verify

Install Lean with [elan](https://github.com/leanprover/elan), Python 3, and Bash. The toolchain and manifest pin Lean and Mathlib to `v4.37.1`. From this folder run

```sh
bash scripts/check.sh
lake env lean PrintAxioms.lean
lake --no-cache comparator
```

The first command checks the frozen statement checksums, scans all Lean files for prohibited constructs, builds the library, and confirms that the verified axiom report matches `CLAIM_MAP.tsv`, ending with `PASS Build, source scan and mapped declaration audit.` The second prints the theorem types and kernel axiom dependencies for all nine declarations. The third compares the nine proved theorems in [RegistrySolution.lean](RegistrySolution.lean) against the nine intentionally open statements in [RegistryChallenge.lean](RegistryChallenge.lean) via [comparator.json](comparator.json), ending with `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
