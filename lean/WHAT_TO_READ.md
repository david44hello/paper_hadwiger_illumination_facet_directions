# Reading the formalization

Theorem numbers refer to version 1 of *Every $d$-Dimensional Polytope with at Most $d+2$ Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture*, dated December 28, 2026.

Start with [the top-level statements](SlabsIllumination/Paper/Statements.lean) and [the core definitions](SlabsIllumination/Defs.lean). The file [RegistryChallenge.lean](RegistryChallenge.lean) restates the definitions used by the nine comparison statements and leaves their proof bodies open (`sorry`) for verification with `lake comparator`. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope and axioms

This package is a **partial proof** of version 1: it proves the first five of the paper's ten main results—Theorems 1.1 (including the stronger open-orthant form in Section 1), 1.2, 1.3 (exact count, antipodality, and product multiplicativity), 1.4 (local simplicity splitting, global simplicity uniform form, and exact uniform count), and 1.5—in nine comparison statements, unconditionally from Mathlib using only Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`). There are no custom Lean axioms, no assumed external literature results, no assumed steps of the paper's own argument, and no external computer checks.

The five main results on general linear measurements of a cube—Theorems 1.6, 1.7, 1.8, Corollary 1.9, and Theorem 1.10—are **not formalized** in this package. The opening file comment in [SlabsIllumination/Paper/Statements.lean](SlabsIllumination/Paper/Statements.lean) ("Every main theorem...") describes the earlier five-result manuscript and refers only to Theorems 1.1–1.5 of version 1. For Theorem 1.3 the proof constructs a vertex cover of the same size as a given maximum matching (`konig_bipartite` in `SlabsIllumination/HyperplaneSection.lean`, the direction of Lemma 4.1 used here); Lemma 4.1 has no separate comparison target. Lemmas 6.1 and 7.1, together with the matrix test, restricted-target comparisons, and examples/counterexamples in Sections 6–11, are also outside this package.

## Definitions and absence of silent defaults

All definitions used by the nine comparison statements live in [SlabsIllumination/Defs.lean](SlabsIllumination/Defs.lean), in the same order as in [RegistryChallenge.lean](RegistryChallenge.lean):

- **Affine dimension and illumination (`affineDim`, `IlluminatesBy`, `Illuminates`, `illuminationNumber`):** Every theorem operates inside `affineSpan ℝ K` using Mathlib's `intrinsicInterior ℝ K` and `intrinsicFrontier ℝ K`. In every theorem on an ambient space `E`, `[FiniteDimensional ℝ E]` is explicit; in coordinate-space theorems (`Fin m → ℝ`, `Fin d → ℝ`), finite-dimensionality is automatic. When `intrinsicFrontier ℝ K` is empty (e.g., a 0-dimensional point; for compact convex bodies in finite dimensions, exactly 0-dimensional points), `illuminationNumber K` is `1` ("count a point once in products"). In all seven theorems asserting bounds or exact values of `illuminationNumber K`, `K` is a compact convex body in finite dimensions and the proof explicitly constructs a finite illuminating set, so the infimum over finite illuminating sets is never taken over an empty set.
- **Polytopes, faces, and facet directions (`IsPolytope`, `IsVertex`, `IsFacet`, `facetDirections`, `IsEdge`, `IsEdgeNeighbor`, `IsThreeLevel`, `HasParallelMates`, `IsSimpleVertex`, `IsDirectionHeight`, `heightCoordMatrix`):** A real polytope is `convexHull ℝ (S : Set E)` for a finite set `S : Finset E`. For any polytope `K` in finite dimensions, `Basic.lean` (and `SimpleThreeLevel.lean`) prove that `K` has finitely many vertices, and `PolytopeFacets.lean` proves that `K` has finitely many facets and facet directions. Hence every `.ncard` appearing in `theorem_1_1`, `IsThreeLevel`, and `IsSimpleVertex` is the exact cardinality of a finite set and never falls back to `Set.ncard`'s default `0` for infinite sets.
- **Cube-section models (`unitCube`, `cornerVec`, `IsStrictlyInwardAtCorner`, `unitIntervalExcess`, `AttainsEndpoints`, `blockSum`, `commonValueSection`, `hyperplaneSection`, `cubeCornerWeight`, `binaryPointsOn`, `IsCrossingEdge`, `IsCrossingMatching`, `maxCrossingMatching`, `IsAdmissibleHyperplaneSection`, `IsSectionOrSegment`, `IsUniformSimpleSection`, `IsUniformSectionOrSegment`, `blockSumMap`, `blockSumBox`, `HasNormalizedBlockWeights`, `ContainsUnitCubeTranslate`, `convexBlockSection`):**
  - In `theorem_1_2`, `hblock : Function.Surjective block` (with `block : Fin m → Fin g`) forces `g ≤ m`, so the natural-number subtraction `m - g` never truncates at `0`.
  - In `theorem_1_3`, `binaryPointsOn a c` is a subset of the finite type `Fin m → Bool`, and `maxCrossingMatching a c` takes `sSup` over a nonempty finite set of matching cardinalities (the empty matching has size `0`, and every matching has size at most `2^m`).
  - In `theorem_1_4_uniform_count` and `IsUniformSimpleSection`, `3 ≤ m` ensures `1 ≤ m - 2`, so `m - 2` never truncates at `0`.
  - In `theorem_1_4_local` and `theorem_1_4_global`, `IsAffineProductOf` asserts existence of an affine product decomposition into factors from the stated class. In particular, `theorem_1_4_global` states that the section factors can be taken in the uniform form `∑_{i=1}^m x_i = k + θ` (`m ≥ 3`, `1 ≤ k ≤ m - 2`, `0 < θ < 1`), matching the paper's existential phrasing.

## Proof architecture and alternative proof routes

| Module | Role |
| --- | --- |
| `SlabsIllumination/Defs.lean` | Core definitions used by the nine comparison statements. |
| `SlabsIllumination/Basic.lean` | Relative interior and frontier, affine invariance, vertex finiteness and vertex sufficiency for polytopes, antipodal lower bound, and `I(K) = 2^d` for cubes and parallelotopes. |
| `SlabsIllumination/CubeSections.lean` | Coordinate sign-test for cube sections meeting `(0, 1)^m`, Cartesian product antipodality, and product multiplicativity when each factor carries an antipodal certificate of matching size. |
| `SlabsIllumination/PolytopeFacets.lean` | Finiteness of facets and facet directions of V-polytopes, normalized direction heights, and slab-intersection representation inside the affine hull. |
| `SlabsIllumination/TwoHeightsCube.lean` | Cube-section illumination core with two extra linear heights bounded by `1×1` and `2×2` minors. |
| `SlabsIllumination/TwoHeights.lean` | Max-determinant affine height coordinates, minor bounds, and proofs of `theorem_1_1_stronger` and `theorem_1_1`. |
| `SlabsIllumination/CommonBlocks.lean` | Proof of `theorem_1_2` (dimension, threshold-rounding illumination, and parallelotope equality). |
| `SlabsIllumination/HyperplaneSection.lean` | Augmenting-path construction of a crossing-edge vertex cover matching a given maximum matching, antipodal vertex construction, and proofs of `theorem_1_3` and `theorem_1_3_products`. |
| `SlabsIllumination/UniformSimpleCount.lean` | Constructive symmetric-chain proof of `theorem_1_4_uniform_count`. |
| `SlabsIllumination/SimpleThreeLevel.lean` | Local and global simplicity splitting for paired three-level polytopes (`theorem_1_4_local` and `theorem_1_4_global`). |
| `SlabsIllumination/ConvexBlocks.lean` | Proof of `theorem_1_5` for convex block-sum constraints containing a unit-cube translate. |
| `SlabsIllumination/Paper/Statements.lean` | Top-level module exposing all nine compared theorems unconditionally. |

Where the Lean proof uses an alternative route from the paper's prose:

- **Theorem 1.4 uniform count (`UniformSimpleCount.lean`):** The paper evaluates the vertex cover in the biregular bipartite graph between Hamming layers `k` and `k + 1` by edge/degree counting (combined with Theorem 1.3). The Lean proof instead constructs an explicit inductive symmetric chain decomposition (`scdHeight`, `scdDepth`, `scdNext`, `scdPrev`) of the Boolean cube `{0, 1}^m` to produce a crossing-edge matching of size `min (Nat.choose m k) (Nat.choose m (k + 1))`.
- **Theorem 1.3 cover step (`HyperplaneSection.lean`):** For Theorem 1.3, the library proves by finite augmenting paths (`konig_bipartite`) that a crossing-edge vertex cover exists of the same size as a given maximum crossing-edge matching (the direction of Lemma 4.1 used here), keeping the library self-contained on Mathlib `v4.37.1`. Lemma 4.1 has no separate comparison target.
- **Polytope slab representation (`PolytopeFacets.lean`):** Directly from Mathlib's `convexHull`, `extremePoints`, and finite-dimensional separation, the library proves the forward direction needed by the proofs: every positive-dimensional real V-polytope has finitely many facets and facet directions, admits `[0, 1]`-normalized direction heights, and equals the intersection of its normalized facet slabs inside its affine hull.

## Verification

From the `lean/` directory:

- `bash scripts/check.sh` checks the frozen statement checksums, scans all Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds the library, and verifies `AUDIT.md` against Lean's `#print axioms` output for all nine mapped declarations in `CLAIM_MAP.tsv`.
- `lake env lean PrintAxioms.lean` prints the types and axiom dependencies of all nine declarations.
- `lake --no-cache comparator` verifies that the nine proved theorems in `RegistrySolution` match the nine open statements in `RegistryChallenge` (using `comparator.json`) and rely only on `propext`, `Classical.choice`, and `Quot.sound`.
- Independent proof checkers (`leanchecker`, `leanchecker-paranoid`, `nanoda`, `con-leche`, `con-ron`, and `lean4lean`) can additionally replay the compiled modules and exported proof terms.
