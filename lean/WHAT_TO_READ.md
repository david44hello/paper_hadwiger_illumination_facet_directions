# Reading the formalization

Theorem numbers refer to version 2 of *Every $d$-Dimensional Polytope with at Most $d+2$ Facet Directions Satisfies Hadwiger's (1957) Illumination Conjecture*, dated December 29, 2026.

Start with the top-level statements in [SlabsIllumination/Paper/Statements.lean](SlabsIllumination/Paper/Statements.lean) (Theorems 1.1–1.5) and [SlabsIllumination/Paper/StatementsV2.lean](SlabsIllumination/Paper/StatementsV2.lean) (Theorems 1.6–1.23 and 25.4, 27.2, 28.2), together with their definitions in [SlabsIllumination/Defs.lean](SlabsIllumination/Defs.lean), [SlabsIllumination/DefsV2.lean](SlabsIllumination/DefsV2.lean), [Networks/Defs.lean](Networks/Defs.lean), [Networks/Statements.lean](Networks/Statements.lean), [Networks/Circular.lean](Networks/Circular.lean), [Networks/Extensions.lean](Networks/Extensions.lean), [Networks/BasisStatement.lean](Networks/BasisStatement.lean), [Networks/CosMoment.lean](Networks/CosMoment.lean), and [Networks/FacetsStatement.lean](Networks/FacetsStatement.lean). The self-contained file [RegistryChallenge.lean](RegistryChallenge.lean) restates all definitions used by the 35 comparison statements and leaves their proof bodies open for verification with `lake comparator`. The file [RegistrySolution.lean](RegistrySolution.lean) imports the complete proofs.

The comments above the compared theorems are short summaries of the results; all other comments in the library, including file headers, are short descriptions. What is proved is the Lean statement below the comment.

## Scope and axioms

This package proves all 23 introductory results of version 2—Theorems 1.1 (including the stronger open-orthant form in Section 1), 1.2, 1.3 (exact count, antipodality, and product multiplicativity), 1.4 (local simplicity splitting, global simplicity uniform form, and exact uniform count), 1.5, 1.6, 1.7 (exact count and exponential-separation sharpness), 1.8 (rank-one ratio bounds, sharpness, and `r`-fold products), Corollary 1.9 (small-rank exact matching formula, antipodality, and products), Theorems 1.10, 1.11, 1.12, 1.13, 1.14, 1.15, 1.16 (one-sided rounding sufficiency and sharpness), 1.17 (general and explicit column bounds), 1.18, 1.19, 1.20, 1.21, Corollaries 1.22 and 1.23—plus three main structural theorems from the graph-allocation sections (Theorems 25.4, 27.2, and 28.2), in 35 comparison statements unconditionally from Mathlib using only Lean's three standard axioms. There are no custom Lean axioms, no assumed external literature results, no assumed steps of the paper's own argument, and no external computer checks.

Two prose remarks in the introduction are immediate deductions from the formalized statements rather than separate targets: in Theorem 1.8, `theorem_1_8_sharp` proves that `r`-fold block-diagonal products attain ratio `(2 - 1/(m + 1))^r` for every `m ≥ 1` and `r ≥ 1`, whose limit as `m → ∞` is `2^r`; after Theorem 1.16, the optimal common column-sum bound `(1 + 1/√ν)^2` for `ν = min(d, m - 1)` (`m ≥ 2`) follows directly from `theorem_1_16_sharp_stmt` by setting every `Λ_j = L` and solving `ν · w(L) ≤ 1`.

## Definitions and absence of silent defaults

All definitions used by the 35 comparison statements live in [SlabsIllumination/Defs.lean](SlabsIllumination/Defs.lean), [SlabsIllumination/DefsV2.lean](SlabsIllumination/DefsV2.lean), and the `Networks` definition modules, matching [RegistryChallenge.lean](RegistryChallenge.lean):

- **Affine dimension and illumination (`affineDim`, `IlluminatesBy`, `Illuminates`, `illuminationNumber`):** Every illumination statement operates inside `affineSpan ℝ K` using Mathlib's `intrinsicInterior ℝ K` and `intrinsicFrontier ℝ K`. In ambient-space theorems, `[FiniteDimensional ℝ E]` is explicit; in coordinate-space theorems (`Fin m → ℝ`, `Fin d → ℝ`, `E → ℝ` with `[Fintype E]`), finite-dimensionality is automatic. When `intrinsicFrontier ℝ K` is empty (0-dimensional points), `illuminationNumber K = 1`. In every theorem bounding or evaluating `illuminationNumber K`, `K` is a compact convex body in finite dimensions and a finite illuminating set is constructed explicitly, so the `sInf` is never over an empty set.
- **Polytopes, faces, and facet directions (`IsPolytope`, `IsVertex`, `IsFacet`, `facetDirections`, `IsDirectionHeight`, `heightRelations`):** A real polytope is `convexHull ℝ (S : Set E)` for finite `S : Finset E`. `Basic.lean` and `PolytopeFacets.lean` prove finiteness of vertices, facets, and facet directions, so `.ncard` never defaults to `0` on an infinite set.
- **Carrier bodies (`centeredCube`, `centeredCorner`, `centeredCubeFace`, `faceFreeDim`, `IsColumnBasis`, `basisBox`, `carrierBody`, `ScaledBasisBoxContained`, `BasisBoxContained`, `IsAxisParallelBox`, `faceHitNumber`, `maxMissingEdgeMatching`):** `faceHitNumber X` takes `sInf` over a nonempty set of natural numbers (`T = Finset.univ` hits every face), and `maxMissingEdgeMatching K` takes `sSup` over a finite nonempty set of matching sizes (the empty matching has size `0`, and every matching has size at most `2^d`).
- **Slab cube bodies and one-sided rounding (`slabCubeBody`, `IsNormalizedSlabCube`, `unitIntervalDist`, `colSumAbs`, `roundWeight`, `roundW`, `colTwoLargest`, `roundWExcl`, `scaledSlabMatrix`, `HasPerRowWitness`, `HasCommonWitness`, `unitCubeFaceHitNumber`, `unitCubeFaceHitNumberLt`):** `roundW` and `roundWExcl` take `sSup` over finite nonempty sets of reals (the empty subset `S = ∅` gives `0` in `roundW`, and `0` is explicitly inserted in `roundWExcl`). In `theorem_1_19`, `2 ^ Nat.clog 2 (d + 1) ≥ d + 1 ≥ 1`, so integer division never divides by `0`.
- **Moving-interval polytopes (`movingIntervalsBody`, `IsNormalizedMovingIntervals`, `intervalSpread`, `intervalMinLen`, `intervalGap`, `flatCornerCount`, `posCornerCount`, `IntervalColsIndep`):** `[NeZero m]` guarantees `Finset.univ` is nonempty in `sup'` and `inf'`. In `theorem_1_15`, `5 ≤ m` ensures `m - 2 ≥ 3` and `m / 2 ≥ 2`, so every denominator is strictly positive.
- **Graph allocations (`Net`, `Valid`, `FullRange`, `Hadwiger`, `Few`, `NoAlternation`, `Packing`, `TerminalDisconnected`, `options`, `SpansBoundaries`, `BoundaryBasis`, `Covers`, `pMoment`):** `Valid` requires `2 ≤ |V|`, `1 ≤ |E|`, looplessness, connectedness, and `FullRange (G.body b)`, ensuring `G.dim = |E| + 1 - |V| ≥ 1` without natural-number truncation.

## Proof architecture

| Module(s) | Role |
| --- | --- |
| `SlabsIllumination/Defs.lean`, `Basic.lean`, `CubeSections.lean`, `PolytopeFacets.lean` | Core definitions, relative interior/frontier, affine invariance, vertex/facet finiteness, antipodality, and product multiplicativity. |
| `SlabsIllumination/TwoHeightsCube.lean`, `TwoHeights.lean` | Proofs of `theorem_1_1` and `theorem_1_1_stronger`. |
| `SlabsIllumination/CommonBlocks.lean`, `HyperplaneSection.lean`, `UniformSimpleCount.lean`, `SimpleThreeLevel.lean`, `ConvexBlocks.lean` | Proofs of `theorem_1_2`, `theorem_1_3` / `theorem_1_3_products`, `theorem_1_4_local` / `theorem_1_4_global` / `theorem_1_4_uniform_count`, and `theorem_1_5`. |
| `SlabsIllumination/DefsV2.lean`, `ExamplesV2.lean` | Definitions for Theorems 1.6–1.20 and compiled non-vacuity witness examples. |
| `SlabsIllumination/CarriersCore.lean`, `CarriersEquality.lean`, `CarriersExact.lean`, `CarriersRatio.lean` | Proofs of `theorem_1_6` (including Lemmas 6.1 and 7.1), `theorem_1_7_exact` / `theorem_1_7_sharp`, `theorem_1_8_bounds` / `theorem_1_8_sharp`, `corollary_1_9_count` / `corollary_1_9_products`, and `theorem_1_10`. |
| `SlabsIllumination/ThreeSlabsCore.lean`, `ThreeSlabsMargin.lean`, `ThreeSlabsPairs.lean`, `ThreeSlabsParity.lean` | Feasibility separation, target reduction, and proofs of `theorem_1_11` and `theorem_1_12`. |
| `SlabsIllumination/MovingIntervalsCore.lean`, `MovingIntervalsFourStrict.lean`, `MovingIntervalsFourThreshold.lean`, `MovingIntervalsMany.lean` | Moving-interval feasibility/compatibility core and proofs of `theorem_1_13`, `theorem_1_14`, and `theorem_1_15`. |
| `SlabsIllumination/OneSidedRounding.lean`, `SlabsLightsAndPairs.lean`, `SlabsOmit.lean`, `SlabsReserve.lean` | Sharp one-sided rounding (`theorem_1_16_round_stmt`, `theorem_1_16_sharp_stmt`) and proofs of `theorem_1_17_general`, `theorem_1_17_explicit`, `theorem_1_18`, `theorem_1_19`, and `theorem_1_20`. |
| `Networks/` (`Defs.lean`, `Main.lean`, `Minor.lean`, `Facets.lean`, `Extensions.lean`, `Basis.lean`, `Blocks.lean`, `Paper/Statements.lean`, and supporting modules) | Graph-allocation polytopes, total unimodularity/equal-modulus minors, `d + 3` facet-direction polytopes, and proofs re-exported in `SlabsIllumination/Paper/StatementsV2.lean` as `theorem_1_21`, `corollary_1_22`, `corollary_1_23`, `theorem_25_4`, `theorem_27_2`, and `theorem_28_2` (`Networks/Paper/Statements.lean` keeps its standalone section-internal comment labels 1.1, 1.2, 1.3, 4.4, 6.2, 7.2). |
| `SlabsIllumination/Paper/Statements.lean`, `SlabsIllumination/Paper/StatementsV2.lean` | Top-level modules exposing all 35 compared theorems unconditionally. |

Where the Lean proof uses an alternative route from the paper's prose:

- **Theorem 1.4 uniform count (`UniformSimpleCount.lean`):** Uses an explicit inductive symmetric chain decomposition of `{0, 1}^m` rather than biregular degree counting.
- **Theorem 1.3 cover step (`HyperplaneSection.lean`):** Uses the same alternating-path argument as Lemma 4.1 of the paper (`konig_bipartite`), removing repetitions explicitly where the paper chooses a shortest path.

## Verification

From the `lean/` directory:

- `bash scripts/check.sh` checks the frozen statement checksums, scans all Lean files for prohibited constructs (allowing `sorry` only in `RegistryChallenge.lean`), builds the library, and verifies `AUDIT.md` against Lean's `#print axioms` output for all 35 mapped declarations in `CLAIM_MAP.tsv`.
- `lake env lean PrintAxioms.lean` prints the types and axiom dependencies of all 35 declarations.
- `lake --no-cache comparator` verifies that all 35 proved theorems in `RegistrySolution` match the 35 open statements in `RegistryChallenge` (using `comparator.json`) and rely only on Lean's three standard axioms.
