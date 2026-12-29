-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.Defs
public import SlabsIllumination.Basic
public import SlabsIllumination.TwoHeights
public import SlabsIllumination.CommonBlocks
public import SlabsIllumination.HyperplaneSection
public import SlabsIllumination.UniformSimpleCount
public import SlabsIllumination.SimpleThreeLevel
public import SlabsIllumination.ConvexBlocks

/-!
# Top-Level Statements for Hadwiger Illumination with at Most `d + 2` Facet Directions

Every main theorem and strengthening printed in *Hadwiger illumination with at most
`d + 2` facet directions*, stated unconditionally on the paper's real objects:
- `theorem_1_1` (Theorem 1.1, `\label{main}`): `I(K) ≤ 2^d` with equality iff parallelotope
  for every real `d`-polytope (`d ≥ 1`) with at most `d + 2` facet directions.
- `theorem_1_1_stronger` (§1, stronger open-orthant form of Theorem 1.1): omitting any
  cube corner of maximal excess beyond `[0, 1]` leaves `2^d - 1` strictly inward orthant lights.
- `theorem_1_2` (Theorem 1.2, `\label{blocks}`): `dim K = m - g + 1` and `I(K) ≤ 2^d` with
  equality iff parallelotope for common-value disjoint-block cube sections.
- `theorem_1_3` (Theorem 1.3, `\label{one}`): `I(K) = b + ν` with `b + ν` pairwise antipodal
  vertices for a single hyperplane section of `[0, 1]^m`.
- `theorem_1_3_products` (Theorem 1.3, product multiplicativity): illumination numbers multiply
  in finite products of admissible hyperplane sections and segments.
- `theorem_1_4_local` (Theorem 1.4, `\label{simple}`, local simplicity): paired three-level
  polytope with a simple vertex and simple edge neighbors splits affinely into segments and
  Theorem 1.3 sections, hence `I(K) ≤ 2^d` with equality iff parallelotope.
- `theorem_1_4_global` (Theorem 1.4, global simplicity): if every vertex is simple, the
  section factors can be taken in the uniform form `∑ x_i = k + θ` (`m ≥ 3`, `1 ≤ k ≤ m - 2`, `0 < θ < 1`).
- `theorem_1_4_uniform_count` (Theorem 1.4, exact count): each uniform simple section factor
  has `I(K) = min (m.choose k) (m.choose (k + 1))`.
- `theorem_1_5` (Theorem 1.5, `\label{curves}`): convex block-sum constraint `K = [0, 1]^d ∩ T⁻¹(Y)`
  with compact convex `Y ⊆ Q` containing a unit cube translate satisfies `I(K) ≤ 2^d` with
  equality iff `Y = Q`, and `2^d - 1` open-orthant lights when `Y ≠ Q`.
-/

@[expose] public section

namespace SlabsIllumination.Paper

open SlabsIllumination

/-- **Theorem 1.1 (`\label{main}`):** For any finite-dimensional real normed space `E` and any
real polytope `K ⊆ E` with `1 ≤ affineDim K` and `(facetDirections K).ncard ≤ affineDim K + 2`,
`illuminationNumber K ≤ 2 ^ (affineDim K)`, with equality if and only if `IsParallelotope K`. -/
theorem theorem_1_1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hdir : (facetDirections K).ncard ≤ affineDim K + 2) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) :=
  theorem_1_1_proof K hPoly hd hdir

/-- **Stronger form of Theorem 1.1 (§1):** Let `E` be a finite-dimensional real normed space,
`K ⊆ E` a non-parallelotope real polytope with `1 ≤ affineDim K`, `W : Fin k → Submodule ℝ E`
an injective enumeration of `facetDirections K` with `k ≤ affineDim K + 2`, `h` direction
heights for `W`, `B` a basis of `vectorSpan ℝ K`, `σ : Fin (affineDim K) → Fin k` maximizing
`|(heightCoordMatrix K B h τ).det|`, `Ψ : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E` mapping into
`affineSpan ℝ K` with `h (σ i) (Ψ y) = y i` for all `y, i`, and `(v₀, j₀)` with
`j₀ ∉ Set.range σ` maximizing `unitIntervalExcess (h j (Ψ (cornerVec v)))` over all cube
corners `v` and remaining heights `j ∉ Set.range σ`. Then there exist `2^d - 1` vectors
`w : {v // v ≠ v₀} → E` in `vectorSpan ℝ K`, strictly inward at each remaining cube corner in
the `σ`-coordinates, satisfying `(h j₀).linear (w v) > 0` when `h j₀ (Ψ (cornerVec v₀)) < 0`
and `(h j₀).linear (w v) < 0` when `1 < h j₀ (Ψ (cornerVec v₀))` at every corner adjacent to `v₀`,
and illuminating `K`. -/
theorem theorem_1_1_stronger
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hNotBox : ¬ IsParallelotope K)
    {k : ℕ} (hk : k ≤ affineDim K + 2)
    (W : Fin k → Submodule ℝ E) (hW_inj : Function.Injective W)
    (hW_range : Set.range W = facetDirections K)
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (hh : ∀ j, IsDirectionHeight K (W j) (h j))
    (B : Module.Basis (Fin (affineDim K)) ℝ (vectorSpan ℝ K))
    (σ : Fin (affineDim K) → Fin k)
    (hσ_max : ∀ τ : Fin (affineDim K) → Fin k,
      |(heightCoordMatrix K B h τ).det| ≤ |(heightCoordMatrix K B h σ).det|)
    (Ψ : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E)
    (hΨ_mem : ∀ y, Ψ y ∈ affineSpan ℝ K)
    (hΨ_right : ∀ (y : Fin (affineDim K) → ℝ) (i : Fin (affineDim K)),
      h (σ i) (Ψ y) = y i)
    (v₀ : Fin (affineDim K) → Bool)
    (j₀ : Fin k) (hj₀ : j₀ ∉ Set.range σ)
    (hv₀_max : ∀ (v : Fin (affineDim K) → Bool) (j : Fin k), j ∉ Set.range σ →
      unitIntervalExcess (h j (Ψ (cornerVec v))) ≤
        unitIntervalExcess (h j₀ (Ψ (cornerVec v₀)))) :
    ∃ w : {v : Fin (affineDim K) → Bool // v ≠ v₀} → E,
      (∀ v, w v ∈ vectorSpan ℝ K) ∧
      (∀ v, IsStrictlyInwardAtCorner v.1 (fun i => (h (σ i)).linear (w v))) ∧
      (∀ (v : {v : Fin (affineDim K) → Bool // v ≠ v₀}) (i : Fin (affineDim K)),
        v.1 = Function.update v₀ i (!v₀ i) →
          (h j₀ (Ψ (cornerVec v₀)) < 0 → 0 < (h j₀).linear (w v)) ∧
          (1 < h j₀ (Ψ (cornerVec v₀)) → (h j₀).linear (w v) < 0)) ∧
      Illuminates K (Set.range w) :=
  theorem_1_1_stronger_proof K hPoly hd hNotBox hk W hW_inj hW_range h hh B σ hσ_max Ψ hΨ_mem
    hΨ_right v₀ j₀ hj₀ hv₀_max

/-- **Theorem 1.2 (`\label{blocks}`):** For a common-value section `K` of `[0, 1]^m` on `g ≥ 1`
nonempty disjoint blocks with positive weights where every coordinate attains both `0` and `1`,
`dim K = m - g + 1` and `I(K) ≤ 2^(m - g + 1)`, with equality iff `K` is a parallelotope. -/
theorem theorem_1_2
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b)) :
    affineDim (commonValueSection block a b) = m - g + 1 ∧
      illuminationNumber (commonValueSection block a b) ≤ 2 ^ (m - g + 1) ∧
      (illuminationNumber (commonValueSection block a b) = 2 ^ (m - g + 1) ↔
        IsParallelotope (commonValueSection block a b)) :=
  theorem_1_2_proof hg block hblock a ha b hEnd

/-- **Theorem 1.3 (`\label{one}`), exact count and antipodality:** For a single hyperplane
section `K = {x ∈ [0, 1]^m | ∑ a_i x_i = c}` with `m ≥ 2`, `a_i > 0`, and every coordinate
attaining both `0` and `1`, `I(K) = b + ν` and `K` has `b + ν` pairwise antipodal vertices. -/
theorem theorem_1_3
    {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (c : ℝ)
    (hEnd : AttainsEndpoints (hyperplaneSection a c)) :
    illuminationNumber (hyperplaneSection a c) =
        (binaryPointsOn a c).ncard + maxCrossingMatching a c ∧
      ∃ A : Finset (Fin m → ℝ),
        A.card = (binaryPointsOn a c).ncard + maxCrossingMatching a c ∧
        (∀ x ∈ A, IsVertex (hyperplaneSection a c) x) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal (hyperplaneSection a c) x y) :=
  theorem_1_3_proof hm a ha c hEnd

/-- **Theorem 1.3 (`\label{one}`), product multiplicativity:** Illumination numbers multiply
in finite Cartesian products of admissible hyperplane sections and unit segments. -/
theorem theorem_1_3_products
    {r : ℕ} (m : Fin r → ℕ) (F : ∀ j : Fin r, Set (Fin (m j) → ℝ))
    (hF : ∀ j, IsSectionOrSegment (F j)) :
    illuminationNumber (Set.pi Set.univ F) = ∏ j : Fin r, illuminationNumber (F j) :=
  theorem_1_3_products_proof m F hF

/-- **Theorem 1.4 (`\label{simple}`), local simplicity splitting:** A paired three-level
`d`-polytope (`d ≥ 1`) with a simple vertex whose edge neighbors are all simple is affinely a
product of segments and Theorem 1.3 hyperplane sections; in particular `I(K) ≤ 2^d` with
equality precisely for parallelotopes. -/
theorem theorem_1_4_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hLocal : ∃ v, IsSimpleVertex K v ∧ ∀ u, IsEdgeNeighbor K v u → IsSimpleVertex K u) :
    IsAffineProductOf IsSectionOrSegment K ∧
      illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) :=
  theorem_1_4_local_proof K hPoly hd hThree hMates hLocal

/-- **Theorem 1.4 (`\label{simple}`), global simplicity:** If every vertex of the paired
three-level `d`-polytope (`d ≥ 1`) is simple, the section factors can be taken in the uniform
form `∑_{i=1}^m x_i = k + θ` with `m ≥ 3`, `1 ≤ k ≤ m - 2`, `0 < θ < 1`. -/
theorem theorem_1_4_global
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hSimple : ∀ v, IsVertex K v → IsSimpleVertex K v) :
    IsAffineProductOf IsUniformSectionOrSegment K :=
  theorem_1_4_global_proof K hPoly hd hThree hMates hSimple

/-- **Theorem 1.4 (`\label{simple}`), exact count for uniform simple factors:** Each uniform
simple hyperplane section `∑_{i=1}^m x_i = k + θ` (`m ≥ 3`, `1 ≤ k ≤ m - 2`, `0 < θ < 1`)
has illumination number `min (m.choose k) (m.choose (k + 1))`. -/
theorem theorem_1_4_uniform_count
    {m k : ℕ} {θ : ℝ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    illuminationNumber (hyperplaneSection (fun _ : Fin m => (1 : ℝ)) ((k : ℝ) + θ)) =
      min (Nat.choose m k) (Nat.choose m (k + 1)) :=
  theorem_1_4_uniform_count_proof hm hk1 hk2 hθ0 hθ1

/-- **Theorem 1.5 (`\label{curves}`):** For `d ≥ 1` coordinates partitioned into `g ≥ 1` nonempty
blocks with positive weights normalized to `max_{i ∈ J} a_i = 1`, `T(x) = (∑_{i ∈ J} a_i x_i)_J`,
`Q = T([0, 1]^d)`, and compact convex `Y ⊆ Q` containing a translate of the unit cube `[0, 1]^g`,
`K = [0, 1]^d ∩ T⁻¹(Y)` is a `d`-dimensional convex body with `I(K) ≤ 2^d`, equality iff `Y = Q`,
and when `Y ≠ Q` all but one of the open coordinate orthants suffice with one light in each. -/
theorem theorem_1_5
    {d g : ℕ} (hd : 1 ≤ d) (hg : 1 ≤ g)
    (block : Fin d → Fin g) (hblock : Function.Surjective block)
    (a : Fin d → ℝ) (ha : HasNormalizedBlockWeights block a)
    (Y : Set (Fin g → ℝ)) (hYQ : Y ⊆ blockSumBox block a)
    (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYcube : ContainsUnitCubeTranslate Y) :
    IsConvexBody (convexBlockSection block a Y) ∧
      affineDim (convexBlockSection block a Y) = d ∧
      illuminationNumber (convexBlockSection block a Y) ≤ 2 ^ d ∧
      (illuminationNumber (convexBlockSection block a Y) = 2 ^ d ↔ Y = blockSumBox block a) ∧
      (Y ≠ blockSumBox block a →
        ∃ (v₀ : Fin d → Bool) (w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ)),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates (convexBlockSection block a Y) (Set.range w)) :=
  theorem_1_5_proof hd hg block hblock a ha Y hYQ hYcomp hYconv hYcube

end SlabsIllumination.Paper
