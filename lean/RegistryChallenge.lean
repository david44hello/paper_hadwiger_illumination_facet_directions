-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant

/-!
# Hadwiger Illumination with at Most `d + 2` Facet Directions — Comparison Statements

Self-contained definitions and nine comparison statements matching the theorems in
`SlabsIllumination.Paper.Statements`. The theorem proofs below are intentionally left open
for comparison with `RegistrySolution` via `lake comparator`.
-/

@[expose] public section

namespace SlabsIllumination

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine dimension of a set `K ⊆ E`: the `ℝ`-dimension of its direction space `vectorSpan ℝ K`
(returns `0` if `vectorSpan ℝ K` is infinite-dimensional). -/
noncomputable def affineDim (K : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ K)

/-- A direction `v` illuminates a boundary point `x` of `K` (working in the affine hull of `K`)
if `x + s • v` lies in the relative interior `intrinsicInterior ℝ K` for some `s > 0`. -/
def IlluminatesBy (K : Set E) (v x : E) : Prop :=
  ∃ s : ℝ, 0 < s ∧ x + s • v ∈ intrinsicInterior ℝ K

/-- A set of directions `V` illuminates `K` if every point of the relative boundary
`intrinsicFrontier ℝ K` is illuminated by some `v ∈ V`. -/
def Illuminates (K : Set E) (V : Set E) : Prop :=
  ∀ x ∈ intrinsicFrontier ℝ K, ∃ v ∈ V, IlluminatesBy K v x

open scoped Classical in
/-- The illumination number `I(K)` of `K`, working in its affine hull.
When `intrinsicFrontier ℝ K` is nonempty and a finite illuminating set exists, `I(K)` is its
least possible cardinality (otherwise the empty infimum gives `0`); when `intrinsicFrontier ℝ K`
is empty (e.g., a 0-dimensional point), it is `1` ("count a point once in products"). -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  if (intrinsicFrontier ℝ K).Nonempty then
    sInf {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)}
  else 1

/-- The standard unit cube `[0, 1]^d` in `Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A convex body (in its affine hull): nonempty, compact, and convex. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ K.Nonempty

/-- A parallelotope (or box) is an invertible affine image of the unit cube `[0, 1]^d`
inside the affine hull of `K`, where `d = affineDim K`. -/
def IsParallelotope (K : Set E) : Prop :=
  ∃ e : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E,
    Function.Injective e ∧ e '' unitCube (affineDim K) = K

/-- A real polytope is the convex hull of a finite set of points. -/
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

/-- A vertex of `K` is an extreme point of `K`. -/
def IsVertex (K : Set E) (v : E) : Prop :=
  v ∈ Set.extremePoints ℝ K

/-- A facet of `K` is a proper nonempty exposed face of codimension `1` in `affineSpan ℝ K`. -/
def IsFacet (K : Set E) (F : Set E) : Prop :=
  F ⊆ K ∧ F.Nonempty ∧ F ≠ K ∧
    (∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ F = {x ∈ K | φ x = 0}) ∧
    affineDim F + 1 = affineDim K

/-- The set of facet directions of `K`: one class (direction subspace `vectorSpan ℝ F`)
per parallel family of facet hyperplanes. -/
def facetDirections (K : Set E) : Set (Submodule ℝ E) :=
  {W | ∃ F, IsFacet K F ∧ vectorSpan ℝ F = W}

/-- Two points of `K` are antipodal if they lie on distinct parallel supporting hyperplanes
on opposite sides of `K`. -/
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧
    ∃ ℓ : E →ₗ[ℝ] ℝ, (∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y) ∧ ℓ x < ℓ y

/-- An edge of `K` is a 1-dimensional exposed face of `K`. -/
def IsEdge (K : Set E) (e : Set E) : Prop :=
  e ⊆ K ∧ e.Nonempty ∧
    (∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ e = {x ∈ K | φ x = 0}) ∧
    affineDim e = 1

/-- Two distinct vertices of `K` are edge neighbors if they lie on a common edge of `K`. -/
def IsEdgeNeighbor (K : Set E) (v u : E) : Prop :=
  IsVertex K v ∧ IsVertex K u ∧ v ≠ u ∧ ∃ e, IsEdge K e ∧ v ∈ e ∧ u ∈ e

/-- A polytope is three-level if each facet height takes at most three values on its vertices
(intended for finite-dimensional polytopes, where the vertex image is finite so `Set.ncard` is exact). -/
def IsThreeLevel (K : Set E) : Prop :=
  ∀ F, IsFacet K F → ∀ φ : E →ᵃ[ℝ] ℝ,
    (∀ x ∈ K, 0 ≤ φ x) → F = {x ∈ K | φ x = 0} →
    (φ '' {v | IsVertex K v}).ncard ≤ 3

/-- Every facet of `K` has a distinct parallel mate. -/
def HasParallelMates (K : Set E) : Prop :=
  ∀ F, IsFacet K F → ∃ F', IsFacet K F' ∧ F' ≠ F ∧ vectorSpan ℝ F' = vectorSpan ℝ F

/-- A vertex `v` of `K` is simple if it belongs to exactly `affineDim K` facets of `K`
(intended for finite-dimensional polytopes, where the facet set is finite). -/
def IsSimpleVertex (K : Set E) (v : E) : Prop :=
  IsVertex K v ∧ {F | IsFacet K F ∧ v ∈ F}.ncard = affineDim K

/-- An affine height associated with a facet direction `W`: its range on `K` is `[0, 1]`
and it is constant on every facet with direction `W`. -/
def IsDirectionHeight (K : Set E) (W : Submodule ℝ E) (h : E →ᵃ[ℝ] ℝ) : Prop :=
  h '' K = Set.Icc (0 : ℝ) 1 ∧
    ∀ F, IsFacet K F → vectorSpan ℝ F = W → ∃ c : ℝ, ∀ x ∈ F, h x = c

/-- Matrix of the linear parts of `d` chosen affine heights evaluated on a basis `B`
of `vectorSpan ℝ K`. -/
noncomputable def heightCoordMatrix (K : Set E) {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ (vectorSpan ℝ K))
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (σ : Fin d → Fin k) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (h (σ i)).linear (B j)

/-- A family of `r` factors `F j ⊆ (Fin (m j) → ℝ)` each satisfying `P`, affinely equivalent
to `K` in their affine hulls. -/
def IsAffineProductOf (P : ∀ {m : ℕ}, Set (Fin m → ℝ) → Prop) (K : Set E) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ) (F : ∀ j : Fin r, Set (Fin (m j) → ℝ)),
    (∀ j, P (F j)) ∧
    ∃ e : ((j : Fin r) → Fin (m j) → ℝ) →ᵃ[ℝ] E,
      Set.InjOn e (affineSpan ℝ (Set.pi Set.univ F)) ∧
      e '' Set.pi Set.univ F = K

end General

section CubeModels

/-- The `{0, 1}^d` corner vector associated to a Boolean word `v : Fin d → Bool`. -/
def cornerVec {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i => if v i then 1 else 0

/-- A vector `w` points strictly into the coordinate orthant of the cube corner `v`
if `w i > 0` where `v i = false` (`0`) and `w i < 0` where `v i = true` (`1`). -/
def IsStrictlyInwardAtCorner {d : ℕ} (v : Fin d → Bool) (w : Fin d → ℝ) : Prop :=
  ∀ i, if v i then w i < 0 else 0 < w i

/-- Signed excess `max (-t) (t - 1)` of a real value `t` beyond the unit interval `[0, 1]`
(positive outside `[0, 1]`, negative on `(0, 1)`). -/
def unitIntervalExcess (t : ℝ) : ℝ :=
  max (-t) (t - 1)

/-- Endpoint attainment condition on a subset `K ⊆ [0, 1]^m`: every coordinate attains
both `0` and `1` on `K`. -/
def AttainsEndpoints {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  ∀ i : Fin m, (∃ x ∈ K, x i = 0) ∧ (∃ x ∈ K, x i = 1)

/-- Block affine function `t_J(x) = b_J + ∑_{i ∈ J} a_i x_i` for a partition `block : Fin m → Fin g`. -/
def blockSum {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    (j : Fin g) (x : Fin m → ℝ) : ℝ :=
  b j + ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i

/-- Common-value disjoint-block cube section from Theorem 1.2. -/
def commonValueSection {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ) :
    Set (Fin m → ℝ) :=
  {x ∈ unitCube m | ∀ j₁ j₂, blockSum block a b j₁ x = blockSum block a b j₂ x}

/-- Single hyperplane section `{x ∈ [0, 1]^m | ∑ a_i x_i = c}` from Theorem 1.3. -/
def hyperplaneSection {m : ℕ} (a : Fin m → ℝ) (c : ℝ) : Set (Fin m → ℝ) :=
  {x ∈ unitCube m | ∑ i, a i * x i = c}

/-- Weight `∑ a_i v_i` of a binary corner `v : Fin m → Bool`. -/
def cubeCornerWeight {m : ℕ} (a : Fin m → ℝ) (v : Fin m → Bool) : ℝ :=
  ∑ i, a i * (if v i then 1 else 0)

/-- The set of binary corners lying on the hyperplane `∑ a_i x_i = c`. -/
def binaryPointsOn {m : ℕ} (a : Fin m → ℝ) (c : ℝ) : Set (Fin m → Bool) :=
  {v | cubeCornerWeight a v = c}

/-- A cube edge `(u, v)` (oriented from `0` to `1` along one coordinate) strictly crossing
the hyperplane `∑ a_i x_i = c` upward (`cubeCornerWeight a u < c < cubeCornerWeight a v`;
coincides with all strictly crossing edges when `∀ i, 0 ≤ a i`). -/
def IsCrossingEdge {m : ℕ} (a : Fin m → ℝ) (c : ℝ) (u v : Fin m → Bool) : Prop :=
  (∃ i : Fin m, u i = false ∧ v = Function.update u i true) ∧
    cubeCornerWeight a u < c ∧ c < cubeCornerWeight a v

/-- A matching of strictly crossing cube edges: pairwise endpoint-disjoint crossing edges. -/
def IsCrossingMatching {m : ℕ} (a : Fin m → ℝ) (c : ℝ)
    (M : Finset ((Fin m → Bool) × (Fin m → Bool))) : Prop :=
  (∀ e ∈ M, IsCrossingEdge a c e.1 e.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- Maximum size `ν` of a matching of strictly crossing cube edges. -/
noncomputable def maxCrossingMatching {m : ℕ} (a : Fin m → ℝ) (c : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ M, IsCrossingMatching a c M ∧ M.card = k}

/-- An admissible single-hyperplane cube section as in Theorem 1.3. -/
def IsAdmissibleHyperplaneSection {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  2 ≤ m ∧ ∃ (a : Fin m → ℝ) (c : ℝ),
    (∀ i, 0 < a i) ∧ K = hyperplaneSection a c ∧ AttainsEndpoints K

/-- Either a unit segment `[0, 1]` (`m = 1`) or an admissible hyperplane section as in Theorem 1.3. -/
def IsSectionOrSegment {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  (m = 1 ∧ K = unitCube m) ∨ IsAdmissibleHyperplaneSection K

/-- A uniform simple hyperplane section `∑_{i=1}^m x_i = k + θ` with `m ≥ 3`,
`1 ≤ k ≤ m - 2`, `0 < θ < 1` as in Theorem 1.4. -/
def IsUniformSimpleSection {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  3 ≤ m ∧ ∃ (k : ℕ) (θ : ℝ),
    1 ≤ k ∧ k ≤ m - 2 ∧ 0 < θ ∧ θ < 1 ∧
      K = hyperplaneSection (fun _ => 1) ((k : ℝ) + θ)

/-- Either a unit segment `[0, 1]` or a uniform simple hyperplane section as in Theorem 1.4. -/
def IsUniformSectionOrSegment {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  (m = 1 ∧ K = unitCube m) ∨ IsUniformSimpleSection K

/-- Linear map `T(x)_J = ∑_{i ∈ J} a_i x_i` of block sums in Theorem 1.5. -/
def blockSumMap {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin g → ℝ) where
  toFun x j := ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i
  map_add' x y := funext fun _ =>
    (Finset.sum_congr rfl fun i _ => mul_add (a i) (x i) (y i)).trans Finset.sum_add_distrib
  map_smul' r x := funext fun _ =>
    (Finset.sum_congr rfl fun i _ => mul_left_comm (a i) r (x i)).trans (Finset.mul_sum ..).symm

/-- The image box `Q = T([0, 1]^d)` in Theorem 1.5. -/
def blockSumBox {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) : Set (Fin g → ℝ) :=
  blockSumMap block a '' unitCube d

/-- Positive block weights normalized so that `max_{i ∈ J} a_i = 1` in each block `J`. -/
def HasNormalizedBlockWeights {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧
    ∀ j : Fin g, (∃ i, block i = j ∧ a i = 1) ∧ ∀ i, block i = j → a i ≤ 1

/-- `Y` contains a translate of the axis-parallel unit cube `[0, 1]^g` in block coordinates. -/
def ContainsUnitCubeTranslate {g : ℕ} (Y : Set (Fin g → ℝ)) : Prop :=
  ∃ t₀ : Fin g → ℝ, (fun y => t₀ + y) '' unitCube g ⊆ Y

/-- The convex block-sum section `K = [0, 1]^d ∩ T⁻¹(Y)` from Theorem 1.5. -/
def convexBlockSection {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (Y : Set (Fin g → ℝ)) : Set (Fin d → ℝ) :=
  unitCube d ∩ (blockSumMap block a) ⁻¹' Y

end CubeModels

namespace Paper

/-- **Theorem 1.1:** For any finite-dimensional real normed space `E` and any real polytope
`K ⊆ E` with `1 ≤ affineDim K` and `(facetDirections K).ncard ≤ affineDim K + 2`,
`illuminationNumber K ≤ 2 ^ (affineDim K)`, with equality iff `IsParallelotope K`. -/
theorem theorem_1_1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hdir : (facetDirections K).ncard ≤ affineDim K + 2) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry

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
      Illuminates K (Set.range w) := by
  sorry

/-- **Theorem 1.2:** For `1 ≤ g`, a surjective block partition `block : Fin m → Fin g`,
positive weights `a : Fin m → ℝ`, offsets `b : Fin g → ℝ`, and endpoint attainment
`AttainsEndpoints (commonValueSection block a b)`, `affineDim K = m - g + 1` and
`illuminationNumber K ≤ 2 ^ (m - g + 1)`, with equality iff `IsParallelotope K`. -/
theorem theorem_1_2
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b)) :
    affineDim (commonValueSection block a b) = m - g + 1 ∧
      illuminationNumber (commonValueSection block a b) ≤ 2 ^ (m - g + 1) ∧
      (illuminationNumber (commonValueSection block a b) = 2 ^ (m - g + 1) ↔
        IsParallelotope (commonValueSection block a b)) := by
  sorry

/-- **Theorem 1.3, exact count and antipodality:** For `2 ≤ m`, positive weights
`a : Fin m → ℝ`, real threshold `c`, and `AttainsEndpoints (hyperplaneSection a c)`,
`illuminationNumber (hyperplaneSection a c) = (binaryPointsOn a c).ncard + maxCrossingMatching a c`
and `hyperplaneSection a c` has that many pairwise antipodal vertices. -/
theorem theorem_1_3
    {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (c : ℝ)
    (hEnd : AttainsEndpoints (hyperplaneSection a c)) :
    illuminationNumber (hyperplaneSection a c) =
        (binaryPointsOn a c).ncard + maxCrossingMatching a c ∧
      ∃ A : Finset (Fin m → ℝ),
        A.card = (binaryPointsOn a c).ncard + maxCrossingMatching a c ∧
        (∀ x ∈ A, IsVertex (hyperplaneSection a c) x) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal (hyperplaneSection a c) x y) := by
  sorry

/-- **Theorem 1.3, product multiplicativity:** For any finite family `F : ∀ j : Fin r, Set (Fin (m j) → ℝ)`
satisfying `∀ j, IsSectionOrSegment (F j)`,
`illuminationNumber (Set.pi Set.univ F) = ∏ j : Fin r, illuminationNumber (F j)`. -/
theorem theorem_1_3_products
    {r : ℕ} (m : Fin r → ℕ) (F : ∀ j : Fin r, Set (Fin (m j) → ℝ))
    (hF : ∀ j, IsSectionOrSegment (F j)) :
    illuminationNumber (Set.pi Set.univ F) = ∏ j : Fin r, illuminationNumber (F j) := by
  sorry

/-- **Theorem 1.4, local simplicity splitting:** For any finite-dimensional real normed space `E`
and any real polytope `K ⊆ E` with `1 ≤ affineDim K`, `IsThreeLevel K`, `HasParallelMates K`,
and a simple vertex whose edge neighbors are all simple, `IsAffineProductOf IsSectionOrSegment K`
and `illuminationNumber K ≤ 2 ^ (affineDim K)`, with equality iff `IsParallelotope K`. -/
theorem theorem_1_4_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hLocal : ∃ v, IsSimpleVertex K v ∧ ∀ u, IsEdgeNeighbor K v u → IsSimpleVertex K u) :
    IsAffineProductOf IsSectionOrSegment K ∧
      illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry

/-- **Theorem 1.4, global simplicity:** For any finite-dimensional real normed space `E`
and any real polytope `K ⊆ E` with `1 ≤ affineDim K`, `IsThreeLevel K`, `HasParallelMates K`,
and every vertex of `K` simple, `IsAffineProductOf IsUniformSectionOrSegment K`. -/
theorem theorem_1_4_global
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hSimple : ∀ v, IsVertex K v → IsSimpleVertex K v) :
    IsAffineProductOf IsUniformSectionOrSegment K := by
  sorry

/-- **Theorem 1.4, exact count for uniform simple factors:** For `3 ≤ m`, `1 ≤ k`, `k ≤ m - 2`,
`0 < θ`, and `θ < 1`,
`illuminationNumber (hyperplaneSection (fun _ : Fin m => (1 : ℝ)) ((k : ℝ) + θ)) = min (Nat.choose m k) (Nat.choose m (k + 1))`. -/
theorem theorem_1_4_uniform_count
    {m k : ℕ} {θ : ℝ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    illuminationNumber (hyperplaneSection (fun _ : Fin m => (1 : ℝ)) ((k : ℝ) + θ)) =
      min (Nat.choose m k) (Nat.choose m (k + 1)) := by
  sorry

/-- **Theorem 1.5:** For `1 ≤ d`, `1 ≤ g`, a surjective block partition `block : Fin d → Fin g`,
weights `a : Fin d → ℝ` satisfying `HasNormalizedBlockWeights block a`, and `Y ⊆ blockSumBox block a`
that is compact, convex, and satisfies `ContainsUnitCubeTranslate Y`, `K = convexBlockSection block a Y`
satisfies `IsConvexBody K`, `affineDim K = d`, `illuminationNumber K ≤ 2 ^ d`,
`illuminationNumber K = 2 ^ d ↔ Y = blockSumBox block a`, and when `Y ≠ blockSumBox block a`
there is an omitted corner `v₀` and `2^d - 1` strictly inward directions illuminating `K`. -/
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
          Illuminates (convexBlockSection block a Y) (Set.range w)) := by
  sorry

end Paper

end SlabsIllumination
