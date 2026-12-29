-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hadwiger Illumination with at Most `d + 2` Facet Directions (v2) — Comparison Statements

Self-contained definitions and 35 comparison statements matching the theorems in
`SlabsIllumination.Paper.Statements` (Theorems 1.1–1.5) and
`SlabsIllumination.Paper.StatementsV2` (Theorems 1.6–1.23 and 25.4, 27.2, 28.2).
The theorem proofs below are intentionally left open for comparison with
`RegistrySolution` via `lake comparator`.
-/

@[expose] public section
namespace SlabsIllumination
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable def affineDim (K : Set E) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ K)
def IlluminatesBy (K : Set E) (v x : E) : Prop :=
  ∃ s : ℝ, 0 < s ∧ x + s • v ∈ intrinsicInterior ℝ K
def Illuminates (K : Set E) (V : Set E) : Prop :=
  ∀ x ∈ intrinsicFrontier ℝ K, ∃ v ∈ V, IlluminatesBy K v x
open scoped Classical in
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  if (intrinsicFrontier ℝ K).Nonempty then
    sInf {n : ℕ | ∃ V : Finset E, V.card ≤ n ∧ Illuminates K (V : Set E)}
  else 1
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ K.Nonempty
def IsParallelotope (K : Set E) : Prop :=
  ∃ e : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E,
    Function.Injective e ∧ e '' unitCube (affineDim K) = K
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)
def IsVertex (K : Set E) (v : E) : Prop :=
  v ∈ Set.extremePoints ℝ K
def IsFacet (K : Set E) (F : Set E) : Prop :=
  F ⊆ K ∧ F.Nonempty ∧ F ≠ K ∧
    (∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ F = {x ∈ K | φ x = 0}) ∧
    affineDim F + 1 = affineDim K
def facetDirections (K : Set E) : Set (Submodule ℝ E) :=
  {W | ∃ F, IsFacet K F ∧ vectorSpan ℝ F = W}
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧
    ∃ ℓ : E →ₗ[ℝ] ℝ, (∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y) ∧ ℓ x < ℓ y
def IsEdge (K : Set E) (e : Set E) : Prop :=
  e ⊆ K ∧ e.Nonempty ∧
    (∃ φ : E →ᵃ[ℝ] ℝ, (∀ x ∈ K, 0 ≤ φ x) ∧ e = {x ∈ K | φ x = 0}) ∧
    affineDim e = 1
def IsEdgeNeighbor (K : Set E) (v u : E) : Prop :=
  IsVertex K v ∧ IsVertex K u ∧ v ≠ u ∧ ∃ e, IsEdge K e ∧ v ∈ e ∧ u ∈ e
def IsThreeLevel (K : Set E) : Prop :=
  ∀ F, IsFacet K F → ∀ φ : E →ᵃ[ℝ] ℝ,
    (∀ x ∈ K, 0 ≤ φ x) → F = {x ∈ K | φ x = 0} →
    (φ '' {v | IsVertex K v}).ncard ≤ 3
def HasParallelMates (K : Set E) : Prop :=
  ∀ F, IsFacet K F → ∃ F', IsFacet K F' ∧ F' ≠ F ∧ vectorSpan ℝ F' = vectorSpan ℝ F
def IsSimpleVertex (K : Set E) (v : E) : Prop :=
  IsVertex K v ∧ {F | IsFacet K F ∧ v ∈ F}.ncard = affineDim K
def IsDirectionHeight (K : Set E) (W : Submodule ℝ E) (h : E →ᵃ[ℝ] ℝ) : Prop :=
  h '' K = Set.Icc (0 : ℝ) 1 ∧
    ∀ F, IsFacet K F → vectorSpan ℝ F = W → ∃ c : ℝ, ∀ x ∈ F, h x = c
noncomputable def heightCoordMatrix (K : Set E) {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ (vectorSpan ℝ K))
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (σ : Fin d → Fin k) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (h (σ i)).linear (B j)
def IsAffineProductOf (P : ∀ {m : ℕ}, Set (Fin m → ℝ) → Prop) (K : Set E) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℕ) (F : ∀ j : Fin r, Set (Fin (m j) → ℝ)),
    (∀ j, P (F j)) ∧
    ∃ e : ((j : Fin r) → Fin (m j) → ℝ) →ᵃ[ℝ] E,
      Set.InjOn e (affineSpan ℝ (Set.pi Set.univ F)) ∧
      e '' Set.pi Set.univ F = K
end General
section CubeModels
def cornerVec {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i => if v i then 1 else 0
def IsStrictlyInwardAtCorner {d : ℕ} (v : Fin d → Bool) (w : Fin d → ℝ) : Prop :=
  ∀ i, if v i then w i < 0 else 0 < w i
def unitIntervalExcess (t : ℝ) : ℝ :=
  max (-t) (t - 1)
def AttainsEndpoints {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  ∀ i : Fin m, (∃ x ∈ K, x i = 0) ∧ (∃ x ∈ K, x i = 1)
def blockSum {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    (j : Fin g) (x : Fin m → ℝ) : ℝ :=
  b j + ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i
def commonValueSection {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ) :
    Set (Fin m → ℝ) :=
  {x ∈ unitCube m | ∀ j₁ j₂, blockSum block a b j₁ x = blockSum block a b j₂ x}
def hyperplaneSection {m : ℕ} (a : Fin m → ℝ) (c : ℝ) : Set (Fin m → ℝ) :=
  {x ∈ unitCube m | ∑ i, a i * x i = c}
def cubeCornerWeight {m : ℕ} (a : Fin m → ℝ) (v : Fin m → Bool) : ℝ :=
  ∑ i, a i * (if v i then 1 else 0)
def binaryPointsOn {m : ℕ} (a : Fin m → ℝ) (c : ℝ) : Set (Fin m → Bool) :=
  {v | cubeCornerWeight a v = c}
def IsCrossingEdge {m : ℕ} (a : Fin m → ℝ) (c : ℝ) (u v : Fin m → Bool) : Prop :=
  (∃ i : Fin m, u i = false ∧ v = Function.update u i true) ∧
    cubeCornerWeight a u < c ∧ c < cubeCornerWeight a v
def IsCrossingMatching {m : ℕ} (a : Fin m → ℝ) (c : ℝ)
    (M : Finset ((Fin m → Bool) × (Fin m → Bool))) : Prop :=
  (∀ e ∈ M, IsCrossingEdge a c e.1 e.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
noncomputable def maxCrossingMatching {m : ℕ} (a : Fin m → ℝ) (c : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ M, IsCrossingMatching a c M ∧ M.card = k}
def IsAdmissibleHyperplaneSection {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  2 ≤ m ∧ ∃ (a : Fin m → ℝ) (c : ℝ),
    (∀ i, 0 < a i) ∧ K = hyperplaneSection a c ∧ AttainsEndpoints K
def IsSectionOrSegment {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  (m = 1 ∧ K = unitCube m) ∨ IsAdmissibleHyperplaneSection K
def IsUniformSimpleSection {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  3 ≤ m ∧ ∃ (k : ℕ) (θ : ℝ),
    1 ≤ k ∧ k ≤ m - 2 ∧ 0 < θ ∧ θ < 1 ∧
      K = hyperplaneSection (fun _ => 1) ((k : ℝ) + θ)
def IsUniformSectionOrSegment {m : ℕ} (K : Set (Fin m → ℝ)) : Prop :=
  (m = 1 ∧ K = unitCube m) ∨ IsUniformSimpleSection K
def blockSumMap {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin g → ℝ) where
  toFun x j := ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i
  map_add' x y := funext fun _ =>
    (Finset.sum_congr rfl fun i _ => mul_add (a i) (x i) (y i)).trans Finset.sum_add_distrib
  map_smul' r x := funext fun _ =>
    (Finset.sum_congr rfl fun i _ => mul_left_comm (a i) r (x i)).trans (Finset.mul_sum ..).symm
def blockSumBox {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) : Set (Fin g → ℝ) :=
  blockSumMap block a '' unitCube d
def HasNormalizedBlockWeights {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) : Prop :=
  (∀ i, 0 < a i) ∧
    ∀ j : Fin g, (∃ i, block i = j ∧ a i = 1) ∧ ∀ i, block i = j → a i ≤ 1
def ContainsUnitCubeTranslate {g : ℕ} (Y : Set (Fin g → ℝ)) : Prop :=
  ∃ t₀ : Fin g → ℝ, (fun y => t₀ + y) '' unitCube g ⊆ Y
def convexBlockSection {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (Y : Set (Fin g → ℝ)) : Set (Fin d → ℝ) :=
  unitCube d ∩ (blockSumMap block a) ⁻¹' Y
end CubeModels
end SlabsIllumination
noncomputable section
namespace SlabsIllumination
section Carriers
def centeredCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}
def centeredCorner {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i => if v i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
def centeredCubeFace {d : ℕ} (fix : Fin d → Option Bool) : Set (Fin d → ℝ) :=
  {x ∈ centeredCube d | ∀ i b, fix i = some b → x i = if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)}
def faceFreeDim {d : ℕ} (fix : Fin d → Option Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => fix i = none).card
def cornerOnFace {d : ℕ} (fix : Fin d → Option Bool) (v : Fin d → Bool) : Prop :=
  ∀ i b, fix i = some b → v i = b
def linCol {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (i : Fin d) : Fin r → ℝ :=
  A (Pi.single i (1 : ℝ))
def IsColumnBasis {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d)) : Prop :=
  B.card = r ∧ LinearIndependent ℝ (fun i : B => linCol A i.1)
def basisBox {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d)) :
    Set (Fin r → ℝ) :=
  {y | ∃ t : Fin d → ℝ, (∀ i ∈ B, |t i| ≤ (1 / 2 : ℝ)) ∧ y = ∑ i ∈ B, t i • linCol A i}
def carrierBody {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ)) :
    Set (Fin d → ℝ) :=
  centeredCube d ∩ A ⁻¹' Y
def ScaledBasisBoxContained {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ) (lam : ℝ) : Prop :=
  ∀ B : Finset (Fin d), IsColumnBasis A B → ∀ z ∈ basisBox A B, c + lam • z ∈ Y
def BasisBoxContained {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ) : Prop :=
  ScaledBasisBoxContained A Y c 1
def IsAxisParallelBox {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ a b : Fin d → ℝ, K = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}
open scoped Classical in
noncomputable def faceHitNumber {d : ℕ} (X : Set (Fin d → ℝ)) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, (X ∩ centeredCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}
def IsMissingMeetingEdge {d : ℕ} (K : Set (Fin d → ℝ)) (u v : Fin d → Bool) : Prop :=
  (∃ i : Fin d, u i = false ∧ v = Function.update u i true) ∧
    centeredCorner u ∉ K ∧ centeredCorner v ∉ K ∧
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      ((1 - t) • centeredCorner u + t • centeredCorner v) ∈ K
def IsMissingEdgeMatching {d : ℕ} (K : Set (Fin d → ℝ))
    (M : Finset ((Fin d → Bool) × (Fin d → Bool))) : Prop :=
  (∀ e ∈ M, IsMissingMeetingEdge K e.1 e.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)
open scoped Classical in
noncomputable def maxMissingEdgeMatching {d : ℕ} (K : Set (Fin d → ℝ)) : ℕ :=
  sSup {k : ℕ | ∃ M, IsMissingEdgeMatching K M ∧ M.card = k}
def IsDoubledSmallRankCarrier {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ (r : ℕ) (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ),
    1 ≤ r ∧ r ≤ d ∧ r ≤ 2 ∧ Function.Surjective A ∧
    IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
    c ∈ A '' interior (centeredCube d) ∧
    ScaledBasisBoxContained A Y c 2 ∧ K = carrierBody A Y
end Carriers
section SlabsAndRounding
def unitIntervalDist (t : ℝ) : ℝ :=
  max 0 (unitIntervalExcess t)
def slabCubeBody {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Set (Fin d → ℝ) :=
  {x ∈ unitCube d | ∀ i, f i x ∈ Set.Icc (0 : ℝ) 1}
def slabCoeff {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (i : Fin m) (j : Fin d) : ℝ :=
  (f i).linear (Pi.single j (1 : ℝ))
def IsNormalizedSlabCube {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  1 ≤ d ∧ (interior (slabCubeBody f)).Nonempty ∧
    AttainsEndpoints (slabCubeBody f) ∧
    ∀ i : Fin m, (∃ x ∈ slabCubeBody f, f i x = 0) ∧ (∃ x ∈ slabCubeBody f, f i x = 1)
def colSumAbs {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  ∑ i : Fin m, |M i j|
noncomputable def roundWeight (L : ℝ) : ℝ :=
  (max (0 : ℝ) (Real.sqrt L - 1)) ^ 2
noncomputable def roundColWeight {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  roundWeight (colSumAbs M j)
open scoped Classical in
noncomputable def roundW {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (J : Finset (Fin d)) : ℝ :=
  sSup {x : ℝ | ∃ S : Finset (Fin d), S ⊆ J ∧ S.card ≤ m - 1 ∧
    LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) ∧
    x = ∑ j ∈ S, roundColWeight M j}
def colTwoLargest {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  if h1 : m = 0 then 0
  else if m = 1 then |M ⟨0, Nat.pos_of_ne_zero h1⟩ j|
  else sSup {x : ℝ | ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ x = |M i₁ j| + |M i₂ j|}
open scoped Classical in
def roundWExcl {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  sSup (insert (0 : ℝ) {x : ℝ | ∃ S : Finset (Fin d), j ∉ S ∧ S.card + 1 < m ∧
    LinearIndependent ℝ (fun k : (insert j S : Finset (Fin d)) => fun i : Fin m => M i k.1) ∧
    x = ∑ ℓ ∈ S, roundColWeight M ℓ})
noncomputable def scaledSlabMatrix {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => slabCoeff f i j / t i
def HasPerRowWitness {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, ∃ z ∈ slabCubeBody f, ∀ k : Fin m, k ≠ i → t k ≤ f k z ∧ f k z ≤ 1 - t k
def HasCommonWitness {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ) : Prop :=
  ∃ z ∈ slabCubeBody f, ∀ k : Fin m, t k ≤ f k z ∧ f k z ≤ 1 - t k
def boolHammingDist {d : ℕ} (u v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => u i ≠ v i).card
def unitCubeFace {d : ℕ} (fix : Fin d → Option Bool) : Set (Fin d → ℝ) :=
  {x ∈ unitCube d | ∀ i b, fix i = some b → x i = if b then (1 : ℝ) else 0}
open scoped Classical in
noncomputable def unitCubeFaceHitNumber {d : ℕ} (K : Set (Fin d → ℝ)) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, (K ∩ unitCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}
open scoped Classical in
noncomputable def unitCubeFaceHitNumberLt {d : ℕ} (K : Set (Fin d → ℝ)) (r : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, faceFreeDim fix < r → (K ∩ unitCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}
end SlabsAndRounding
section MovingIntervals
def movingIntervalsBody {d' m : ℕ} (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ) :
    Set ((Fin d' → ℝ) × ℝ) :=
  {p | p.1 ∈ unitCube d' ∧ ∀ i, L i p.1 ≤ p.2 ∧ p.2 ≤ L i p.1 + s i}
def IsNormalizedMovingIntervals {d' m : ℕ} (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (s : Fin m → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧ (interior (movingIntervalsBody L s)).Nonempty ∧
    (∀ j : Fin d', (∃ p ∈ movingIntervalsBody L s, p.1 j = 0) ∧
      (∃ p ∈ movingIntervalsBody L s, p.1 j = 1)) ∧
    (∀ i : Fin m, (∃ p ∈ movingIntervalsBody L s, p.2 = L i p.1) ∧
      (∃ p ∈ movingIntervalsBody L s, p.2 = L i p.1 + s i))
def intervalSlope {d' m : ℕ} (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (i : Fin m) (j : Fin d') : ℝ :=
  (L i).linear (Pi.single j (1 : ℝ))
def intervalSpread {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (j : Fin d') : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => intervalSlope L i j) -
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => intervalSlope L i j)
def intervalMinLen {m : ℕ} [NeZero m] (s : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ s
def intervalGap {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (x : Fin d' → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => L i x) -
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => L i x + s i)
open scoped Classical in
noncomputable def flatCornerCount {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (s : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun v : Fin d' → Bool => intervalGap L s (cornerVec v) = 0).card
open scoped Classical in
noncomputable def posCornerCount {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (s : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun v : Fin d' → Bool => 0 < intervalGap L s (cornerVec v)).card
def IntervalColsIndep {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (F : Finset (Fin d')) : Prop :=
  LinearIndependent ℝ (fun j : F => fun i : Fin m => intervalSlope L i j.1 - intervalSlope L 0 j.1)
end MovingIntervals
end SlabsIllumination
noncomputable section
open Finset SlabsIllumination
namespace Networks
structure Net (V E : Type) where
  left : E → V
  right : E → V
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
def FullRange (K : Set (E → ℝ)) : Prop :=
  ∀ e, (∃ x ∈ K, x e = 0) ∧ (∃ y ∈ K, y e = 1)
attribute [local instance 2000] NormedField.toNormedSpace in
def Hadwiger (K : Set (E → ℝ)) (d : ℕ) : Prop :=
  illuminationNumber K ≤ 2^d ∧ (illuminationNumber K = 2^d ↔ IsParallelotope K)
def Proper (S : Finset V) : Prop := S.Nonempty ∧ S ≠ univ
def floorVec (b : V → ℝ) (v : V) : ℕ := ⌊b v⌋₊
def frac (b : V → ℝ) (v : V) : ℝ := b v - floorVec b v
def terminals (b : V → ℝ) : Finset V := univ.filter fun v => 0 < frac b v
def rounded (b : V → ℝ) (B : Finset V) (v : V) : ℕ :=
  floorVec b v + if v ∈ B then 1 else 0
def boundary (k : ℕ) (B : Finset V) : Finset V → ZMod 2 :=
  fun J => if J.card + 1 = k ∧ J ⊆ B then 1 else 0
namespace Net
variable (G : Net V E)
def Loopless : Prop := ∀ e, G.left e ≠ G.right e
def Crosses (S : Finset V) (e : E) : Prop := ¬ (G.left e ∈ S ↔ G.right e ∈ S)
def Connects (T : Finset E) : Prop :=
  ∀ S : Finset V, Proper S → ∃ e ∈ T, G.Crosses S e
def Connected : Prop := G.Connects univ
def Tree (T : Finset E) : Prop := G.Connects T ∧ T.card + 1 = Fintype.card V
def Packing (t : ℝ) : Prop :=
  ∃ w : Finset E → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, w T ≠ 0 → G.Tree T) ∧
    (∑ T, w T) = t ∧ ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1
def share (x : E → ℝ) (e : E) (v : V) : ℝ :=
  (if G.left e = v then x e else 0) + (if G.right e = v then 1 - x e else 0)
def total (x : E → ℝ) (v : V) : ℝ := ∑ e, G.share x e v
def body (b : V → ℝ) : Set (E → ℝ) :=
  {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ G.total x = b}
def Valid (b : V → ℝ) : Prop :=
  2 ≤ Fintype.card V ∧ 1 ≤ Fintype.card E ∧ G.Loopless ∧ G.Connected ∧
    FullRange (G.body b)
def head (o : E → Bool) (e : E) : V := if o e then G.left e else G.right e
def indeg (o : E → Bool) (v : V) : ℕ := (univ.filter fun e => G.head o e = v).card
def Respects (o : E → Bool) (x : E → ℝ) : Prop :=
  ∀ e, (x e = 0 → o e = false) ∧ (x e = 1 → o e = true)
def Realizes (c : V → ℕ) (x : E → ℝ) : Prop :=
  ∃ o : E → Bool, G.indeg o = c ∧ Respects o x
def capacity (S : Finset V) : ℕ :=
  (univ.filter fun e => G.left e ∈ S ∨ G.right e ∈ S).card
def allowed (x : E → ℝ) (S : Finset V) : ℕ :=
  (univ.filter fun e => (G.left e ∈ S ∧ x e ≠ 0) ∨ (G.right e ∈ S ∧ x e ≠ 1)).card
def Usable (c : V → ℕ) : Prop :=
  ∀ S : Finset V, Proper S → (∑ v ∈ S, c v) < G.capacity S
def dim (G : Net V E) : ℕ := Fintype.card E + 1 - Fintype.card V
def Adj (x y : V) : Prop :=
  ∃ e, (G.left e = x ∧ G.right e = y) ∨ (G.left e = y ∧ G.right e = x)
def NoAlternation (f : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ ⦃i j k l : V⦄, f i < f j → f j < f k → f k < f l → G.Adj i k → G.Adj j l → False
def TerminalDisconnected (D C : Finset V) : Prop :=
  C ⊆ D ∧ ∃ W : Finset V, (C ∩ W).Nonempty ∧ (C \ W).Nonempty ∧
    ∀ e, G.Crosses W e → G.left e ∈ D \ C ∨ G.right e ∈ D \ C
def options (b : V → ℝ) (k : ℕ) (A : Finset V) : Finset (Finset V) := by
  classical
  exact (A.powersetCard k).filter (fun B => G.Usable (rounded b B))
def SpansBoundaries (k : ℕ) (R F : Finset (Finset V)) : Prop :=
  ∀ B ∈ F, boundary k B ∈ Submodule.span (ZMod 2) ((boundary k) '' (R : Set (Finset V)))
def BoundaryBasis (k : ℕ) (R F : Finset (Finset V)) : Prop :=
  R ⊆ F ∧ LinearIndependent (ZMod 2) (fun B : ↥R => boundary k B.val) ∧ SpansBoundaries k R F
def Covers (b : V → ℝ) (F : Finset (Finset V)) : Prop :=
  ∀ p ∈ G.body b, ∃ B ∈ F, G.Realizes (rounded b B) p
def Few (b : V → ℝ) : Prop :=
  (terminals b).card ≤ 5 ∨ (terminals b).card = 6 ∧
    ∃ i ∈ terminals b, ∃ j ∈ terminals b, frac b i ≠ frac b j
end Net
open scoped Real in
def pMoment (t : ℝ) : ℝ :=
  (∫ u : ℝ in -Real.pi..Real.pi, |Real.cos (u / ((2 : ℕ) : ℝ))| ^ t) / (((2 : ℕ) : ℝ) * Real.pi)
def heightRelations {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (K : Set E) (h : Fin m → (E →ᵃ[ℝ] ℝ)) :
    Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ {c | ∃ b : ℝ, ∀ x ∈ K, ∑ j, c j * h j x = b}
end Networks
end
section
attribute [local instance 2000] NormedField.toNormedSpace
namespace SlabsIllumination.Paper
open SlabsIllumination
theorem theorem_1_1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hdir : (facetDirections K).ncard ≤ affineDim K + 2) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry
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
theorem theorem_1_2
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b)) :
    affineDim (commonValueSection block a b) = m - g + 1 ∧
      illuminationNumber (commonValueSection block a b) ≤ 2 ^ (m - g + 1) ∧
      (illuminationNumber (commonValueSection block a b) = 2 ^ (m - g + 1) ↔
        IsParallelotope (commonValueSection block a b)) := by
  sorry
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
theorem theorem_1_3_products
    {r : ℕ} (m : Fin r → ℕ) (F : ∀ j : Fin r, Set (Fin (m j) → ℝ))
    (hF : ∀ j, IsSectionOrSegment (F j)) :
    illuminationNumber (Set.pi Set.univ F) = ∏ j : Fin r, illuminationNumber (F j) := by
  sorry
theorem theorem_1_4_local
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hLocal : ∃ v, IsSimpleVertex K v ∧ ∀ u, IsEdgeNeighbor K v u → IsSimpleVertex K u) :
    IsAffineProductOf IsSectionOrSegment K ∧
      illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  sorry
theorem theorem_1_4_global
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hSimple : ∀ v, IsVertex K v → IsSimpleVertex K v) :
    IsAffineProductOf IsUniformSectionOrSegment K := by
  sorry
theorem theorem_1_4_uniform_count
    {m k : ℕ} {θ : ℝ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    illuminationNumber (hyperplaneSection (fun _ : Fin m => (1 : ℝ)) ((k : ℝ) + θ)) =
      min (Nat.choose m k) (Nat.choose m (k + 1)) := by
  sorry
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
end SlabsIllumination.Paper
end
noncomputable section
open scoped Classical
open Networks Networks.Net
namespace SlabsIllumination.Paper
open SlabsIllumination Networks Networks.Net
theorem theorem_1_6 {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    ((∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (carrierBody A Y) (Set.range w)) ∧
     illuminationNumber (carrierBody A Y) ≤ 2 ^ d) ∧
    (illuminationNumber (carrierBody A Y) = 2 ^ d ↔ IsAxisParallelBox (carrierBody A Y)) ∧
    (∀ fix : Fin d → Option Bool, Disjoint (carrierBody A Y) (centeredCubeFace fix) →
      (∀ i, (fix i).isSome →
        c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d ∧
        c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d) →
      (∃ w : {v : Fin d → Bool // ¬ cornerOnFace fix v} → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
        Illuminates (carrierBody A Y) (Set.range w)) ∧
      illuminationNumber (carrierBody A Y) ≤ 2 ^ d - 2 ^ faceFreeDim fix) ∧
    ((c = 0 ∨ Y ⊆ A '' centeredCube d) →
      (∀ fix : Fin d → Option Bool, Disjoint (carrierBody A Y) (centeredCubeFace fix) →
        (∃ w : {v : Fin d → Bool // ¬ cornerOnFace fix v} → (Fin d → ℝ),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates (carrierBody A Y) (Set.range w)) ∧
        illuminationNumber (carrierBody A Y) ≤ 2 ^ d - 2 ^ faceFreeDim fix) ∧
      (illuminationNumber (carrierBody A Y) = 2 ^ d ↔ carrierBody A Y = centeredCube d)) := by
  sorry
theorem theorem_1_7_exact {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hdouble : ScaledBasisBoxContained A Y c 2) :
    illuminationNumber (carrierBody A Y) = faceHitNumber (carrierBody A Y) ∧
    (carrierBody A Y ≠ centeredCube d → illuminationNumber (carrierBody A Y) < 2 ^ d) := by
  sorry
theorem theorem_1_7_sharp {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (A : (Fin (2 * r) → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ)),
      Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
      (0 : Fin r → ℝ) ∈ A '' interior (centeredCube (2 * r)) ∧
      ScaledBasisBoxContained A Y 0 lam ∧
      illuminationNumber (carrierBody A Y) = 3 ^ r ∧
      faceHitNumber (carrierBody A Y) = 2 ^ r := by
  sorry
theorem theorem_1_8_bounds {d : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin 1 → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin 1 → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    illuminationNumber (carrierBody A Y) ≤ (d + 1) * faceHitNumber (carrierBody A Y) ∧
    ((c = 0 ∨ Y ⊆ A '' centeredCube d) →
      (illuminationNumber (carrierBody A Y) : ℝ) ≤
        (1 + (d : ℝ) / ((d : ℝ) + 2)) * (faceHitNumber (carrierBody A Y) : ℝ)) := by
  sorry
theorem theorem_1_8_sharp {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    (∀ d : ℕ, 1 ≤ d →
      ∃ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (Y : Set (Fin 1 → ℝ)) (c : Fin 1 → ℝ),
        Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
        c ∈ A '' interior (centeredCube d) ∧ ScaledBasisBoxContained A Y c lam ∧
        0 < faceHitNumber (carrierBody A Y) ∧
        illuminationNumber (carrierBody A Y) = (d + 1) * faceHitNumber (carrierBody A Y)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ (A : (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (Y : Set (Fin 1 → ℝ)),
        Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
        (0 : Fin 1 → ℝ) ∈ A '' interior (centeredCube (2 * m)) ∧
        ScaledBasisBoxContained A Y 0 lam ∧
        0 < faceHitNumber (carrierBody A Y) ∧
        (illuminationNumber (carrierBody A Y) : ℝ) / (faceHitNumber (carrierBody A Y) : ℝ) =
          2 - 1 / ((m : ℝ) + 1) ∧
        ∀ r : ℕ, 1 ≤ r →
          let Ar : (Fin (r * (2 * m)) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
            { toFun := fun x j => A (fun k => x (finProdFinEquiv (j, k))) 0
              map_add' := fun x y => by
                ext j
                have : (fun k => (x + y) (finProdFinEquiv (j, k))) =
                    (fun k => x (finProdFinEquiv (j, k))) + (fun k => y (finProdFinEquiv (j, k))) := rfl
                rw [this, map_add, Pi.add_apply, Pi.add_apply]
              map_smul' := fun t x => by
                ext j
                have : (fun k => (t • x) (finProdFinEquiv (j, k))) =
                    t • (fun k => x (finProdFinEquiv (j, k))) := rfl
                rw [this, map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply] }
          let Yr : Set (Fin r → ℝ) := {y | ∀ j : Fin r, (fun _ : Fin 1 => y j) ∈ Y}
          Function.Surjective Ar ∧ IsCompact Yr ∧ Convex ℝ Yr ∧ (interior Yr).Nonempty ∧
          (0 : Fin r → ℝ) ∈ Ar '' interior (centeredCube (r * (2 * m))) ∧
          ScaledBasisBoxContained Ar Yr 0 lam ∧
          0 < faceHitNumber (carrierBody Ar Yr) ∧
          (illuminationNumber (carrierBody Ar Yr) : ℝ) / (faceHitNumber (carrierBody Ar Yr) : ℝ) =
            (2 - 1 / ((m : ℝ) + 1)) ^ r) := by
  sorry
theorem corollary_1_9_count {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (hr2 : r ≤ 2)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hdouble : ScaledBasisBoxContained A Y c 2) :
    let K := carrierBody A Y
    let N := (Finset.univ.filter fun v : Fin d → Bool => centeredCorner v ∈ K).card
    let ν := maxMissingEdgeMatching K
    illuminationNumber K = N + ν ∧
    (r = 1 → ν = 0) ∧
    ∃ P : Finset (Fin d → ℝ), P.card = N + ν ∧
      (∀ x ∈ P, x ∈ K) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → AreAntipodal K x y) := by
  sorry
theorem corollary_1_9_products {k : ℕ} (d : Fin k → ℕ)
    (K : ∀ j : Fin k, Set (Fin (d j) → ℝ))
    (hK : ∀ j, IsDoubledSmallRankCarrier (K j)) :
    illuminationNumber (Set.pi Set.univ K) = ∏ j : Fin k, illuminationNumber (K j) := by
  sorry
theorem theorem_1_10 {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    (∀ S : Finset (Fin d → Bool),
      (∀ v ∈ S, centeredCorner v ∉ carrierBody A Y) →
      let Jv (v : Fin d → Bool) : Finset (Fin d) :=
        Finset.univ.filter fun i => Function.update v i (!v i) ∈ S
      let faceV (v : Fin d → Bool) : Fin d → Option Bool :=
        fun i => if i ∈ Jv v then none else some (v i)
      (∀ v ∈ S, Disjoint (carrierBody A Y) (centeredCubeFace (faceV v))) →
      (∀ v ∈ S, ∀ B : Finset (Fin d), IsColumnBasis A B → ∀ j ∈ B \ Jv v,
        ∀ u : Fin d → ℝ, (∀ i ∈ B ∩ Jv v, |u i| ≤ (1 / 2 : ℝ)) →
          c + (2 * centeredCorner v j) • linCol A j +
            ∑ i ∈ B ∩ Jv v, u i • linCol A i ∈ Y) →
      (∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
        Illuminates (carrierBody A Y) (Set.range w)) ∧
      illuminationNumber (carrierBody A Y) + S.card ≤ 2 ^ d) ∧
    ((∀ i : Fin d, c + linCol A i ∈ Y ∧ c - linCol A i ∈ Y) →
      (∀ S : Finset (Fin d → Bool),
        (∀ v ∈ S, centeredCorner v ∉ carrierBody A Y) →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) →
        ∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates (carrierBody A Y) (Set.range w)) ∧
      illuminationNumber (carrierBody A Y) +
        ((Finset.univ.filter fun v : Fin d → Bool =>
          centeredCorner v ∉ carrierBody A Y).card + 1) / 2 ≤ 2 ^ d) := by
  sorry
theorem theorem_1_11 :
    ∃ η : ℝ, 0 < η ∧
      ∀ {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsNormalizedSlabCube f →
        ((∀ i j, |slabCoeff f i j| ≤ 2 / 3 + η) ∨
          ((∀ i j, |slabCoeff f i j| < 1) ∧
            ∀ i j k, j ≠ k → |slabCoeff f i j| + |slabCoeff f i k| ≤ 1)) →
        illuminationNumber (slabCubeBody f) ≤ 2 ^ d ∧
        (illuminationNumber (slabCubeBody f) = 2 ^ d ↔ slabCubeBody f = unitCube d) ∧
        (slabCubeBody f ≠ unitCube d →
          ∀ v₀ : Fin d → Bool,
            (∀ (v : Fin d → Bool) (i : Fin 3),
              unitIntervalDist (f i (cornerVec v)) ≤
                max (unitIntervalDist (f 0 (cornerVec v₀)))
                  (max (unitIntervalDist (f 1 (cornerVec v₀)))
                    (unitIntervalDist (f 2 (cornerVec v₀))))) →
            ∃ w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ),
              (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
              Illuminates (slabCubeBody f) (Set.range w)) := by
  sorry
theorem theorem_1_12 {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (M : Fin 3 → ℝ) (hMpos : ∀ i, 0 < M i) (hMlt1 : ∀ i, M i < 1)
    (hMbound : ∀ i j, |slabCoeff f i j| ≤ M i)
    (hHyp : (∀ i, M i ≤ 8 / 11) ∨
      let R := fun i => (M i)⁻¹
      let Rmin := min (R 0) (min (R 1) (R 2))
      R 0 + R 1 + R 2 + Rmin > 6 - (Rmin - 1) / 20) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  sorry
theorem theorem_1_13 {d' : ℕ}
    (L : Fin 4 → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) :
    ((∀ j : Fin d', intervalSpread L j ≤ intervalMinLen s) →
      illuminationNumber (movingIntervalsBody L s) ≤ 2 ^ (d' + 1) ∧
      (illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) ↔
        IsParallelotope (movingIntervalsBody L s)) ∧
      illuminationNumber (movingIntervalsBody L s) +
        Nat.ceil ((posCornerCount L s : ℝ) / 6 + (flatCornerCount L s : ℝ) / 8) ≤ 2 ^ (d' + 1)) ∧
    ((∀ j : Fin d', intervalSpread L j < intervalMinLen s) →
      illuminationNumber (movingIntervalsBody L s) +
        (posCornerCount L s + flatCornerCount L s + 2) / 3 ≤ 2 ^ (d' + 1)) := by
  sorry
theorem theorem_1_14 {d' m : ℕ} (hm : 4 ≤ m) [NeZero m]
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : 2 * θ ≤ intervalMinLen s)
    (hθ2 : ∀ S : Finset (Fin m), S.card = m - 2 → θ * ∑ i ∈ S, (s i)⁻¹ ≤ 1)
    (hCrit : ∀ F : Finset (Fin d'), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * θ) :
    illuminationNumber (movingIntervalsBody L s) ≤ 2 ^ (d' + 1) ∧
    (illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) ↔
      IsParallelotope (movingIntervalsBody L s)) ∧
    illuminationNumber (movingIntervalsBody L s) +
      (posCornerCount L s + flatCornerCount L s) ≤ 2 ^ (d' + 1) := by
  sorry
theorem theorem_1_15 {d' m : ℕ} (hm : 5 ≤ m) [NeZero m]
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hUnit : intervalMinLen s = 1)
    (hIndiv : ∀ j : Fin d',
      intervalSpread L j ≤ 1 / ((m : ℝ) - 2) + 1 / (2 * ((m / 2 : ℕ) : ℝ)))
    (hSum : ∀ F : Finset (Fin d'), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤
        2 * (if m % 2 = 0 then (2 : ℝ) / (3 * ((m / 2 : ℕ) : ℝ) - 3)
             else (2 : ℝ) / (3 * ((m / 2 : ℕ) : ℝ) - 1))) :
    illuminationNumber (movingIntervalsBody L s) ≤ 2 ^ (d' + 1) ∧
    (illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) ↔
      IsParallelotope (movingIntervalsBody L s)) := by
  sorry
theorem theorem_1_16_round_stmt {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin d) ℝ) :
    (roundW M Finset.univ ≤ 1 →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1) ∧
    (roundW M Finset.univ < 1 →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) < 1) := by
  sorry
theorem theorem_1_16_sharp_stmt {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (Λ : Fin d → ℝ) (hΛ : ∀ j, 0 ≤ Λ j) :
    (∀ M : Matrix (Fin m) (Fin d) ℝ, (∀ j, colSumAbs M j ≤ Λ j) →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1) ↔
    (∀ S : Finset (Fin d), S.card ≤ min d (m - 1) →
      ∑ j ∈ S, roundWeight (Λ j) ≤ 1) := by
  sorry
theorem theorem_1_17_general {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t)
    (hW : roundW (scaledSlabMatrix f t) Finset.univ ≤ 1) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  sorry
theorem theorem_1_17_explicit {d m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f) :
    let ν : ℕ := min d (m - 1)
    ((∀ j : Fin d, ∑ i : Fin m, |slabCoeff f i j| ≤
        (1 + 1 / Real.sqrt (ν : ℝ)) ^ 2 / (max 2 (m - 1) : ℝ)) →
      (∃ w : (Fin d → Bool) → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
        Illuminates (slabCubeBody f) (Set.range w)) ∧
      illuminationNumber (slabCubeBody f) ≤ 2 ^ d) ∧
    ((∃ z ∈ slabCubeBody f, ∀ i : Fin m, f i z = 1 / 2) →
      (∀ j : Fin d, ∑ i : Fin m, |slabCoeff f i j| ≤
        (1 + 1 / Real.sqrt (ν : ℝ)) ^ 2 / 2) →
      (∃ w : (Fin d → Bool) → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
        Illuminates (slabCubeBody f) (Set.range w)) ∧
      illuminationNumber (slabCubeBody f) ≤ 2 ^ d) := by
  sorry
theorem theorem_1_18 {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (v w : ℝ) (hw0 : 0 ≤ w) (hwv : w ≤ v) (hvw : v + w / 4 ≤ Real.sqrt (2 * v))
    (hmax : ∀ j : Fin d, colTwoLargest (fun i j => slabCoeff f i j) j ≤ v)
    (hsecond : ∃ j₀ : Fin d, ∀ j : Fin d, j ≠ j₀ →
      colTwoLargest (fun i j => slabCoeff f i j) j ≤ w) :
    (∃ dir : (Fin d → Bool) → (Fin d → ℝ),
      (∀ b, IsStrictlyInwardAtCorner b (dir b)) ∧
      Illuminates (slabCubeBody f) (Set.range dir)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  sorry
theorem theorem_1_19 {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t)
    (hHyp : (∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1)) :
    let K := slabCubeBody f
    let Z := Finset.univ.filter fun v : Fin d → Bool => cornerVec v ∉ K
    (∀ S : Finset (Fin d → Bool), S ⊆ Z →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 3 ≤ boolHammingDist u v) →
      ∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
        Illuminates K (Set.range w)) ∧
    illuminationNumber K +
      (Z.card + 2 ^ Nat.clog 2 (d + 1) - 1) / 2 ^ Nat.clog 2 (d + 1) ≤ 2 ^ d ∧
    (illuminationNumber K = 2 ^ d ↔ K = unitCube d) ∧
    ((roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
      (∀ j : Fin d,
        colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1) ∧
      HasCommonWitness f t) →
      (∀ S : Finset (Fin d → Bool), S ⊆ Z →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) →
        ∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates K (Set.range w)) ∧
      illuminationNumber K + (Z.card + 1) / 2 ≤ 2 ^ d) := by
  sorry
theorem theorem_1_20 {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hCommon : HasCommonWitness f t) :
    let M := scaledSlabMatrix f t
    let K := slabCubeBody f
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      ∀ p ∈ intrinsicFrontier ℝ K,
        let J := Finset.univ.filter fun j : Fin d => 0 < p j ∧ p j < 1
        ∀ E : Finset (Fin d), E ⊆ J →
          (∑ j ∈ E, colSumAbs M j) + roundW M (J \ E) ≤ 1 →
          roundW M (J \ E) < 1 →
          ∃ fix : Fin d → Option Bool,
            (∀ j : Fin d, fix j = none ↔ j ∈ E) ∧
            (∀ j : Fin d, p j = 0 → fix j = some false) ∧
            (∀ j : Fin d, p j = 1 → fix j = some true) ∧
            ∀ v : Fin d → Bool, cornerOnFace fix v → IlluminatesBy K (w v) p) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ d →
      (∀ S : Finset (Fin d), S.card ≤ r →
        LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) →
        ∑ j ∈ S, colSumAbs M j ≤ 1) →
      unitCubeFaceHitNumber K ≤ illuminationNumber K ∧
      illuminationNumber K ≤ unitCubeFaceHitNumberLt K r +
        (2 ^ d - unitCubeFaceHitNumberLt K r) / (r + 1)) ∧
    ((∀ S : Finset (Fin d),
        LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) →
        ∀ i : Fin m, ∑ j ∈ S, |M i j| ≤ 1) →
      illuminationNumber K = unitCubeFaceHitNumber K) ∧
    ((∀ S : Finset (Fin d), S.card ≤ M.rank →
        LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) →
        ∑ j ∈ S, colSumAbs M j ≤ 1) →
      illuminationNumber K = unitCubeFaceHitNumber K) := by
  sorry
theorem theorem_1_21 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ) :
    G.Valid b →
      1 ≤ G.dim ∧ affineDim (G.body b) = G.dim ∧
      ((Fintype.card V ≤ 6 ∨ Few b ∨ (∃ f, G.NoAlternation f) ∨
        G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
          Hadwiger (G.body b) G.dim) ∧
      ((G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
          illuminationNumber (G.body b) < 2^G.dim) := by
  sorry
theorem corollary_1_22 {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (a : Fin r → ℝ) :
    1 ≤ m → r ≤ 3 → LinearIndependent ℝ (fun i => A i) →
    (∀ f g : Fin r → Fin m, (A.submatrix id f).det ≠ 0 → (A.submatrix id g).det ≠ 0 →
      |(A.submatrix id f).det| = |(A.submatrix id g).det|) →
    let K := {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a}
    FullRange K → 1 ≤ m - r ∧ affineDim K = m - r ∧ Hadwiger K (m - r) := by
  sorry
theorem corollary_1_23 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (K : Set X) (d : ℕ) (W : Fin (d + 3) → Submodule ℝ X)
    (h : Fin (d + 3) → (X →ᵃ[ℝ] ℝ)) :
    IsPolytope K → 1 ≤ d → affineDim K = d →
    Function.Injective W → Set.range W = facetDirections K →
    (∀ i, IsDirectionHeight K (W i) (h i)) →
    Module.finrank ℝ (heightRelations K h) = 3 ∧
    ∀ A : Matrix (Fin 3) (Fin (d + 3)) ℝ, LinearIndependent ℝ (fun i => A i) →
      (∀ i, A i ∈ heightRelations K h) →
      (∀ f g : Fin 3 → Fin (d + 3), (A.submatrix id f).det ≠ 0 → (A.submatrix id g).det ≠ 0 →
        |(A.submatrix id f).det| = |(A.submatrix id g).det|) →
      illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) := by
  sorry
theorem theorem_25_4 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ) (k : ℕ) (A B : Finset V) (x y : V) :
    G.Valid b → (∑ v, frac b v) = (k : ℝ) →
    terminals b = insert x (insert y (A ∪ B)) →
    Disjoint A B → x ∉ A ∪ B → y ∉ A ∪ B → x ≠ y → A.card + 1 = k →
    (∑ v ∈ A, (1 - frac b v)) ≤ 1 → (∑ v ∈ B, frac b v) ≤ 1 →
    ((∑ v ∈ A, (1 - frac b v)) = 1 → G.TerminalDisconnected (terminals b) A) →
    ((∑ v ∈ B, frac b v) = 1 → G.TerminalDisconnected (terminals b) B) →
    Hadwiger (G.body b) G.dim := by
  sorry
theorem theorem_27_2 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ) (k : ℕ) :
    G.Valid b → 1 ≤ k → (∑ v, frac b v) = (k : ℝ) →
    (∀ F R : Finset (Finset V), F ⊆ G.options b k (terminals b) →
        R ⊆ F → SpansBoundaries k R F →
        ∀ p ∈ G.body b, (∃ B ∈ F, G.Realizes (rounded b B) p) →
          ∃ B ∈ R, G.Realizes (rounded b B) p) ∧
    (∀ A ⊆ terminals b, (∑ v ∈ terminals b \ A, frac b v) < 1 →
        (∃ R, BoundaryBasis k R (G.options b k A)) ∧
        ∀ R, BoundaryBasis k R (G.options b k A) →
          G.Covers b R ∧ R.card ≤ (A.card - 1).choose (k - 1)) := by
  sorry
theorem theorem_28_2 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V) :
    G.Valid b → 1 ≤ Fintype.card ι → (∑ v, frac b v) = (Fintype.card ι : ℝ) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i, (B i).Nonempty) →
    (∀ i, B i ⊆ terminals b) →
    (∑ i, max (0 : ℝ) (1 - ∑ v ∈ B i, frac b v)) < 1 →
    (∀ S : Finset V, Proper S →
      (∑ v ∈ S, floorVec b v) + (Finset.univ.filter fun i => (B i ∩ S).Nonempty).card < G.capacity S) →
    (∀ t : ℝ, 0 < t → G.Packing t →
      (illuminationNumber (G.body b) : ℝ) / 2^G.dim ≤
      (2 * Networks.pMoment t)^(Fintype.card V - 1) *
          ∏ i, Real.sqrt (((B i).card : ℝ) + t/(t+2) * (B i).card * ((B i).card - 1 : ℝ))) ∧
    (G.Packing (22/5) → ((∃ i, (B i).card = 1) ∨ ∃ v, ∀ i, v ∉ B i) →
      illuminationNumber (G.body b) < 2^G.dim) := by
  sorry
end SlabsIllumination.Paper
end
