-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Definitions for Combined Edition `v2` (Theorems 1.6–1.20)

All definitions referenced in the top-level statements of Theorems 1.6–1.20 live here
(importing `SlabsIllumination.Defs` so all shared geometry definitions — `affineDim`,
`IlluminatesBy`, `Illuminates`, `illuminationNumber`, `unitCube`, `IsConvexBody`,
`IsParallelotope`, `AreAntipodal`, `cornerVec`, `IsStrictlyInwardAtCorner`,
`AttainsEndpoints` — exist in a single canonical place without duplication):

- **Family U (Theorems 1.6–1.10):** centered cube `centeredCube`, corners `centeredCorner`,
  faces `centeredCubeFace`, column bases `IsColumnBasis`, basis boxes `basisBox`,
  carrier bodies `carrierBody`, axis-parallel boxes `IsAxisParallelBox`,
  face-hitting numbers `faceHitNumber`, missing-edge matchings `maxMissingEdgeMatching`.
- **Families VW & X (Theorems 1.11–1.12, 1.16–1.20):** `m`-slab cube bodies `slabCubeBody`,
  normalization `IsNormalizedSlabCube`, distance from `[0, 1]` `unitIntervalDist`,
  one-sided rounding weights `colSumAbs`, `roundWeight`, `roundW`, `colTwoLargest`,
  `roundWExcl`, Hamming distance `boolHammingDist`, unit-cube face-hitting numbers
  `unitCubeFaceHitNumber` and `unitCubeFaceHitNumberLt`.
- **Family AAZ (Theorems 1.13–1.15):** moving-interval polytopes `movingIntervalsBody`,
  normalization `IsNormalizedMovingIntervals`, spreads `intervalSpread`,
  gap function `intervalGap`, flat/positive corner counts `flatCornerCount`, `posCornerCount`,
  and independent column sets of the slope-difference matrix `IntervalColsIndep`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

/-! ## Family U: Convex Constraints on Linear Measurements of the Centered Cube -/

section Carriers

/-- The centered unit cube `[-1/2, 1/2]^d` in `Fin d → ℝ`. -/
def centeredCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)}

/-- The corner of `[-1/2, 1/2]^d` indexed by `v : Fin d → Bool` (`false ↦ -1/2`, `true ↦ 1/2`). -/
def centeredCorner {d : ℕ} (v : Fin d → Bool) : Fin d → ℝ :=
  fun i => if v i then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

/-- A nonempty face of `[-1/2, 1/2]^d` determined by partial coordinate assignment
`fix : Fin d → Option Bool` (`none` = free, `some false` = `-1/2`, `some true` = `1/2`). -/
def centeredCubeFace {d : ℕ} (fix : Fin d → Option Bool) : Set (Fin d → ℝ) :=
  {x ∈ centeredCube d | ∀ i b, fix i = some b → x i = if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)}

/-- The dimension of `centeredCubeFace fix` (number of free coordinates). -/
def faceFreeDim {d : ℕ} (fix : Fin d → Option Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => fix i = none).card

/-- Whether a corner `v : Fin d → Bool` belongs to the cube face `fix`. -/
def cornerOnFace {d : ℕ} (fix : Fin d → Option Bool) (v : Fin d → Bool) : Prop :=
  ∀ i b, fix i = some b → v i = b

/-- The `i`-th column `a_i = A e_i` of a linear map `A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)`. -/
def linCol {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (i : Fin d) : Fin r → ℝ :=
  A (Pi.single i (1 : ℝ))

/-- `B ⊆ Fin d` is a column basis of `A : ℝ^d → ℝ^r` if `|B| = r` and `{a_i : i ∈ B}` is
linearly independent (hence a basis of `ℝ^r`). -/
def IsColumnBasis {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d)) : Prop :=
  B.card = r ∧ LinearIndependent ℝ (fun i : B => linCol A i.1)

/-- The basis box (zonotope) `Z_B = {∑_{i ∈ B} t_i a_i : |t_i| ≤ 1/2}` for `B ⊆ Fin d`. -/
def basisBox {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d)) :
    Set (Fin r → ℝ) :=
  {y | ∃ t : Fin d → ℝ, (∀ i ∈ B, |t i| ≤ (1 / 2 : ℝ)) ∧ y = ∑ i ∈ B, t i • linCol A i}

/-- The carrier body `K = C ∩ A⁻¹(Y)` for `C = [-1/2, 1/2]^d`. -/
def carrierBody {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ)) :
    Set (Fin d → ℝ) :=
  centeredCube d ∩ A ⁻¹' Y

/-- Scaled basis-box containment `c + λ Z_B ⊆ Y` for every column basis `B` of `A`. -/
def ScaledBasisBoxContained {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ) (lam : ℝ) : Prop :=
  ∀ B : Finset (Fin d), IsColumnBasis A B → ∀ z ∈ basisBox A B, c + lam • z ∈ Y

/-- Standard basis-box containment `c + Z_B ⊆ Y` (`\eqref{eq:base}`). -/
def BasisBoxContained {d r : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ) : Prop :=
  ScaledBasisBoxContained A Y c 1

/-- An axis-parallel box `∏_i [a_i, b_i]` in `Fin d → ℝ`. -/
def IsAxisParallelBox {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ a b : Fin d → ℝ, K = {x | ∀ i, x i ∈ Set.Icc (a i) (b i)}

open scoped Classical in
/-- Face-hitting number `τ(X)` for `X ⊆ [-1/2, 1/2]^d`: minimum number of corners of `C`
meeting every face of `C` (including `C` itself) that meets `X`. -/
noncomputable def faceHitNumber {d : ℕ} (X : Set (Fin d → ℝ)) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, (X ∩ centeredCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}

/-- An edge `(u, v)` of `[-1/2, 1/2]^d` (oriented from `false` to `true` along one coordinate)
meeting `K` with neither endpoint in `K`. -/
def IsMissingMeetingEdge {d : ℕ} (K : Set (Fin d → ℝ)) (u v : Fin d → Bool) : Prop :=
  (∃ i : Fin d, u i = false ∧ v = Function.update u i true) ∧
    centeredCorner u ∉ K ∧ centeredCorner v ∉ K ∧
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      ((1 - t) • centeredCorner u + t • centeredCorner v) ∈ K

/-- A matching of missing cube edges meeting `K`: pairwise endpoint-disjoint. -/
def IsMissingEdgeMatching {d : ℕ} (K : Set (Fin d → ℝ))
    (M : Finset ((Fin d → Bool) × (Fin d → Bool))) : Prop :=
  (∀ e ∈ M, IsMissingMeetingEdge K e.1 e.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

open scoped Classical in
/-- Maximum size `ν_edge` of a matching of missing cube edges meeting `K`. -/
noncomputable def maxMissingEdgeMatching {d : ℕ} (K : Set (Fin d → ℝ)) : ℕ :=
  sSup {k : ℕ | ∃ M, IsMissingEdgeMatching K M ∧ M.card = k}

/-- Admissible doubled carrier body of rank `r ≤ 2` (for Corollary 1.9 product multiplicativity). -/
def IsDoubledSmallRankCarrier {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ (r : ℕ) (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ),
    1 ≤ r ∧ r ≤ d ∧ r ≤ 2 ∧ Function.Surjective A ∧
    IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
    c ∈ A '' interior (centeredCube d) ∧
    ScaledBasisBoxContained A Y c 2 ∧ K = carrierBody A Y

end Carriers

/-! ## Families VW & X: Cube Cut by `m` Slabs and Sharp One-Sided Rounding -/

section SlabsAndRounding

/-- Distance of a real number `t` from `[0, 1]`: `0` on `[0, 1]`, `-t` for `t < 0`, `t - 1` for `t > 1`. -/
def unitIntervalDist (t : ℝ) : ℝ :=
  max 0 (unitIntervalExcess t)

/-- A unit cube `[0, 1]^d` cut by `m` slabs `0 ≤ f_i(x) ≤ 1` (`\eqref{slabs}`). -/
def slabCubeBody {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Set (Fin d → ℝ) :=
  {x ∈ unitCube d | ∀ i, f i x ∈ Set.Icc (0 : ℝ) 1}

/-- Linear coefficient `a_{ij}` of coordinate `x_j` in affine height `f_i`. -/
def slabCoeff {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (i : Fin m) (j : Fin d) : ℝ :=
  (f i).linear (Pi.single j (1 : ℝ))

/-- Standard normalization for `\eqref{slabs}`: `d ≥ 1`, nonempty interior, and full `[0, 1]`
range on `K` for every coordinate `x_j` and every height `f_i`. -/
def IsNormalizedSlabCube {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Prop :=
  1 ≤ d ∧ (interior (slabCubeBody f)).Nonempty ∧
    AttainsEndpoints (slabCubeBody f) ∧
    ∀ i : Fin m, (∃ x ∈ slabCubeBody f, f i x = 0) ∧ (∃ x ∈ slabCubeBody f, f i x = 1)

/-- Column `ℓ₁`-norm `Λ_j = ∑_i |M_{ij}|`. -/
def colSumAbs {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  ∑ i : Fin m, |M i j|

/-- One-sided rounding weight `w(Λ) = (max {0, √Λ - 1})²`. -/
noncomputable def roundWeight (L : ℝ) : ℝ :=
  (max (0 : ℝ) (Real.sqrt L - 1)) ^ 2

/-- Column rounding weight `w_j = w(Λ_j)` for a matrix `M`. -/
noncomputable def roundColWeight {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  roundWeight (colSumAbs M j)

open scoped Classical in
/-- Maximum weight sum `W(J)` over linearly independent column sets `S ⊆ J` with `|S| ≤ m - 1`. -/
noncomputable def roundW {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (J : Finset (Fin d)) : ℝ :=
  sSup {x : ℝ | ∃ S : Finset (Fin d), S ⊆ J ∧ S.card ≤ m - 1 ∧
    LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) ∧
    x = ∑ j ∈ S, roundColWeight M j}

/-- Sum of the two largest moduli in column `j` of `M` (using `0` for a missing entry when `m < 2`). -/
def colTwoLargest {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  if h1 : m = 0 then 0
  else if m = 1 then |M ⟨0, Nat.pos_of_ne_zero h1⟩ j|
  else sSup {x : ℝ | ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ x = |M i₁ j| + |M i₂ j|}

open scoped Classical in
/-- `W_j`: maximum of `∑_{ℓ ∈ S} w_ℓ` over `S` with `j ∉ S`, `|S| < m - 1`, and `S ∪ {j}`
linearly independent (taking `0` if no set qualifies). -/
def roundWExcl {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : ℝ :=
  sSup (insert (0 : ℝ) {x : ℝ | ∃ S : Finset (Fin d), j ∉ S ∧ S.card + 1 < m ∧
    LinearIndependent ℝ (fun k : (insert j S : Finset (Fin d)) => fun i : Fin m => M i k.1) ∧
    x = ∑ ℓ ∈ S, roundColWeight M ℓ})

/-- Rescaled matrix `M_{ij} = a_{ij} / t_i` for thresholds `t : Fin m → ℝ`. -/
noncomputable def scaledSlabMatrix {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => slabCoeff f i j / t i

/-- Witness condition `\eqref{X:central}`: for each `i`, some `z_i ∈ K` satisfies
`t_k ≤ f_k(z_i) ≤ 1 - t_k` for all `k ≠ i`. -/
def HasPerRowWitness {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, ∃ z ∈ slabCubeBody f, ∀ k : Fin m, k ≠ i → t k ≤ f k z ∧ f k z ≤ 1 - t k

/-- Common witness condition: some `z ∈ K` satisfies `t_k ≤ f_k(z) ≤ 1 - t_k` for all `k`. -/
def HasCommonWitness {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ) : Prop :=
  ∃ z ∈ slabCubeBody f, ∀ k : Fin m, t k ≤ f k z ∧ f k z ≤ 1 - t k

/-- Hamming distance between two Boolean cube corners. -/
def boolHammingDist {d : ℕ} (u v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin d => u i ≠ v i).card

/-- A nonempty face of `[0, 1]^d` determined by partial coordinate assignment `fix`. -/
def unitCubeFace {d : ℕ} (fix : Fin d → Option Bool) : Set (Fin d → ℝ) :=
  {x ∈ unitCube d | ∀ i b, fix i = some b → x i = if b then (1 : ℝ) else 0}

open scoped Classical in
/-- Face-hitting number `τ(K)` on `[0, 1]^d` (all faces, including `[0, 1]^d` itself). -/
noncomputable def unitCubeFaceHitNumber {d : ℕ} (K : Set (Fin d → ℝ)) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, (K ∩ unitCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}

open scoped Classical in
/-- Restricted face-hitting number `τ_{<r}(K)` on `[0, 1]^d` (faces of dimension `< r` meeting `K`). -/
noncomputable def unitCubeFaceHitNumberLt {d : ℕ} (K : Set (Fin d → ℝ)) (r : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, faceFreeDim fix < r → (K ∩ unitCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}

end SlabsAndRounding

/-! ## Family AAZ: Polytopes Defined by Moving Intervals -/

section MovingIntervals

/-- Polytope `K = {(x, t) : x ∈ [0, 1]^{d'}, L_i(x) ≤ t ≤ L_i(x) + s_i}` (`\eqref{moving}`),
in ambient dimension `d' + 1` (of affine dimension `d' + 1` under `IsNormalizedMovingIntervals`). -/
def movingIntervalsBody {d' m : ℕ} (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ) :
    Set ((Fin d' → ℝ) × ℝ) :=
  {p | p.1 ∈ unitCube d' ∧ ∀ i, L i p.1 ≤ p.2 ∧ p.2 ≤ L i p.1 + s i}

/-- Normalization for `\eqref{moving}`: `s_i > 0`, nonempty interior, and full `[0, 1]` range on `K`
for every base coordinate `x_j` and every normalized height `(t - L_i(x)) / s_i`. -/
def IsNormalizedMovingIntervals {d' m : ℕ} (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (s : Fin m → ℝ) : Prop :=
  (∀ i, 0 < s i) ∧ (interior (movingIntervalsBody L s)).Nonempty ∧
    (∀ j : Fin d', (∃ p ∈ movingIntervalsBody L s, p.1 j = 0) ∧
      (∃ p ∈ movingIntervalsBody L s, p.1 j = 1)) ∧
    (∀ i : Fin m, (∃ p ∈ movingIntervalsBody L s, p.2 = L i p.1) ∧
      (∃ p ∈ movingIntervalsBody L s, p.2 = L i p.1 + s i))

/-- Slope `ℓ_{ij}` of `L_i` with respect to base coordinate `x_j`. -/
def intervalSlope {d' m : ℕ} (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (i : Fin m) (j : Fin d') : ℝ :=
  (L i).linear (Pi.single j (1 : ℝ))

/-- Spread `c_j = max_i ℓ_{ij} - min_i ℓ_{ij}` (for `m ≥ 1`). -/
def intervalSpread {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (j : Fin d') : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => intervalSlope L i j) -
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => intervalSlope L i j)

/-- Shortest interval length `min_i s_i` (for `m ≥ 1`). -/
def intervalMinLen {m : ℕ} [NeZero m] (s : Fin m → ℝ) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ s

/-- Gap function `g(x) = max_i L_i(x) - min_i (L_i(x) + s_i)` (for `m ≥ 1`). -/
def intervalGap {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (x : Fin d' → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => L i x) -
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => L i x + s i)

open scoped Classical in
/-- Number `f_0` of flat base corners (`g(v) = 0`). -/
noncomputable def flatCornerCount {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (s : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun v : Fin d' → Bool => intervalGap L s (cornerVec v) = 0).card

open scoped Classical in
/-- Number `h` of positive base corners (`g(v) > 0`). -/
noncomputable def posCornerCount {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (s : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun v : Fin d' → Bool => 0 < intervalGap L s (cornerVec v)).card

/-- Linear independence of a set `F` of columns in the slope-difference matrix
`Δ_{ij} = ℓ_{ij} - ℓ_{0j}` (for `m ≥ 1`). -/
def IntervalColsIndep {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (F : Finset (Fin d')) : Prop :=
  LinearIndependent ℝ (fun j : F => fun i : Fin m => intervalSlope L i j.1 - intervalSlope L 0 j.1)

end MovingIntervals

end SlabsIllumination
