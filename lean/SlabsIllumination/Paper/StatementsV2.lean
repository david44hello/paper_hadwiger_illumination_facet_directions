-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.CarriersCore
public import SlabsIllumination.CarriersEquality
public import SlabsIllumination.CarriersExact
public import SlabsIllumination.CarriersRatio
public import SlabsIllumination.ThreeSlabsMargin
public import SlabsIllumination.ThreeSlabsPairs
public import SlabsIllumination.ThreeSlabsParity
public import SlabsIllumination.MovingIntervalsFourStrict
public import SlabsIllumination.MovingIntervalsFourThreshold
public import SlabsIllumination.MovingIntervalsMany
public import SlabsIllumination.OneSidedRounding
public import SlabsIllumination.SlabsLightsAndPairs
public import SlabsIllumination.SlabsOmit
public import SlabsIllumination.SlabsReserve
public import Networks.Paper.Statements

/-!
# Top-Level Statements for Version 2: Theorems 1.6–1.23 and 25.4, 27.2, 28.2

Together with `SlabsIllumination.Paper.Statements` (Theorems 1.1–1.5), this file provides
all 23 introductory results plus the 3 later graph-allocation theorems of version 2 of the paper:
- `theorem_1_6` (`thm:omit`)
- `theorem_1_7_exact`, `theorem_1_7_sharp` (`thm:exact`)
- `theorem_1_8_bounds`, `theorem_1_8_sharp` (`thm:ratio`)
- `corollary_1_9_count`, `corollary_1_9_products` (`cor:small`)
- `theorem_1_10` (`thm:many`)
- `theorem_1_11` (`V:strict`)
- `theorem_1_12` (`W:main`)
- `theorem_1_13` (`four`)
- `theorem_1_14` (`Z:weighted`)
- `theorem_1_15` (`Z:many`)
- `theorem_1_16_round_stmt`, `theorem_1_16_sharp_stmt` (`X:round`)
- `theorem_1_17_general`, `theorem_1_17_explicit` (`X:lights`)
- `theorem_1_18` (`X:pairs`)
- `theorem_1_19` (`X:omit`)
- `theorem_1_20` (`X:reserve`)
- `theorem_1_21` (`Y:main`), `corollary_1_22` (`Y:tu`), `corollary_1_23` (`Y:facets`),
  `theorem_25_4` (`Y:extensions`), `theorem_27_2` (`Y:basis`), `theorem_28_2` (`Y:blocks`)
  (from `Networks.Paper.Statements` on the shared `SlabsIllumination.Defs`).
-/

@[expose] public section

open scoped Classical

namespace SlabsIllumination.Paper

open SlabsIllumination Networks Networks.Net

/-- **Theorem 1.6 (`\label{thm:omit}`):** Under `BasisBoxContained A Y c`, one strictly inward
light at each cube corner illuminates `K`, `I(K) = 2^d ↔ IsAxisParallelBox K`, any disjoint face
`H` whose fixed coordinates satisfy `c ± a_i/2 ∈ A(C)` can be omitted (`I(K) ≤ 2^d - 2^(dim H)`),
and if `c = 0 ∨ Y ⊆ A(C)` this holds for every disjoint face and `I(K) = 2^d ↔ K = C`. -/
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
  refine ⟨theorem_1_6_upper hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase,
    (theorem_1_6_equality hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase).1,
    fun fix hdisj hshift =>
      theorem_1_6_omit hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase fix hdisj hshift,
    fun hcond => ⟨fun fix hdisj =>
      theorem_1_6_omit hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase fix hdisj
        (fun i _ => shift_cond_of_zero_or_subset hr hrd A hSurj Y c hbase hcond i),
      (theorem_1_6_equality hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase).2 hcond⟩⟩

/-- **Theorem 1.7 (`\label{thm:exact}`, exact count under doubling):** -/
theorem theorem_1_7_exact {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hdouble : ScaledBasisBoxContained A Y c 2) :
    illuminationNumber (carrierBody A Y) = faceHitNumber (carrierBody A Y) ∧
    (carrierBody A Y ≠ centeredCube d → illuminationNumber (carrierBody A Y) < 2 ^ d) :=
  theorem_1_7_exact_proof hr hrd A hSurj Y hYcomp hYconv hYint c hc hdouble

/-- **Theorem 1.7 (`\label{thm:exact}`, exponential sharpness below factor 2):** -/
theorem theorem_1_7_sharp {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (A : (Fin (2 * r) → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ)),
      Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
      (0 : Fin r → ℝ) ∈ A '' interior (centeredCube (2 * r)) ∧
      ScaledBasisBoxContained A Y 0 lam ∧
      illuminationNumber (carrierBody A Y) = 3 ^ r ∧
      faceHitNumber (carrierBody A Y) = 2 ^ r :=
  theorem_1_7_sharp_proof h1 h2 hr

/-- **Theorem 1.8 (`\label{thm:ratio}`, rank-one upper bounds):** -/
theorem theorem_1_8_bounds {d : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin 1 → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin 1 → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    illuminationNumber (carrierBody A Y) ≤ (d + 1) * faceHitNumber (carrierBody A Y) ∧
    ((c = 0 ∨ Y ⊆ A '' centeredCube d) →
      (illuminationNumber (carrierBody A Y) : ℝ) ≤
        (1 + (d : ℝ) / ((d : ℝ) + 2)) * (faceHitNumber (carrierBody A Y) : ℝ)) :=
  theorem_1_8_bounds_proof hd A hSurj Y hYcomp hYconv hYint c hc hbase

/-- **Theorem 1.8 (`\label{thm:ratio}`, sharpness & `r`-fold products attaining `(2 - 1/(m+1))^r → 2^r`):** -/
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
            (2 - 1 / ((m : ℝ) + 1)) ^ r) :=
  theorem_1_8_sharp_proof h1 h2

/-- **Corollary 1.9 (`\label{cor:small}`, exact count & antipodal points for `r ≤ 2`):** -/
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
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → AreAntipodal K x y) :=
  corollary_1_9_count_proof hr hrd hr2 A hSurj Y hYcomp hYconv hYint c hc hdouble

/-- **Corollary 1.9 (`\label{cor:small}`, product multiplicativity):** -/
theorem corollary_1_9_products {k : ℕ} (d : Fin k → ℕ)
    (K : ∀ j : Fin k, Set (Fin (d j) → ℝ))
    (hK : ∀ j, IsDoubledSmallRankCarrier (K j)) :
    illuminationNumber (Set.pi Set.univ K) = ∏ j : Fin k, illuminationNumber (K j) :=
  corollary_1_9_products_proof d K hK

/-- **Theorem 1.10 (`\label{thm:many}`, simultaneous omissions without doubling):** -/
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
          centeredCorner v ∉ carrierBody A Y).card + 1) / 2 ≤ 2 ^ d) :=
  theorem_1_10_proof hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase

/-- **Theorem 1.11 (`\label{V:strict}`, three slabs strict bound & equality):** -/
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
  obtain ⟨η, hη, hpart1⟩ := theorem_1_11_part_i
  refine ⟨η, hη, fun f hNorm hHyp => ?_⟩
  rcases hHyp with h1 | ⟨hlt1, hpair⟩
  · exact hpart1 f hNorm h1
  · exact theorem_1_11_part_ii f hNorm hlt1 hpair

/-- **Theorem 1.12 (`\label{W:main}`, three slabs parity matching & unequal bounds):** -/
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
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d :=
  theorem_1_12_proof f hNorm M hMpos hMlt1 hMbound hHyp

/-- **Theorem 1.13 (`\label{four}`, four moving intervals — inclusive and strict spreads):** -/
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
        (posCornerCount L s + flatCornerCount L s + 2) / 3 ≤ 2 ^ (d' + 1)) :=
  ⟨theorem_1_13_part_a L s hNorm, theorem_1_13_part_b L s hNorm⟩

/-- **Theorem 1.14 (`\label{Z:weighted}`, `m ≥ 4` moving intervals weighted criterion):** -/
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
      (posCornerCount L s + flatCornerCount L s) ≤ 2 ^ (d' + 1) :=
  theorem_1_14_proof hm L s hNorm θ hθ hθ1 hθ2 hCrit

/-- **Theorem 1.15 (`\label{Z:many}`, `m ≥ 5` moving intervals criterion):** -/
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
      IsParallelotope (movingIntervalsBody L s)) :=
  theorem_1_15_proof hm L s hNorm hUnit hIndiv hSum

/-- **Theorem 1.16 (`\label{X:round}`, sharp one-sided rounding — weak & strict):** -/
theorem theorem_1_16_round_stmt {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin d) ℝ) :
    (roundW M Finset.univ ≤ 1 →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1) ∧
    (roundW M Finset.univ < 1 →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) < 1) :=
  theorem_1_16_round hd hm M

/-- **Theorem 1.16 (`\label{X:round}`, sharp necessity & sufficiency):** -/
theorem theorem_1_16_sharp_stmt {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (Λ : Fin d → ℝ) (hΛ : ∀ j, 0 ≤ Λ j) :
    (∀ M : Matrix (Fin m) (Fin d) ℝ, (∀ j, colSumAbs M j ≤ Λ j) →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1) ↔
    (∀ S : Finset (Fin d), S.card ≤ min d (m - 1) →
      ∑ j ∈ S, roundWeight (Λ j) ≤ 1) :=
  theorem_1_16_sharp hd hm Λ hΛ

/-- **Theorem 1.17 (`\label{X:lights}`, general `W ≤ 1` orthant illumination):** -/
theorem theorem_1_17_general {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t)
    (hW : roundW (scaledSlabMatrix f t) Finset.univ ≤ 1) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d :=
  theorem_1_17_general_proof hm f hNorm t ht0 ht1 hWit hW

/-- **Theorem 1.17 (`\label{X:lights}`, explicit column-sum bounds):** -/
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
      illuminationNumber (slabCubeBody f) ≤ 2 ^ d) :=
  theorem_1_17_explicit_proof hm f hNorm

/-- **Theorem 1.18 (`\label{X:pairs}`, three-slab pair-sum bound including `32/25`):** -/
theorem theorem_1_18 {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (v w : ℝ) (hw0 : 0 ≤ w) (hwv : w ≤ v) (hvw : v + w / 4 ≤ Real.sqrt (2 * v))
    (hmax : ∀ j : Fin d, colTwoLargest (fun i j => slabCoeff f i j) j ≤ v)
    (hsecond : ∃ j₀ : Fin d, ∀ j : Fin d, j ≠ j₀ →
      colTwoLargest (fun i j => slabCoeff f i j) j ≤ w) :
    (∃ dir : (Fin d → Bool) → (Fin d → ℝ),
      (∀ b, IsStrictlyInwardAtCorner b (dir b)) ∧
      Illuminates (slabCubeBody f) (Set.range dir)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d :=
  theorem_1_18_proof f hNorm v w hw0 hwv hvw hmax hsecond

/-- **Theorem 1.19 (`\label{X:omit}`, simultaneous omission of missing corners):** -/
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
      illuminationNumber K + (Z.card + 1) / 2 ≤ 2 ^ d) :=
  theorem_1_19_proof hm f hNorm t ht0 ht1 hWit hHyp

/-- **Theorem 1.20 (`\label{X:reserve}`, common-witness reserve lights & face-hitting bounds):** -/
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
      illuminationNumber K = unitCubeFaceHitNumber K) :=
  theorem_1_20_proof hm f hNorm t ht0 ht1 hCommon

/-! ## Graph-Allocation and Unimodular Results -/

/-- **Theorem 1.21 (`\label{Y:main}`):** Graph allocation polytopes (`Networks.Net.main`). -/
theorem theorem_1_21 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ) :
    G.Valid b →
      1 ≤ G.dim ∧ affineDim (G.body b) = G.dim ∧
      ((Fintype.card V ≤ 6 ∨ Few b ∨ (∃ f, G.NoAlternation f) ∨
        G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
          Hadwiger (G.body b) G.dim) ∧
      ((G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
          illuminationNumber (G.body b) < 2^G.dim) :=
  G.main b

/-- **Corollary 1.22 (`\label{Y:tu}`):** Cube sections with equal-modulus nonzero maximal minors (`Networks.Net.minor`). -/
theorem corollary_1_22 {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (a : Fin r → ℝ) :
    1 ≤ m → r ≤ 3 → LinearIndependent ℝ (fun i => A i) →
    (∀ f g : Fin r → Fin m, (A.submatrix id f).det ≠ 0 → (A.submatrix id g).det ≠ 0 →
      |(A.submatrix id f).det| = |(A.submatrix id g).det|) →
    let K := {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a}
    FullRange K → 1 ≤ m - r ∧ affineDim K = m - r ∧ Hadwiger K (m - r) :=
  Networks.Net.minor A a

/-- **Corollary 1.23 (`\label{Y:facets}`):** Polytopes with `d + 3` facet directions and equal-modulus maximal minors (`Networks.Net.facets`). -/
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
      illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) :=
  Networks.Net.facets K d W h

/-- **Theorem 25.4 (`\label{Y:extensions}`):** Terminal-partition mass bound (`Networks.Net.extensions_bound`). -/
theorem theorem_25_4 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ) (k : ℕ) (A B : Finset V) (x y : V) :
    G.Valid b → (∑ v, frac b v) = (k : ℝ) →
    terminals b = insert x (insert y (A ∪ B)) →
    Disjoint A B → x ∉ A ∪ B → y ∉ A ∪ B → x ≠ y → A.card + 1 = k →
    (∑ v ∈ A, (1 - frac b v)) ≤ 1 → (∑ v ∈ B, frac b v) ≤ 1 →
    ((∑ v ∈ A, (1 - frac b v)) = 1 → G.TerminalDisconnected (terminals b) A) →
    ((∑ v ∈ B, frac b v) = 1 → G.TerminalDisconnected (terminals b) B) →
    Hadwiger (G.body b) G.dim :=
  G.extensions_bound b k A B x y

/-- **Theorem 27.2 (`\label{Y:basis}`):** Boundary-basis selection (`Networks.Net.basis`). -/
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
          G.Covers b R ∧ R.card ≤ (A.card - 1).choose (k - 1)) :=
  G.basis b k

/-- **Theorem 28.2 (`\label{Y:blocks}`):** Disjoint terminal-block packing bound (`Networks.Net.block_bound`). -/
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
      illuminationNumber (G.body b) < 2^G.dim) :=
  G.block_bound b B

end SlabsIllumination.Paper
