-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.IntegralAngles
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! ## Finite Hölder and the edge load inequality -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real

namespace Networks

/-- Real-valued form of finite Hölder with a pointwise minorant.
Only the individual factors and the minorant need integrability proofs. -/
theorem integral_le_weighted_prod {X ι : Type} [MeasurableSpace X] {μ : Measure X}
    {Y : X → ℝ} {f : ι → X → ℝ} {s : Finset ι} {q : ι → ℝ}
    (hq : ∀ i ∈ s, 0 ≤ q i) (hsum : ∑ i ∈ s, q i = 1)
    (hYi : Integrable Y μ) (hY : ∀ x, 0 ≤ Y x)
    (hfi : ∀ i ∈ s, Integrable (f i) μ) (hf : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hle : ∀ x, Y x ≤ ∏ i ∈ s, f i x ^ q i) :
    (∫ x, Y x ∂μ) ≤ ∏ i ∈ s, (∫ x, f i x ∂μ) ^ q i := by
  have hnn (i : ι) (hi : i ∈ s) : 0 ≤ ∫ x, f i x ∂μ := integral_nonneg (hf i hi)
  have hr (i : ι) (hi : i ∈ s) : 0 ≤ (∫ x, f i x ∂μ) ^ q i :=
    Real.rpow_nonneg (hnn i hi) _
  apply (ENNReal.ofReal_le_ofReal_iff (prod_nonneg hr)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hYi (Filter.Eventually.of_forall hY),
    ENNReal.ofReal_prod_of_nonneg hr]
  have H := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s
    (f := fun i x => ENNReal.ofReal (f i x))
    (fun i hi => (hfi i hi).aemeasurable.ennreal_ofReal) hsum hq
  refine le_trans ?_ (H.trans_eq ?_)
  · apply lintegral_mono
    intro x
    apply (ENNReal.ofReal_le_ofReal (hle x)).trans_eq
    rw [ENNReal.ofReal_prod_of_nonneg fun i hi => Real.rpow_nonneg (hf i hi x) _]
    exact prod_congr rfl fun i hi => (ENNReal.ofReal_rpow_of_nonneg (hf i hi x) (hq i hi)).symm
  · apply prod_congr rfl
    intro i hi
    rw [← ENNReal.ofReal_rpow_of_nonneg (hnn i hi) (hq i hi),
      ofReal_integral_eq_lintegral_ofReal (hfi i hi) (Filter.Eventually.of_forall (hf i hi))]

namespace Net

variable {V E : Type} [Fintype E] [DecidableEq E] (G : Net V E)
    {s : Finset (Finset E)} {w : Finset E → ℝ} {t : ℝ}

/-- Bound each edge factor using its total load, then regroup by trees.
This also covers a zero cosine and a zero load. -/
theorem C_le_prod_of_load (hw : ∀ T ∈ s, 0 ≤ w T)
    (hload : ∀ e : E, (∑ T ∈ s with e ∈ T, w T) ≤ 1) (x : V → Phase) :
    G.C univ x ≤ ∏ T ∈ s, G.C T x ^ w T := by
  let b : E → ℝ := fun e => halfCos (x (G.left e) - x (G.right e))
  have hb (e : E) : 0 ≤ b e := halfCos_nonneg _
  calc
    G.C univ x ≤ ∏ e, b e ^ (∑ T ∈ s with e ∈ T, w T) :=
      prod_le_prod₀ (fun e _ => hb e) (fun e _ =>
        Real.self_le_rpow_of_le_one (hb e) (halfCos_le_one _) (hload e))
    _ = ∏ e, ∏ T ∈ s, if e ∈ T then b e ^ w T else 1 := by
      apply prod_congr rfl
      intro e _
      rw [← prod_filter]
      exact Real.rpow_sum_of_nonneg (hb e) fun T hT => hw T (mem_filter.mp hT).1
    _ = ∏ T ∈ s, G.C T x ^ w T := by
      rw [prod_comm]
      apply prod_congr rfl
      intro T _
      rw [← prod_filter, show univ.filter (fun e => e ∈ T) = T by ext; simp]
      exact Real.finsetProd_rpow T b (fun e _ => hb e) _

theorem C_mul_le_weighted_prod (ht : 0 < t) (hw : ∀ T ∈ s, 0 ≤ w T)
    (hsum : ∑ T ∈ s, w T / t = 1)
    (hload : ∀ e : E, (∑ T ∈ s with e ∈ T, w T) ≤ 1)
    (x : V → Phase) {z : ℝ} (hz : 0 ≤ z) :
    G.C univ x * z ≤ ∏ T ∈ s, (G.C T x ^ t * z) ^ (w T / t) := by
  apply (mul_le_mul_of_nonneg_right (G.C_le_prod_of_load hw hload x) hz).trans_eq
  have hzprod : z = ∏ T ∈ s, z ^ (w T / t) := by
    rw [← Real.rpow_sum_of_nonneg hz (fun T hT => div_nonneg (hw T hT) ht.le), hsum,
      Real.rpow_one]
  conv => lhs; rhs; rw [hzprod]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro T _
  rw [Real.mul_rpow (Real.rpow_nonneg (G.C_nonneg T x) _) hz,
    ← Real.rpow_mul (G.C_nonneg T x), mul_div_cancel₀ _ ht.ne']

variable [Fintype V]

/-- Hölder step for any family of edge sets, before tree normalization. -/
theorem integral_C_mul_le_prod (ht : 0 < t) (hw : ∀ T ∈ s, 0 ≤ w T)
    (hsum : ∑ T ∈ s, w T / t = 1)
    (hload : ∀ e : E, (∑ T ∈ s with e ∈ T, w T) ≤ 1)
    {Z : (V → Phase) → ℝ} (hZ : ∀ x, 0 ≤ Z x) (hZi : Integrable Z (torus V)) :
    (∫ x, G.C univ x * Z x ∂torus V) ≤
      ∏ T ∈ s, (∫ x, G.C T x ^ t * Z x ∂torus V) ^ (w T / t) := by
  refine integral_le_weighted_prod (f := fun T x => G.C T x ^ t * Z x)
    (fun T hT => div_nonneg (hw T hT) ht.le) hsum ?_
    (fun x => mul_nonneg (G.C_nonneg _ _) (hZ x)) ?_
    (fun T _ x => mul_nonneg (Real.rpow_nonneg (G.C_nonneg T x) _) (hZ x))
    (fun x => G.C_mul_le_weighted_prod ht hw hsum hload x (hZ x))
  · apply hZi.bdd_mul (c := 1) (G.continuous_C univ).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (G.C_nonneg _ _)]
      exact G.C_le_one _ _
  · intro T _
    apply hZi.bdd_mul (c := 1)
      ((G.continuous_C T).rpow_const (fun _ => Or.inr ht.le)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (G.C_nonneg _ _) _)]
      exact Real.rpow_le_one (G.C_nonneg _ _) (G.C_le_one _ _) ht.le

end Net
end Networks
