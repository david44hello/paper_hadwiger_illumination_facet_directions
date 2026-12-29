-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.IntegralTree
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! ## The probability measure used for the tree expectations of Lemma 7.1 -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real

namespace Networks

open scoped ENNReal

/-- Density with respect to the uniform angle measure. -/
def phaseDensity (t : ℝ) (a : Phase) : ℝ := halfCos a ^ t / p t

def phaseLaw (t : ℝ) : Measure Phase :=
  uniformPhase.withDensity fun a => ENNReal.ofReal (phaseDensity t a)

variable {t : ℝ}

theorem phaseDensity_nonneg (ht : 0 < t) (a : Phase) : 0 ≤ phaseDensity t a :=
  div_nonneg (Real.rpow_nonneg (halfCos_nonneg a) _) (p_pos ht).le

@[fun_prop]
theorem continuous_phaseDensity (ht : 0 < t) : Continuous (phaseDensity t) :=
  (continuous_halfCos.rpow_const fun _ => Or.inr ht.le).div_const _

private theorem density_apply {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {s : Set X} (hs : MeasurableSet s) :
    (μ.withDensity fun x => ENNReal.ofReal (f x)) s =
      ENNReal.ofReal (∫ x in s, f x ∂μ) := by
  rw [withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (Filter.Eventually.of_forall hn)).symm

theorem phaseLaw_probability (ht : 0 < t) : IsProbabilityMeasure (phaseLaw t) := by
  constructor
  rw [phaseLaw, density_apply _ (continuous_phaseDensity ht) (phaseDensity_nonneg ht)
    MeasurableSet.univ, setIntegral_univ]
  unfold phaseDensity
  rw [integral_div, ← p, div_self (p_pos ht).ne', ENNReal.ofReal_one]

private theorem product_phaseLaw (ht : 0 < t) (ι : Type) [Fintype ι] :
    Measure.pi (fun _ : ι => phaseLaw t) =
      (torus ι).withDensity fun y => ENNReal.ofReal (∏ i, phaseDensity t (y i)) := by
  have := phaseLaw_probability ht
  apply Measure.pi_eq
  intro s hs
  have hc : Continuous (fun y : ι → Phase => ∏ i, phaseDensity t (y i)) :=
    continuous_finsetProd _ fun _ _ => (continuous_phaseDensity ht).comp (continuous_apply _)
  rw [density_apply _ hc (fun _ => prod_nonneg fun _ _ => phaseDensity_nonneg ht _)
    (MeasurableSet.univ_pi hs), torus, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (E := fun _ : ι => Phase) (fun _ => phaseDensity t),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
      integral_nonneg (phaseDensity_nonneg ht))]
  apply prod_congr rfl
  intro i _
  exact (density_apply _ (continuous_phaseDensity ht) (phaseDensity_nonneg ht) (hs i)).symm

namespace Net

variable {V E : Type} [Fintype V] (G : Net V E)

/-- Joint law on the vertex angles, tilted by the product of the normalized
densities of the tree differences. -/
def treeLaw (T : Finset E) (t : ℝ) : Measure (V → Phase) :=
  (torus V).withDensity fun x => ENNReal.ofReal (G.C T x ^ t / p t ^ T.card)

/-- Expectation E_T, defined by a probability measure for each spanning tree. -/
def treeExpectation (T : Finset E) (t : ℝ) (Z : (V → Phase) → ℝ) : ℝ :=
  ∫ x, Z x ∂G.treeLaw T t

theorem treeExpectation_eq (T : Finset E) (ht : 0 < t) (Z : (V → Phase) → ℝ) :
    G.treeExpectation T t Z = (∫ x, G.C T x ^ t * Z x ∂torus V) / p t ^ T.card := by
  have hc := ((G.continuous_C T).rpow_const (fun _ => Or.inr ht.le)).div_const (p t ^ T.card)
  rw [treeExpectation, treeLaw, integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hn (x : V → Phase) : 0 ≤ G.C T x ^ t / p t ^ T.card :=
    div_nonneg (Real.rpow_nonneg (G.C_nonneg T x) _) (pow_nonneg (p_pos ht).le _)
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, div_mul_eq_mul_div, integral_div]

variable [DecidableEq V] {G} {T : Finset E}

/-- The pushforward is the entire product measure. Thus the differences
are independent, each with density |cos(θ/2)|^t / p_t against uniform. -/
theorem Tree.differences_treeLaw (hT : G.Tree T) (ht : 0 < t) :
    MeasurePreserving (G.differences T) (G.treeLaw T t)
      (Measure.pi fun _ : T => phaseLaw t) := by
  have h := hT.differences_preserving
  refine ⟨h.measurable, ?_⟩
  rw [product_phaseLaw ht]
  ext s hs
  rw [Measure.map_apply h.measurable hs, treeLaw, withDensity_apply _ (h.measurable hs),
    withDensity_apply _ hs]
  have hc : Continuous (fun y : T → Phase => ∏ i, phaseDensity t (y i)) :=
    continuous_finsetProd _ fun _ _ => (continuous_phaseDensity ht).comp (continuous_apply _)
  rw [← h.setLIntegral_comp_preimage hs hc.measurable.ennreal_ofReal]
  simp only [phaseDensity, prod_div_distrib, prod_halfCos_differences,
    prod_const, card_univ, Fintype.card_coe]

theorem Tree.treeLaw_probability (hT : G.Tree T) (ht : 0 < t) :
    IsProbabilityMeasure (G.treeLaw T t) := by
  have := phaseLaw_probability ht
  have h := hT.differences_treeLaw ht
  constructor
  have he := congrArg (fun μ : Measure (T → Phase) => μ Set.univ) h.map_eq
  simpa only [Measure.map_apply h.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ] using he

theorem Tree.treeExpectation_one (hT : G.Tree T) (ht : 0 < t) :
    G.treeExpectation T t (fun _ => 1) = 1 := by
  have := hT.treeLaw_probability ht
  simp [treeExpectation]

end Net
end Networks
