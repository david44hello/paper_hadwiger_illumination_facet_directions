-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.IntegralLaw

/-! ## The fixed-root formulation of the tree law -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real

namespace Networks

namespace Net

variable {V E : Type} [DecidableEq V] (G : Net V E) (r : V)

theorem differences_pin_relativeAngles (T : Finset E) (x : V → Phase) :
    G.differences T (pin r (relativeAngles r x)) = G.differences T x := by
  rw [pin_relativeAngles]
  funext e
  exact sub_sub_sub_cancel_right _ _ _

variable [Fintype V]

/-- Fixing the root removes precisely the ambiguity of a common rotation.
The equality set of two pinned angle vectors contains the root, and if
their differences are equal, no tree edge can cross that set. -/
theorem Tree.differences_pin_bijective {G : Net V E} {T : Finset E} (hT : G.Tree T) (r : V) :
    Function.Bijective (fun y => G.differences T (pin r y)) := by
  classical
  constructor
  · intro y z hyz
    let S := univ.filter fun v => pin r y v = pin r z v
    have hS (v : V) : v ∈ S ↔ pin r y v = pin r z v := by simp [S]
    have hr : r ∈ S := (hS r).mpr (by simp [pin])
    have heq : S = univ := by
      by_contra hn
      obtain ⟨e, he, hc⟩ := hT.1 S ⟨⟨r, hr⟩, hn⟩
      have hd : pin r y (G.left e) - pin r y (G.right e) =
          pin r z (G.left e) - pin r z (G.right e) := congrFun hyz ⟨e, he⟩
      apply hc
      rw [hS, hS]
      constructor
      · intro hl
        rw [hl] at hd
        simpa using hd
      · intro hr'
        rw [hr'] at hd
        simpa using hd
    funext v
    have h := (hS v).mp (heq.symm ▸ mem_univ v.val)
    simpa [pin, v.property] using h
  · intro d
    obtain ⟨x, rfl⟩ := hT.differences_surjective d
    exact ⟨relativeAngles r x, G.differences_pin_relativeAngles r T x⟩

/-- Push forward the tree law by common rotation and omission of the root. -/
def rootedTreeLaw (T : Finset E) (t : ℝ) : Measure ({v // v ≠ r} → Phase) :=
  (G.treeLaw T t).map (relativeAngles r)

variable {t : ℝ}

/-- The rooted law also has the normalized density directly on the
nonroot torus. -/
theorem rootedTreeLaw_eq (T : Finset E) (ht : 0 < t) :
    G.rootedTreeLaw r T t = (torus {v // v ≠ r}).withDensity
      (fun y => ENNReal.ofReal (G.C T (pin r y) ^ t / p t ^ T.card)) := by
  have h := relativeAngles_preserving r
  ext s hs
  rw [rootedTreeLaw, Measure.map_apply h.measurable hs, treeLaw,
    withDensity_apply _ (h.measurable hs), withDensity_apply _ hs]
  have hc : Continuous (fun y => G.C T (pin r y) ^ t / p t ^ T.card) :=
    (((G.continuous_C T).comp (continuous_pin r)).rpow_const
      (fun _ => Or.inr ht.le)).div_const _
  rw [← h.setLIntegral_comp_preimage hs hc.measurable.ennreal_ofReal]
  simp only [pin_relativeAngles, C_translate]

theorem Tree.rootedTreeLaw_probability {G : Net V E} {T : Finset E} (hT : G.Tree T)
    (r : V) (ht : 0 < t) : IsProbabilityMeasure (G.rootedTreeLaw r T t) := by
  have := hT.treeLaw_probability ht
  unfold rootedTreeLaw
  infer_instance

/-- Independent differences with the stated one-dimensional densities,
in the fixed-root model. -/
theorem Tree.differences_rootedTreeLaw {G : Net V E} {T : Finset E} (hT : G.Tree T)
    (r : V) (ht : 0 < t) :
    MeasurePreserving (fun y => G.differences T (pin r y)) (G.rootedTreeLaw r T t)
      (Measure.pi fun _ : T => phaseLaw t) := by
  have hm : Measurable (fun y => G.differences T (pin r y)) :=
    ((G.continuous_differences T).comp (continuous_pin r)).measurable
  refine ⟨hm, ?_⟩
  rw [rootedTreeLaw, Measure.map_map hm (relativeAngles_preserving r).measurable,
    show (fun y => G.differences T (pin r y)) ∘ relativeAngles r = G.differences T from
      funext (G.differences_pin_relativeAngles r T)]
  exact (hT.differences_treeLaw ht).map_eq

theorem integral_C_mul_root (J : Finset E) {Z : ({v // v ≠ r} → Phase) → ℝ}
    (hZm : Measurable Z) :
    (∫ y, G.C J (pin r y) * Z y ∂torus {v // v ≠ r}) =
      ∫ x, G.C J x * Z (relativeAngles r x) ∂torus V := by
  have h := relativeAngles_preserving r
  have hm : Measurable (fun y => G.C J (pin r y) * Z y) :=
    ((G.continuous_C J).comp (continuous_pin r)).measurable.mul hZm
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [pin_relativeAngles, C_translate]

theorem treeExpectation_relativeAngles (T : Finset E) (t : ℝ)
    {Z : ({v // v ≠ r} → Phase) → ℝ} (hZm : Measurable Z) :
    G.treeExpectation T t (fun x => Z (relativeAngles r x)) =
      ∫ y, Z y ∂G.rootedTreeLaw r T t := by
  rw [treeExpectation, rootedTreeLaw, integral_map
    (relativeAngles_preserving r).measurable.aemeasurable hZm.aestronglyMeasurable]

end Net
end Networks
