-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.IntegralAngles
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! ## Tree differences send uniform angles to uniform angles -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real

namespace Networks

namespace Net

variable {V E : Type} [DecidableEq V] {G : Net V E}

/-- A crossing edge allows an arbitrary new difference while the angles
on the visited set remain fixed. -/
private theorem extend_phase {S : Finset V} {e : E} (he : G.Crosses S e)
    (x : V → Phase) (a : Phase) :
    ∃ v ∉ S, ∃ y : V → Phase, (∀ w ∈ S, y w = x w) ∧
      G.left e ∈ insert v S ∧ G.right e ∈ insert v S ∧ y (G.left e) - y (G.right e) = a := by
  by_cases hl : G.left e ∈ S
  · have hr : G.right e ∉ S := fun h => he (iff_of_true hl h)
    refine ⟨G.right e, hr, fun w => if w ∈ S then x w else x (G.left e) - a,
      fun w hw => ite_eq_left hw, mem_insert_of_mem hl, mem_insert_self _ _, ?_⟩
    simp [hl, hr]
  · have hr : G.right e ∈ S := by
      by_contra h
      exact he (iff_of_false hl h)
    refine ⟨G.left e, hl, fun w => if w ∈ S then x w else a + x (G.right e),
      fun w hw => ite_eq_left hw, mem_insert_self _ _, mem_insert_of_mem hr, ?_⟩
    simp [hl, hr]

variable [Fintype V] {T : Finset E}

/-- Grow a set of visited vertices, keeping one satisfied edge per vertex
after the first. Maximality forces all vertices to be visited. The tree
cardinality condition then forces every edge of T to have been used. -/
theorem Tree.differences_surjective (hT : G.Tree T) :
    Function.Surjective (G.differences T) := by
  classical
  intro d
  let a : E → Phase := fun e => if h : e ∈ T then d ⟨e, h⟩ else 0
  let good : Finset V → Prop := fun S => S.Nonempty ∧
    ∃ U : Finset E, U ⊆ T ∧ U.card + 1 = S.card ∧ ∃ x : V → Phase,
      ∀ e ∈ U, G.left e ∈ S ∧ G.right e ∈ S ∧ x (G.left e) - x (G.right e) = a e
  have hcard := hT.2
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hne : (univ.filter good).Nonempty := by
    refine ⟨{r}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty _, ∅, empty_subset _,
      by simp, 0, ?_⟩⟩
    simp
  obtain ⟨S, hS, hmax⟩ := exists_max_image _ Finset.card hne
  obtain ⟨hSne, U, hUT, hUS, x, hx⟩ := (mem_filter.mp hS).2
  have hfull : S = univ := by
    by_contra hn
    obtain ⟨e, he, hc⟩ := hT.1 S ⟨hSne, hn⟩
    have heU : e ∉ U := fun h => hc (iff_of_true (hx e h).1 (hx e h).2.1)
    obtain ⟨v, hv, y, hy, hl, hr, hd⟩ := extend_phase hc x (a e)
    have hgood : good (insert v S) := by
      refine ⟨insert_nonempty _ _, insert e U, insert_subset he hUT, ?_, y, ?_⟩
      · rw [card_insert_of_notMem heU, card_insert_of_notMem hv, hUS]
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact ⟨hl, hr, hd⟩
        obtain ⟨h₁, h₂, h₃⟩ := hx f hf
        exact ⟨mem_insert_of_mem h₁, mem_insert_of_mem h₂, by rw [hy _ h₁, hy _ h₂, h₃]⟩
    have := hmax _ (mem_filter.mpr ⟨mem_univ _, hgood⟩)
    rw [card_insert_of_notMem hv] at this
    omega
  rw [hfull, card_univ] at hUS
  have hEq := eq_of_subset_of_card_le hUT (by omega)
  refine ⟨x, ?_⟩
  funext e
  have he : e.val ∈ U := hEq.symm ▸ e.property
  change x (G.left e) - x (G.right e) = d e
  simpa only [a, dite_eq_left e.property] using (hx e he).2.2

/-- Haar invariance converts surjectivity into joint independence and
uniformity of the tree differences. -/
theorem Tree.differences_preserving (hT : G.Tree T) :
    MeasurePreserving (G.differences T) (torus V) (torus T) :=
  AddMonoidHom.measurePreserving (G.continuous_differences T)
    hT.differences_surjective (by simp)

omit [DecidableEq V] [Fintype V] in
theorem prod_halfCos_differences (G : Net V E) (T : Finset E) (x : V → Phase) (t : ℝ) :
    (∏ e : T, halfCos (G.differences T x e) ^ t) = G.C T x ^ t := by
  change (∏ e : T, halfCos (x (G.left e) - x (G.right e)) ^ t) = _
  rw [prod_coe_sort T (fun e => halfCos (x (G.left e) - x (G.right e)) ^ t)]
  exact Real.finsetProd_rpow T _ (fun _ _ => halfCos_nonneg _) _

theorem Tree.integral_C_rpow (hT : G.Tree T) {t : ℝ} (ht : 0 < t) :
    (∫ x, G.C T x ^ t ∂torus V) = p t ^ (Fintype.card V - 1) := by
  let f : (T → Phase) → ℝ := fun y => ∏ e, halfCos (y e) ^ t
  have hf : Continuous f := by
    unfold f
    fun_prop (disch := positivity)
  have hcard : Fintype.card T = Fintype.card V - 1 := by
    rw [Fintype.card_coe, ← hT.2, Nat.add_sub_cancel]
  calc
    _ = ∫ y, f y ∂(torus V).map (G.differences T) := by
      rw [integral_map (G.continuous_differences T).measurable.aemeasurable
        hf.aestronglyMeasurable]
      simp only [f, prod_halfCos_differences]
    _ = _ := by
      rw [hT.differences_preserving.map_eq, ← hcard]
      exact integral_fintype_prod_eq_pow (fun x => halfCos x ^ t)

end Net
end Networks
