-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Extending a fractional tree packing by a star -/

@[expose] public section

noncomputable section
open Finset

set_option autoImplicit false

namespace Networks

variable {V E : Type}

lemma Proper.exists_opposite [Fintype V] {S : Finset V} (hS : Proper S) (r : V) :
    ∃ v : V, ¬ (v ∈ S ↔ r ∈ S) := by
  by_cases hr : r ∈ S
  · have h : ¬ ∀ v : V, v ∈ S :=
      fun hall => hS.2 (eq_univ_of_forall hall)
    obtain ⟨v, hv⟩ := not_forall.mp h
    exact ⟨v, fun hvr => hv (hvr.mpr hr)⟩
  · obtain ⟨v, hv⟩ := hS.1
    exact ⟨v, fun hvr => hr (hvr.mp hv)⟩

namespace Net

/-- Append a new edge from each nonroot vertex to the root. -/
def addStar (G : Net V E) (r : V) : Net V (E ⊕ {v : V // v ≠ r}) where
  left := Sum.elim G.left (fun v => v.val)
  right := Sum.elim G.right (fun _ => r)

/-- The original edges of an edge set in the enlarged graph. -/
def starLift (r : V) (T : Finset E) : Finset (E ⊕ {v : V // v ≠ r}) :=
  T.disjSum ∅

variable [Fintype V]

lemma tree_starLift (G : Net V E) (r : V) {T : Finset E} (hT : G.Tree T) :
    (G.addStar r).Tree (starLift r T) := by
  refine ⟨?_, ?_⟩
  · intro S hS
    obtain ⟨e, he, hc⟩ := hT.1 S hS
    refine ⟨Sum.inl e, ?_, hc⟩
    exact inl_mem_disjSum.mpr he
  · simpa only [starLift, card_disjSum, card_empty, add_zero] using hT.2

variable [DecidableEq V]

/-- The edge set consisting of precisely the newly appended star. -/
def starEdges (E : Type) (r : V) : Finset (E ⊕ {v : V // v ≠ r}) :=
  (∅ : Finset E).disjSum univ

lemma starEdges_connects (G : Net V E) (r : V) :
    (G.addStar r).Connects (starEdges E r) := by
  intro S hS
  obtain ⟨v, hv⟩ := hS.exists_opposite r
  have hne : v ≠ r := by
    intro h
    subst v
    exact hv Iff.rfl
  refine ⟨Sum.inr ⟨v, hne⟩, ?_, ?_⟩
  · simp only [starEdges, inr_mem_disjSum, mem_univ]
  · exact hv

lemma starEdges_card (E : Type) (r : V) :
    (starEdges E r).card + 1 = Fintype.card V := by
  rw [starEdges, card_disjSum, card_empty, zero_add, card_univ,
    Fintype.card_subtype (fun v : V => v ≠ r), Finset.filter_ne',
    card_erase_add_one (mem_univ r), card_univ]

lemma starEdges_tree (G : Net V E) (r : V) :
    (G.addStar r).Tree (starEdges E r) :=
  ⟨G.starEdges_connects r, starEdges_card E r⟩

variable [Fintype E] [DecidableEq E]

/-- Push the original weights forward along `starLift` and add unit weight
at the new star. -/
def starWeight (r : V) (w : Finset E → ℝ)
    (U : Finset (E ⊕ {v : V // v ≠ r})) : ℝ :=
  (∑ T : Finset E with starLift r T = U, w T) +
    if U = starEdges E r then 1 else 0

lemma starWeight_nonneg (r : V) {w : Finset E → ℝ} (hw : ∀ T, 0 ≤ w T)
    (U : Finset (E ⊕ {v : V // v ≠ r})) :
    0 ≤ starWeight r w U := by
  unfold starWeight
  refine add_nonneg (Finset.sum_nonneg fun T _ => hw T) ?_
  split
  · exact zero_le_one
  · exact le_rfl

lemma starWeight_tree (G : Net V E) (r : V) {w : Finset E → ℝ}
    (hw : ∀ T, w T ≠ 0 → G.Tree T)
    (U : Finset (E ⊕ {v : V // v ≠ r})) (hU : starWeight r w U ≠ 0) :
    (G.addStar r).Tree U := by
  by_cases h : U = starEdges E r
  · rw [h]
    exact G.starEdges_tree r
  rw [starWeight, if_neg h, add_zero] at hU
  obtain ⟨T, hT, hwT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU
  have heq : starLift r T = U := (mem_filter.mp hT).2
  rw [← heq]
  exact G.tree_starLift r (hw T hwT)

/-- Sum the extended weights over an arbitrary family of edge sets. -/
lemma sum_starWeight (r : V) (w : Finset E → ℝ)
    (A : Finset (Finset (E ⊕ {v : V // v ≠ r}))) :
    (∑ U ∈ A, starWeight r w U) =
      (∑ T : Finset E with starLift r T ∈ A, w T) +
        if starEdges E r ∈ A then 1 else 0 := by
  unfold starWeight
  rw [Finset.sum_add_distrib,
    Finset.sum_fiberwise_eq_sum_filter univ A (starLift r) w,
    Finset.sum_ite_eq' A (starEdges E r) (fun _ => (1 : ℝ))]

lemma starWeight_total (r : V) (w : Finset E → ℝ) :
    (∑ U, starWeight r w U) = (∑ T, w T) + 1 := by
  rw [sum_starWeight]
  simp only [mem_univ, filter_true, if_true]

lemma starWeight_load (r : V) {w : Finset E → ℝ}
    (hw : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1)
    (e : E ⊕ {v : V // v ≠ r}) :
    (∑ U : Finset (E ⊕ {v : V // v ≠ r}) with e ∈ U, starWeight r w U) ≤ 1 := by
  rw [sum_starWeight]
  cases e with
  | inl e =>
    simpa only [mem_filter, mem_univ, true_and, starLift, starEdges,
      inl_mem_disjSum, notMem_empty, if_false, add_zero] using hw e
  | inr v =>
    simp only [mem_filter, mem_univ, true_and, starLift, starEdges,
      inr_mem_disjSum, notMem_empty, filter_false, sum_empty, if_true,
      zero_add, le_refl]

/-- Appending a star increases the fractional spanning tree packing
weight by one. -/
theorem packing_addStar (G : Net V E) (r : V) {t : ℝ} (h : G.Packing t) :
    (G.addStar r).Packing (t + 1) := by
  obtain ⟨w, hnonneg, htree, htotal, hload⟩ := h
  refine ⟨starWeight r w, starWeight_nonneg r hnonneg,
    G.starWeight_tree r htree, ?_, starWeight_load r hload⟩
  rw [starWeight_total, htotal]

end Net
end Networks

end
