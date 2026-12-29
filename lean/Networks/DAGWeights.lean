-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Condensation

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

namespace Net

variable {C V E : Type} [Fintype C] [DecidableEq C]
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private theorem sum_outside (G : Net V E) (q : V → C)
    {M : Type} [AddCommMonoid M] (f : G.Outside q → M) (g : E → M)
    (hi : ∀ e, q (G.left e) = q (G.right e) → g e = 0)
    (he : ∀ e : G.Outside q, f e = g e.val) :
    (∑ e, f e) = ∑ e, g e := by
  refine Fintype.sum_of_injective (fun e : G.Outside q => e.val)
    Subtype.val_injective f g ?_ he
  intro e h
  apply hi e
  by_contra hn
  exact h ⟨⟨e, hn⟩, rfl⟩

private theorem sum_total_sub_indeg (G : Net V E) (p : E → ℝ)
    (o : E → Bool) (T : Finset V) :
    (∑ v ∈ T, (G.total p v - (G.indeg o v : ℝ))) =
      ∑ e : E, ((if G.left e ∈ T then p e else 0) +
        (if G.right e ∈ T then 1 - p e else 0) -
        (if G.head o e ∈ T then 1 else 0)) := by
  rw [sum_sub_distrib, ← Nat.cast_sum, G.sum_indeg_on, ← sum_boole]
  unfold total
  rw [sum_comm, ← sum_sub_distrib]
  simp only [G.share_sum]

variable {G : Net V E} {q : V → C} {c : V → ℕ}
variable {o u : E → Bool} {b : V → ℝ} {p : E → ℝ}

theorem Components.outflow_away (hc : G.Components q c o)
    (hp : p ∈ G.body b) (S : Finset C) :
    (G.dag q o).Outflow (G.away q o p) S =
      ∑ v ∈ shore q S, (b v - (c v : ℝ)) := by
  rw [← hp.2, ← hc.base, sum_total_sub_indeg]
  unfold Outflow
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_outside G q _ _ ?_ ?_
  · intro e he
    cases ho : o e <;> by_cases hr : q (G.right e) ∈ S <;>
      simp [shore, head, ho, he, hr] <;> linarith
  · intro e
    cases ho : o e.val <;>
      by_cases hl : q (G.left e.val) ∈ S <;>
      by_cases hr : q (G.right e.val) ∈ S <;>
      simp [dag, tail, head, away, shore, ho, hl, hr] <;> linarith

private theorem respects_outside (hc : G.Components q c o)
    (hu : G.indeg u = c) (hr : Respects u p) (e : G.Outside q) :
    (p e.val = 0 → o e.val = false) ∧
      (p e.val = 1 → o e.val = true) := by
  rw [← hc.fixed u hu e.val e.property]
  exact hr e.val

theorem Components.away_bounds (hc : G.Components q c o)
    (hp : p ∈ G.body b) (hu : G.indeg u = c) (hr : Respects u p)
    (e : G.Outside q) :
    0 ≤ G.away q o p e ∧ G.away q o p e < 1 := by
  have he := respects_outside hc hu hr e
  unfold away
  by_cases ho : o e.val = true
  · rw [if_pos ho]
    refine ⟨sub_nonneg.mpr (hp.1 e.val).2, sub_lt_self _ ?_⟩
    refine lt_of_le_of_ne (hp.1 e.val).1 fun hz => ?_
    exact Bool.false_ne_true ((he.1 hz.symm).symm.trans ho)
  · rw [if_neg ho]
    exact ⟨(hp.1 e.val).1,
      lt_of_le_of_ne (hp.1 e.val).2 (fun h1 => ho (he.2 h1))⟩

theorem Components.respects_changeAlong (hc : G.Components q c o)
    (hu : G.indeg u = c) (hr : Respects u p)
    (P : Finset (G.Outside q)) (hP : ∀ e ∈ P, 0 < G.away q o p e) :
    Respects (G.changeAlong q u P) p := by
  intro i
  by_cases hi : i ∈ P.image Subtype.val
  · obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    have h := respects_outside hc hu hr e
    have hpos := hP e he
    constructor
    · intro hz
      simp [away, h.1 hz, hz] at hpos
    · intro h1
      simp [away, h.2 h1, h1] at hpos
  · simpa only [changeAlong, if_neg hi] using hr i

private theorem proper_shore (hq : Function.Surjective q)
    {S : Finset C} (hS : Proper S) : Proper (shore q S) := by
  constructor
  · obtain ⟨a, ha⟩ := hS.1
    obtain ⟨v, rfl⟩ := hq a
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  · intro h
    apply hS.2
    ext a
    obtain ⟨v, rfl⟩ := hq a
    have hv : v ∈ shore q S := by
      rw [h]
      exact mem_univ _
    exact iff_of_true (mem_filter.mp hv).2 (mem_univ _)

private theorem dag_cut_card (G : Net V E) (q : V → C)
    (o : E → Bool) (S : Finset C) :
    (univ.filter fun e : G.Outside q =>
      ¬ ((G.dag q o).left e ∈ S ↔ (G.dag q o).right e ∈ S)).card =
    (univ.filter fun e : E =>
      ¬ (G.left e ∈ shore q S ↔ G.right e ∈ shore q S)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  refine sum_outside G q _ _ ?_ ?_
  · intro e he
    simp [shore, he]
  · intro e
    cases ho : o e.val <;>
      by_cases hl : q (G.left e.val) ∈ S <;>
      by_cases hr : q (G.right e.val) ∈ S <;>
      simp [dag, tail, head, shore, ho, hl, hr]

theorem Components.tripleCut_dag (hc : G.Components q c o)
    (ht : G.TripleCut) : (G.dag q o).TripleCut := by
  intro S hS
  rw [dag_cut_card]
  exact ht (shore q S) (proper_shore hc.onto hS)

end Net
end Networks
