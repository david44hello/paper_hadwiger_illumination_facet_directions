-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Condensation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false

open Finset

namespace Networks
namespace Net

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private lemma capacity_by_orientation (G : Net V E) (o : E → Bool) (S : Finset V) :
    G.capacity S =
      (univ.filter fun e => G.head o e ∈ S ∨ G.tail o e ∈ S).card := by
  unfold capacity
  apply congrArg Finset.card
  ext e
  simp only [mem_filter, mem_univ, true_and]
  cases h : o e <;> simp [head, tail, h, or_comm]

private lemma closed_indeg_of_no_exit (G : Net V E) (o : E → Bool)
    (S : Finset V) (h : ∀ e, G.tail o e ∈ S → G.head o e ∈ S) :
    G.ClosedShore (G.indeg o) S := by
  unfold ClosedShore
  rw [G.sum_indeg_on, capacity_by_orientation G o S]
  apply congrArg Finset.card
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨Or.inl, fun he => he.elim id (h e)⟩

private lemma proper_complement {S : Finset V} (hS : Proper S) :
    Proper Sᶜ := by
  refine ⟨?_, (compl_ne_univ_iff_nonempty S).mpr hS.1⟩
  rw [← compl_ne_univ_iff_nonempty, compl_compl]
  exact hS.2

variable {G : Net V E} {b : V → ℝ} {q : V → C} {c : V → ℕ} {o : E → Bool}

private lemma excess_of_closed (hG : G.Valid b) {S : Finset V}
    (hp : Proper S) (hcl : G.ClosedShore c S) :
    1 ≤ ∑ v ∈ S, ((c v : ℝ) - b v) := by
  unfold ClosedShore at hcl
  rw [sum_sub_distrib, ← Nat.cast_sum, hcl]
  linarith only [G.cut_lower hG S hp]

namespace Components

theorem exists_proper_closedShore (hc : G.Components q c o)
    (hnu : ¬ G.Usable c) :
    ∃ S : Finset V, Proper S ∧ G.ClosedShore c S := by
  by_contra hn
  apply hnu
  intro S hp
  refine lt_of_le_of_ne ?_ (fun h => hn ⟨S, hp, h⟩)
  rw [← hc.base, G.sum_indeg_on, capacity_by_orientation G o S]
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp he).2⟩

theorem sum_deficit_eq_zero (hc : G.Components q c o) (hG : G.Valid b) :
    (∑ v, (b v - c v)) = 0 := by
  rw [sum_sub_distrib, G.sum_demands hG, ← Nat.cast_sum, ← hc.base,
    G.sum_indeg, sub_self]

theorem positive_errors_eq (hc : G.Components q c o) (hG : G.Valid b) :
    (∑ v, max (b v - c v) 0) = ∑ v, max ((c v : ℝ) - b v) 0 := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (hc.sum_deficit_eq_zero hG)
  refine sum_congr rfl fun v _ => ?_
  simpa only [neg_sub] using max_zero_sub_max_neg_zero_eq_self (b v - c v)

variable [Fintype C] [DecidableEq C]

theorem card_ge_two (hc : G.Components q c o) (hnu : ¬ G.Usable c) :
    2 ≤ Fintype.card C := by
  obtain ⟨S, hp, hcl⟩ := hc.exists_proper_closedShore hnu
  obtain ⟨v, hv⟩ := hp.1
  have hn : ¬ ∀ w, w ∈ S := fun h => hp.2 (eq_univ_of_forall h)
  obtain ⟨w, hw⟩ := not_forall.mp hn
  exact Fintype.one_lt_card_iff.mpr
    ⟨q v, q w, fun h => hw (((hc.same v w).mp h S hcl).mp hv)⟩

theorem proper_fiber (hc : G.Components q c o) (hC : 2 ≤ Fintype.card C)
    (x : C) : Proper (shore q {x}) := by
  obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hC x
  obtain ⟨v, hv⟩ := hc.onto x
  obtain ⟨w, hw⟩ := hc.onto y
  refine ⟨⟨v, by simp [shore, hv]⟩, ?_⟩
  intro hall
  have hn : w ∉ shore q {x} := by simp [shore, hw, hy]
  rw [hall] at hn
  exact hn (mem_univ w)

theorem exists_source_sink (hc : G.Components q c o)
    (hC : 2 ≤ Fintype.card C) :
    ∃ a z : C, (∀ e, (G.dag q o).right e ≠ a) ∧
      (∀ e, (G.dag q o).left e ≠ z) := by
  obtain ⟨f, hf⟩ := hc.ascending
  have hlt (e : G.Outside q) :
      f ((G.dag q o).left e) < f ((G.dag q o).right e) :=
    hf e.val e.property
  obtain ⟨x, _, _⟩ := Fintype.one_lt_card_iff.mp hC
  have hne : (univ : Finset C).Nonempty := ⟨x, mem_univ x⟩
  obtain ⟨a, _, ha⟩ := exists_min_image univ f hne
  obtain ⟨z, _, hz⟩ := exists_max_image univ f hne
  refine ⟨a, z, ?_, ?_⟩
  · intro e he
    have h := hlt e
    rw [he] at h
    exact h.not_ge (ha _ (mem_univ _))
  · intro e he
    have h := hlt e
    rw [he] at h
    exact h.not_ge (hz _ (mem_univ _))

theorem closedShore_of_no_exit (hc : G.Components q c o) {S : Finset C}
    (hS : ∀ e, (G.dag q o).left e ∈ S → (G.dag q o).right e ∈ S) :
    G.ClosedShore c (shore q S) := by
  rw [← hc.base]
  apply closed_indeg_of_no_exit
  intro e ht
  simp only [shore, mem_filter, mem_univ, true_and] at ht ⊢
  by_cases he : q (G.left e) = q (G.right e)
  · cases ho : o e <;> simpa [head, tail, ho, he] using ht
  · exact hS ⟨e, he⟩ ht

theorem sink_excess (hc : G.Components q c o) (hG : G.Valid b)
    (hC : 2 ≤ Fintype.card C) (z : C)
    (hz : ∀ e, (G.dag q o).left e ≠ z) :
    1 ≤ ∑ v ∈ shore q {z}, ((c v : ℝ) - b v) := by
  apply excess_of_closed hG (hc.proper_fiber hC z)
  apply hc.closedShore_of_no_exit
  intro e he
  exact (hz e (mem_singleton.mp he)).elim

theorem source_deficit (hc : G.Components q c o) (hG : G.Valid b)
    (hC : 2 ≤ Fintype.card C) (a : C)
    (ha : ∀ e, (G.dag q o).right e ≠ a) :
    1 ≤ ∑ v ∈ shore q {a}, (b v - c v) := by
  have hcl : G.ClosedShore c ((shore q {a})ᶜ) := by
    have hcomp : (shore q {a})ᶜ = shore q ({a}ᶜ : Finset C) := by
      ext v
      simp [shore]
    rw [hcomp]
    apply hc.closedShore_of_no_exit
    intro e _
    exact mem_compl.mpr fun hm => ha e (mem_singleton.mp hm)
  have hp := proper_complement (hc.proper_fiber hC a)
  have h := excess_of_closed hG hp hcl
  have ht := hc.sum_deficit_eq_zero hG
  rw [← sum_add_sum_compl (shore q {a})] at ht
  rw [eq_neg_of_add_eq_zero_left ht, ← sum_neg_distrib]
  simpa only [neg_sub] using h

theorem positive_sum_compl_lt_one {d : V → ℝ} {T : Finset V}
    (he : (∑ v, max (d v) 0) < 2)
    (hT : 1 ≤ ∑ v ∈ T, d v) :
    (∑ v ∈ Tᶜ, max (d v) 0) < 1 := by
  have h' : 1 ≤ ∑ v ∈ T, max (d v) 0 :=
    hT.trans (sum_le_sum fun v _ => le_max_left _ _)
  rw [← sum_add_sum_compl T] at he
  linarith only [h', he]

theorem error_outside_sink_lt_one (hc : G.Components q c o)
    (hG : G.Valid b) (hC : 2 ≤ Fintype.card C)
    (he : (∑ v, max ((c v : ℝ) - b v) 0) < 2)
    (z : C) (hz : ∀ e, (G.dag q o).left e ≠ z) :
    (∑ v ∈ (shore q {z})ᶜ, max ((c v : ℝ) - b v) 0) < 1 :=
  positive_sum_compl_lt_one he (hc.sink_excess hG hC z hz)

private lemma sum_lt_one_of_subset {d : V → ℝ} {T U : Finset V}
    (hT : (∑ v ∈ T, max (d v) 0) < 1) (hU : U ⊆ T) :
    (∑ v ∈ U, d v) < 1 := by
  calc
    (∑ v ∈ U, d v) ≤ ∑ v ∈ U, max (d v) 0 :=
      sum_le_sum fun v _ => le_max_left _ _
    _ ≤ ∑ v ∈ T, max (d v) 0 :=
      sum_le_sum_of_subset_of_nonneg hU (fun v _ _ => le_max_right _ _)
    _ < 1 := hT

private lemma shore_avoids (q : V → C) {S : Finset C} {x : C}
    (hx : x ∉ S) : shore q S ⊆ (shore q {x})ᶜ := by
  intro v hv
  simp only [shore, mem_filter, mem_univ, true_and, mem_compl,
    mem_singleton] at hv ⊢
  intro he
  exact hx (he ▸ hv)

private lemma incident_of_small_compl {I : Type} (p : I → C)
    {d : V → ℝ} {x : C}
    (h : ∀ y : C, (∀ i, p i ≠ y) → 1 ≤ ∑ v ∈ shore q {y}, d v)
    (hx : (∑ v ∈ (shore q {x})ᶜ, max (d v) 0) < 1) :
    ∀ y, y ≠ x → ∃ i, p i = y := by
  intro y hy
  by_contra hn
  have hlarge := h y (fun i hi => hn ⟨i, hi⟩)
  have hmiss : x ∉ ({y} : Finset C) :=
    fun hm => hy (mem_singleton.mp hm).symm
  exact (not_lt_of_ge hlarge)
    (sum_lt_one_of_subset hx (shore_avoids q hmiss))

private lemma separating_positive {a z : C}
    (ha : 1 ≤ ∑ v ∈ shore q {a}, (b v - c v))
    (hz : (∑ v ∈ (shore q {z})ᶜ, max ((c v : ℝ) - b v) 0) < 1)
    (S : Finset C) (haS : a ∈ S) (hzS : z ∉ S) :
    0 < ∑ v ∈ shore q S, (b v - c v) := by
  have hsub : shore q {a} ⊆ shore q S := by
    intro v hv
    simp only [shore, mem_filter, mem_univ, true_and, mem_singleton] at hv ⊢
    rw [hv]
    exact haS
  have hrest : shore q S \ shore q {a} ⊆ (shore q {z})ᶜ := by
    intro v hv
    exact shore_avoids q hzS (mem_sdiff.mp hv).1
  have hlt := sum_lt_one_of_subset hz hrest
  rw [← sum_sdiff hsub, sum_sub_distrib, sum_sub_distrib]
  rw [sum_sub_distrib] at ha hlt
  linarith only [ha, hlt]

theorem exists_ends (hc : G.Components q c o) (hG : G.Valid b)
    (hnu : ¬ G.Usable c)
    (he : (∑ v, max ((c v : ℝ) - b v) 0) < 2) :
    ∃ a z : C, (G.dag q o).Ends a z ∧
      (1 ≤ ∑ v ∈ shore q {a}, (b v - c v)) ∧
      (∀ S : Finset C, a ∈ S → z ∉ S →
        0 < ∑ v ∈ shore q S, (b v - c v)) := by
  have hC := hc.card_ge_two hnu
  obtain ⟨a, z, ha, hz⟩ := hc.exists_source_sink hC
  have hA := hc.source_deficit hG hC a ha
  have hZ := hc.sink_excess hG hC z hz
  have he' : (∑ v, max (b v - c v) 0) < 2 := by
    rw [hc.positive_errors_eq hG]
    exact he
  have houtA := positive_sum_compl_lt_one he' hA
  have houtZ := positive_sum_compl_lt_one he hZ
  have hne : a ≠ z := by
    intro h
    rw [h, sum_sub_distrib] at hA
    rw [sum_sub_distrib] at hZ
    linarith only [hA, hZ]
  refine ⟨a, z, ⟨hne, ha, hz, ?_, ?_⟩, hA, ?_⟩
  · exact incident_of_small_compl (G.dag q o).right
      (hc.source_deficit hG hC) houtA
  · exact incident_of_small_compl (G.dag q o).left
      (hc.sink_excess hG hC) houtZ
  · exact separating_positive hA houtZ

end Components
end Net
end Networks
