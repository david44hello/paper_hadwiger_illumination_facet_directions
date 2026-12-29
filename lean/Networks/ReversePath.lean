-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Condensation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

namespace Net

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem UnitFlow.sum_cut {G : Net V E} {a z : V} {P : Finset E}
    (hP : G.UnitFlow a z P) (S : Finset V) :
    (∑ e ∈ P, ((if G.left e ∈ S then (1 : ℝ) else 0) -
      (if G.right e ∈ S then 1 else 0))) =
      (if a ∈ S then 1 else 0) - (if z ∈ S then 1 else 0) := by
  have hs : (∑ v ∈ S, ∑ e ∈ P,
      ((if G.left e = v then (1 : ℝ) else 0) -
       (if G.right e = v then 1 else 0))) =
      ∑ v ∈ S, ((if a = v then (1 : ℝ) else 0) -
        (if z = v then 1 else 0)) :=
    sum_congr rfl fun v _ => hP v
  rw [sum_comm] at hs
  simpa only [sum_sub_distrib, sum_ite_eq] using hs

variable (G : Net V E)

omit [Fintype V] [DecidableEq E] in
private theorem reversal_heads_subset (o : E → Bool) (T : Finset V) :
    (univ.filter fun e => G.head o e ∈ T) ⊆
      (univ.filter fun e => G.left e ∈ T ∨ G.right e ∈ T) := by
  intro e he
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  cases ho : o e <;> simp [head, ho] at he <;> simp [he]

private theorem reversal_closed_tail (o : E → Bool) (T : Finset V)
    (h : G.capacity T ≤ ∑ v ∈ T, G.indeg o v)
    (e : E) (ht : G.tail o e ∈ T) : G.head o e ∈ T := by
  rw [capacity, G.sum_indeg_on] at h
  have heq := eq_of_subset_of_card_le (reversal_heads_subset G o T) h
  have hm : e ∈ univ.filter (fun i => G.left i ∈ T ∨ G.right i ∈ T) := by
    simp only [mem_filter, mem_univ, true_and]
    cases ho : o e <;> simp [tail, ho] at ht <;> simp [ht]
  rw [← heq] at hm
  exact (mem_filter.mp hm).2

omit [Fintype V] in
theorem indeg_changeAlong_sub (q : V → C) (u : E → Bool)
    (P : Finset (G.Outside q)) (v : V) :
    (G.indeg (G.changeAlong q u P) v : ℝ) - (G.indeg u v : ℝ) =
      ∑ e ∈ P, ((if G.tail u e.val = v then (1 : ℝ) else 0) -
        (if G.head u e.val = v then 1 else 0)) := by
  let hit (w : V) : ℝ := if w = v then 1 else 0
  let d (e : E) : ℝ :=
    hit (G.head (G.changeAlong q u P) e) - hit (G.head u e)
  calc
    _ = ∑ e, d e := by
      simp only [d, hit, indeg, sum_sub_distrib, sum_boole]
    _ = ∑ e ∈ P.image Subtype.val, d e := by
      symm
      refine sum_subset (subset_univ _) fun e _ he => ?_
      have hh : G.head (G.changeAlong q u P) e = G.head u e := by
        unfold head changeAlong
        rw [ite_eq_right he]
      exact sub_eq_zero.mpr (congrArg hit hh)
    _ = _ := by
      rw [sum_image Subtype.coe_injective.injOn]
      refine sum_congr rfl fun e he => ?_
      have hm : e.val ∈ P.image Subtype.val := mem_image_of_mem _ he
      have hh : G.head (G.changeAlong q u P) e.val = G.tail u e.val := by
        unfold head tail changeAlong
        rw [ite_eq_left hm]
        cases u e.val <;> rfl
      exact congrArg (fun w => hit w - hit (G.head u e.val)) hh

variable {G} {q : V → C} {c : V → ℕ} {o : E → Bool}

omit [Fintype V] in
theorem Components.indeg_changeAlong_eq (hc : G.Components q c o)
    (P : Finset (G.Outside q)) (u : E → Bool) (hu : G.indeg u = c) :
    G.indeg (G.changeAlong q u P) = G.indeg (G.changeAlong q o P) := by
  funext v
  have hd : (G.indeg (G.changeAlong q u P) v : ℝ) - (G.indeg u v : ℝ) =
      (G.indeg (G.changeAlong q o P) v : ℝ) - (G.indeg o v : ℝ) := by
    rw [G.indeg_changeAlong_sub, G.indeg_changeAlong_sub]
    refine sum_congr rfl fun e _ => ?_
    have he := hc.fixed u hu e.val e.property
    have ht : G.tail u e.val = G.tail o e.val := by
      unfold tail
      rw [he]
    have hh : G.head u e.val = G.head o e.val := by
      unfold head
      rw [he]
    exact congrArg₂ (fun x y : V =>
      (if x = v then (1 : ℝ) else 0) -
      (if y = v then 1 else 0)) ht hh
  rw [hu, hc.base, sub_left_inj] at hd
  exact Nat.cast_inj.mp hd

variable [DecidableEq C]

private theorem reversal_sum_indicator (q : V → C) (S : Finset C) (w : V) :
    (∑ v ∈ shore q S, if w = v then (1 : ℝ) else 0) =
      (if q w ∈ S then 1 else 0) := by
  rw [sum_ite_eq]
  have hw : w ∈ shore q S ↔ q w ∈ S := by
    simp only [shore, mem_filter, mem_univ, true_and]
  by_cases h : q w ∈ S
  · rw [ite_eq_left (hw.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hw.mp h), ite_eq_right h]

theorem sum_indeg_changeAlong_shore {a z : C} {P : Finset (G.Outside q)}
    (hP : (G.dag q o).UnitFlow a z P) (S : Finset C) :
    (∑ v ∈ shore q S, (G.indeg (G.changeAlong q o P) v : ℝ)) -
      (∑ v ∈ shore q S, (G.indeg o v : ℝ)) =
      (if a ∈ S then 1 else 0) - (if z ∈ S then 1 else 0) := by
  rw [← sum_sub_distrib]
  simp only [G.indeg_changeAlong_sub]
  rw [sum_comm]
  refine Eq.trans ?_ (UnitFlow.sum_cut hP S)
  refine sum_congr rfl fun e _ => ?_
  rw [sum_sub_distrib]
  exact congrArg₂ (fun x y : ℝ => x - y)
    (reversal_sum_indicator q S (G.tail o e.val))
    (reversal_sum_indicator q S (G.head o e.val))

private theorem reversal_closed_is_shore (hc : G.Components q c o)
    (P : Finset (G.Outside q)) (T : Finset V)
    (hT : G.capacity T ≤ ∑ v ∈ T, G.indeg (G.changeAlong q o P) v) :
    ∃ S : Finset C, T = shore q S := by
  refine ⟨T.image q, ?_⟩
  ext w
  simp only [shore, mem_filter, mem_univ, true_and]
  constructor
  · intro hw
    exact mem_image_of_mem q hw
  · intro hw
    obtain ⟨v, hv, hvw⟩ := mem_image.mp hw
    by_contra hn
    obtain ⟨e, hi, ht, hh⟩ := hc.inside T ⟨v, hv, w, hn, hvw⟩
    have hnP : e ∉ P.image Subtype.val := by
      intro he
      obtain ⟨i, _, rfl⟩ := mem_image.mp he
      exact i.property hi
    have h := reversal_closed_tail G (G.changeAlong q o P) T hT e
    simp only [tail, head, changeAlong, ite_eq_right hnP] at h
    exact hh (h ht)

variable [Fintype C]

omit [Fintype V] [DecidableEq E] in
theorem Components.ends_of_closed (hc : G.Components q c o) {a z : C}
    (hend : (G.dag q o).Ends a z) (S : Finset C) (hS : Proper S)
    (hclosed : ∀ e, (G.dag q o).left e ∈ S → (G.dag q o).right e ∈ S) :
    z ∈ S ∧ a ∉ S := by
  obtain ⟨f, hf⟩ := hc.ascending
  have hinc (e : G.Outside q) :
      f ((G.dag q o).left e) < f ((G.dag q o).right e) :=
    hf e.val e.property
  constructor
  · obtain ⟨v, hv, hmax⟩ := exists_max_image S f hS.1
    by_cases hvz : v = z
    · subst v
      exact hv
    obtain ⟨e, rfl⟩ := hend.next v hvz
    exact (not_lt_of_ge (hmax _ (hclosed e hv)) (hinc e)).elim
  · have hn : (Sᶜ : Finset C).Nonempty :=
      nonempty_of_ne_empty (mt (Finset.compl_eq_empty_iff S).mp hS.2)
    obtain ⟨v, hv, hmin⟩ := exists_min_image Sᶜ f hn
    by_cases hva : v = a
    · subst v
      exact mem_compl.mp hv
    obtain ⟨e, rfl⟩ := hend.prev v hva
    have hl : (G.dag q o).left e ∈ Sᶜ :=
      mem_compl.mpr (mt (hclosed e) (mem_compl.mp hv))
    exact (not_lt_of_ge (hmin _ hl) (hinc e)).elim

private theorem reversal_closed_ends (hc : G.Components q c o) {a z : C}
    (hend : (G.dag q o).Ends a z) (S : Finset C)
    (hS : Proper (shore q S)) (h : G.ClosedShore c (shore q S)) :
    z ∈ S ∧ a ∉ S := by
  have hp : Proper S := by
    obtain ⟨⟨v, hv⟩, hne⟩ := hS
    refine ⟨⟨q v, (mem_filter.mp hv).2⟩, ?_⟩
    intro hu
    apply hne
    simp [shore, hu]
  have hcap : G.capacity (shore q S) ≤ ∑ v ∈ shore q S, G.indeg o v := by
    rw [hc.base]
    unfold ClosedShore at h
    exact le_of_eq h.symm
  apply hc.ends_of_closed hend S hp
  intro e he
  have ht : G.tail o e.val ∈ shore q S :=
    mem_filter.mpr ⟨mem_univ _, he⟩
  have hh := reversal_closed_tail G o (shore q S) hcap e.val ht
  exact (mem_filter.mp hh).2

variable {b : V → ℝ}

private theorem reversal_strict_on_shore (hc : G.Components q c o)
    (hG : G.Valid b) {a z : C} (hend : (G.dag q o).Ends a z)
    (hpos : ∀ S : Finset C, a ∈ S → z ∉ S →
      0 < ∑ v ∈ shore q S, (b v - c v))
    {P : Finset (G.Outside q)} (hP : (G.dag q o).UnitFlow a z P)
    (S : Finset C) (hS : Proper (shore q S)) :
    (∑ v ∈ shore q S, G.indeg (G.changeAlong q o P) v) <
      G.capacity (shore q S) := by
  have hle : (∑ v ∈ shore q S, c v) ≤ G.capacity (shore q S) := by
    rw [← hc.base, G.sum_indeg_on, capacity]
    exact card_le_card (reversal_heads_subset G o (shore q S))
  have hd := sum_indeg_changeAlong_shore hP S
  rw [hc.base] at hd
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_sum]
  by_cases hclosed : G.ClosedShore c (shore q S)
  · obtain ⟨hz, ha⟩ := reversal_closed_ends hc hend S hS hclosed
    rw [ite_eq_right ha, ite_eq_left hz] at hd
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum] at hle
    linarith only [hd, hle]
  unfold ClosedShore at hclosed
  have hlt := lt_of_le_of_ne hle hclosed
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_sum] at hlt
  by_cases ha : a ∈ S
  · by_cases hz : z ∈ S
    · rw [ite_eq_left ha, ite_eq_left hz] at hd
      linarith only [hd, hlt]
    · have hp := hpos S ha hz
      rw [sum_sub_distrib] at hp
      rw [ite_eq_left ha, ite_eq_right hz] at hd
      linarith only [hd, hp, G.cut_lower hG (shore q S) hS]
  · rw [ite_eq_right ha] at hd
    have hn : (0 : ℝ) ≤ (if z ∈ S then (1 : ℝ) else 0) :=
      ite_nonneg zero_le_one le_rfl
    linarith only [hd, hlt, hn]

variable (G)

theorem usable_changeAlong (hc : G.Components q c o) (hG : G.Valid b)
    (a z : C) (hend : (G.dag q o).Ends a z)
    (hpos : ∀ S : Finset C, a ∈ S → z ∉ S →
      0 < ∑ v ∈ shore q S, (b v - c v))
    (P : Finset (G.Outside q)) (hP : (G.dag q o).UnitFlow a z P)
    (u : E → Bool) (hu : G.indeg u = c) :
    G.Usable (G.indeg (G.changeAlong q u P)) := by
  rw [hc.indeg_changeAlong_eq P u hu]
  intro T hT
  by_contra h
  obtain ⟨S, rfl⟩ := reversal_closed_is_shore hc P T (le_of_not_gt h)
  exact h (reversal_strict_on_shore hc hG hend hpos hP S hT)

end Net
end Networks
