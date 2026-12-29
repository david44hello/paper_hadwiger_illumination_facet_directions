-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Condensation
public import Mathlib.Data.Fintype.BigOperators

/-! # Contracting a nonloop edge

Delete the left endpoint, redirect its incidences to the right endpoint, and
retain all edges except the chosen one. Parallel copies become loops. The
real totals and integral demands both lose a unit at the merged vertex.
-/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open Finset

variable {V E : Type} {G : Net V E}

/-- An edge together with the condition needed to identify its endpoints. -/
structure Contraction (G : Net V E) where
  edge : E
  ne : G.left edge ≠ G.right edge

namespace Contraction

variable (C : Contraction G)

abbrev Vert := {v : V // v ≠ G.left C.edge}

abbrev Edge := {i : E // i ≠ C.edge}

def root : C.Vert := ⟨G.right C.edge, C.ne.symm⟩

def restrict {M : Type} (f : E → M) : C.Edge → M := fun i => f i.val

variable [DecidableEq V]

def merge (v : V) : C.Vert := if h : v = G.left C.edge then C.root else ⟨v, h⟩

@[simp] lemma merge_left : C.merge (G.left C.edge) = C.root := by simp [merge]

@[simp] lemma merge_val (v : C.Vert) : C.merge v.val = v := by simp [merge, v.property]

@[simp] lemma merge_right : C.merge (G.right C.edge) = C.root := by
  exact C.merge_val C.root

def net : Net C.Vert C.Edge where
  left i := C.merge (G.left i.val)
  right i := C.merge (G.right i.val)

variable [Fintype V]

lemma card_vert : Fintype.card V = 1 + Fintype.card C.Vert := by
  simpa [Vert] using Fintype.sum_eq_add_sum_subtype_ne (fun _ : V => (1 : ℕ)) (G.left C.edge)

lemma proper_lift {T : Finset C.Vert} (hT : Proper T) : Proper (shore C.merge T) := by
  constructor
  · obtain ⟨w, hw⟩ := hT.1
    exact ⟨w.val, by simp [shore, hw]⟩
  · intro he
    apply hT.2
    ext w
    have h : w.val ∈ shore C.merge T := by rw [he]; exact mem_univ _
    simpa [shore] using h

/-- Sum the entries of a vertex vector on each fibre of the contraction. -/
def push {M : Type} [AddCommMonoid M] (f : V → M) (w : C.Vert) : M :=
  ∑ v with C.merge v = w, f v

lemma push_apply {M : Type} [AddCommMonoid M] (f : V → M) (w : C.Vert) :
    C.push f w = (if C.root = w then f (G.left C.edge) else 0) + f w.val := by
  rw [push, sum_filter, Fintype.sum_eq_add_sum_subtype_ne _ (G.left C.edge)]
  simp

lemma sum_push_on {M : Type} [AddCommMonoid M] (f : V → M) (T : Finset C.Vert) :
    ∑ w ∈ T, C.push f w = ∑ v ∈ shore C.merge T, f v :=
  sum_fiberwise_eq_sum_filter univ T C.merge f

lemma sum_push {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ w, C.push f w = ∑ v, f v := by
  rw [C.sum_push_on]
  simp [shore]

def totals (b : V → ℝ) (w : C.Vert) : ℝ :=
  C.push b w - if C.root = w then 1 else 0

def demand (c : V → ℕ) (w : C.Vert) : ℕ :=
  C.push c w - if C.root = w then 1 else 0

variable [Fintype E] [DecidableEq E]

omit [Fintype V] [DecidableEq V] in
lemma card_edge : Fintype.card E = 1 + Fintype.card C.Edge := by
  simpa [Edge] using Fintype.sum_eq_add_sum_subtype_ne (fun _ : E => (1 : ℕ)) C.edge

lemma dim_eq : C.net.dim = G.dim := by
  unfold dim
  rw [C.card_edge, C.card_vert]
  omega

lemma connected (h : G.Connected) : C.net.Connected := by
  intro T hT
  obtain ⟨i, _, hi⟩ := h _ (C.proper_lift hT)
  have hne : i ≠ C.edge := by
    rintro rfl
    exact hi (by simp [shore])
  refine ⟨⟨i, hne⟩, mem_univ _, ?_⟩
  simpa [Crosses, shore, net] using hi

lemma capacity_lift (T : Finset C.Vert) :
    G.capacity (shore C.merge T) =
      (if C.root ∈ T then 1 else 0) + C.net.capacity T := by
  simp only [capacity, card_filter]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ C.edge]
  simp only [net, shore, mem_filter, mem_univ, true_and, merge_left, merge_right, or_self]
  rfl

lemma push_total (x : E → ℝ) (w : C.Vert) :
    C.push (G.total x) w =
      (if C.root = w then 1 else 0) + C.net.total (C.restrict x) w := by
  unfold push total
  rw [sum_comm, Fintype.sum_eq_add_sum_subtype_ne _ C.edge]
  simp only [G.share_sum, mem_filter, mem_univ, true_and, merge_left, merge_right]
  by_cases h : C.root = w <;> simp [h, net, restrict, share] <;> rfl

lemma push_indeg (o : E → Bool) (w : C.Vert) :
    C.push (G.indeg o) w =
      (if C.root = w then 1 else 0) + C.net.indeg (C.restrict o) w := by
  rw [push, G.sum_indeg_on, indeg, card_filter, card_filter,
    Fintype.sum_eq_add_sum_subtype_ne _ C.edge]
  simp only [net, restrict, head, mem_filter, mem_univ, true_and, apply_ite C.merge,
    merge_left, merge_right, ite_self]
  rfl

lemma realizes {c : V → ℕ} {x : E → ℝ} (hr : G.Realizes c x) :
    C.net.Realizes (C.demand c) (C.restrict x) := by
  obtain ⟨o, rfl, ho⟩ := hr
  refine ⟨C.restrict o, ?_, fun i => ho i.val⟩
  funext w
  rw [demand, C.push_indeg, Nat.add_sub_cancel_left]

variable {c d : V → ℕ}

omit [DecidableEq E] in
/-- The deleted edge accounts for one unit in the merged demand. -/
lemma root_le_of_usable (hu : G.Usable c) (hs : ∑ v, c v = Fintype.card E) :
    1 ≤ C.push c C.root := by
  have hS : Proper (univ.erase (G.left C.edge)) := by
    refine ⟨⟨G.right C.edge, mem_erase.mpr ⟨C.ne.symm, mem_univ _⟩⟩, fun h => ?_⟩
    exact notMem_erase _ univ (h.symm ▸ mem_univ _)
  have h := (hu _ hS).trans_le (show G.capacity (univ.erase (G.left C.edge)) ≤
    Fintype.card E from card_le_univ _)
  have he := sum_erase_add univ c (mem_univ (G.left C.edge))
  rw [hs] at he
  rw [C.push_apply, ite_eq_left rfl]
  omega

lemma root_le_of_realizes {x : E → ℝ} (hr : G.Realizes d x) :
    1 ≤ C.push d C.root := by
  obtain ⟨o, rfl, _⟩ := hr
  rw [C.push_indeg, ite_eq_left rfl]
  exact Nat.le_add_right ..

omit [Fintype E] [DecidableEq E] in
lemma unit_le (h : 1 ≤ C.push c C.root) (w : C.Vert) :
    (if C.root = w then 1 else 0) ≤ C.push c w := by
  split
  · subst w
    exact h
  · exact Nat.zero_le _

omit [Fintype E] [DecidableEq E] in
lemma sum_demand_on (h : 1 ≤ C.push c C.root) (T : Finset C.Vert) :
    (∑ v ∈ shore C.merge T, c v) =
      (if C.root ∈ T then 1 else 0) + ∑ w ∈ T, C.demand c w := by
  rw [← C.sum_push_on]
  have hsplit (w : C.Vert) : C.push c w = (if C.root = w then 1 else 0) + C.demand c w :=
    (Nat.add_sub_of_le (C.unit_le h w)).symm
  conv_lhs => arg 2; ext w; rw [hsplit w]
  rw [sum_add_distrib, sum_ite_eq]

lemma sum_demand (h : 1 ≤ C.push c C.root) (hs : ∑ v, c v = Fintype.card E) :
    ∑ w, C.demand c w = Fintype.card C.Edge := by
  have he := C.sum_demand_on h univ
  rw [← C.sum_push_on, C.sum_push, hs, C.card_edge, ite_eq_left (mem_univ _)] at he
  exact (Nat.add_left_cancel he).symm

lemma usable (hu : G.Usable c) (hs : ∑ v, c v = Fintype.card E) :
    C.net.Usable (C.demand c) := by
  intro T hT
  have h := hu _ (C.proper_lift hT)
  rw [C.capacity_lift, C.sum_demand_on (C.root_le_of_usable hu hs)] at h
  exact Nat.lt_of_add_lt_add_left h

omit [Fintype E] [DecidableEq E] in
/-- Merging discrepancies cannot increase their total positive part. -/
lemma excess_le (h : 1 ≤ C.push d C.root) (b : V → ℝ) :
    (∑ w, max ((C.demand d w : ℝ) - C.totals b w) 0) ≤
      ∑ v, max ((d v : ℝ) - b v) 0 := by
  rw [← C.sum_push (fun v => max ((d v : ℝ) - b v) 0)]
  refine sum_le_sum fun w _ => ?_
  have he : (C.demand d w : ℝ) - C.totals b w = (↑(C.push d w) : ℝ) - C.push b w := by
    rw [demand, Nat.cast_sub (C.unit_le h w), totals]
    split <;> simp
  rw [he, push, push, push, Nat.cast_sum, ← sum_sub_distrib]
  exact max_le (sum_le_sum fun _ _ => le_max_left _ _)
    (sum_nonneg fun _ _ => le_max_right _ _)

end Contraction
end Net
end Networks
