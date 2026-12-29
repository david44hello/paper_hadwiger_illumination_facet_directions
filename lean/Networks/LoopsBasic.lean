-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Cuts
public import Mathlib.Data.Fintype.BigOperators

/-! # Deleting all loops of a network

Each loop contributes a constant unit to the real total and to every indegree at
its vertex. The same units occur on both sides of each usability inequality.
-/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open Finset

variable {V E : Type} (G : Net V E)

abbrev NonloopEdge := {e : E // G.left e ≠ G.right e}

abbrev LoopEdge := {e : E // G.left e = G.right e}

def withoutLoops : Net V G.NonloopEdge :=
  ⟨fun e => G.left e.val, fun e => G.right e.val⟩

def restrictNonloops {α : Type} (x : E → α) : G.NonloopEdge → α :=
  fun e => x e.val

theorem withoutLoops_loopless : G.withoutLoops.Loopless := fun e => e.property

variable [Fintype E] [DecidableEq V]

/-- Number of loop edges at a vertex, counting a loop once. -/
def loopDegree (v : V) : ℕ :=
  (univ.filter fun e : G.LoopEdge => G.left e.val = v).card

def stripTotals (b : V → ℝ) (v : V) : ℝ := b v - G.loopDegree v

def stripDemand (c : V → ℕ) (v : V) : ℕ := c v - G.loopDegree v

theorem card_edges_split :
    Fintype.card E = Fintype.card G.NonloopEdge + Fintype.card G.LoopEdge := by
  have h := Fintype.card_congr (Equiv.sumCompl fun e => G.left e = G.right e)
  rw [Fintype.card_sum] at h
  exact h.symm.trans (Nat.add_comm _ _)

theorem sum_edges_split {M : Type} [AddCommMonoid M] (f : E → M) :
    ∑ e, f e = (∑ e : G.NonloopEdge, f e.val) + ∑ e : G.LoopEdge, f e.val := by
  exact (Fintype.sum_subtype_add_sum_subtype (fun e => G.left e = G.right e) f).symm.trans
    (add_comm _ _)

theorem total_split_loops (p : E → ℝ) (v : V) :
    G.total p v = G.withoutLoops.total (G.restrictNonloops p) v + G.loopDegree v := by
  unfold total
  rw [G.sum_edges_split, loopDegree, natCast_card_filter]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
  rw [share, ← e.property]
  split <;> simp

theorem indeg_split_loops (o : E → Bool) (v : V) :
    G.indeg o v = G.withoutLoops.indeg (G.restrictNonloops o) v + G.loopDegree v := by
  simp only [indeg, loopDegree, card_filter]
  rw [G.sum_edges_split]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
  simp [head, ← e.property]

theorem sum_loopDegree_on (S : Finset V) :
    (∑ v ∈ S, G.loopDegree v) =
      (univ.filter fun e : G.LoopEdge => G.left e.val ∈ S).card :=
  sum_card_fiberwise_eq_card_filter univ S (fun e : G.LoopEdge => G.left e.val)

theorem capacity_split_loops (S : Finset V) :
    G.capacity S = G.withoutLoops.capacity S + ∑ v ∈ S, G.loopDegree v := by
  rw [G.sum_loopDegree_on]
  simp only [capacity, card_filter]
  rw [G.sum_edges_split]
  refine congrArg (_ + ·) (sum_congr rfl fun e _ => ?_)
  simp [← e.property]

theorem total_eq_stripTotals_iff (p : E → ℝ) (b : V → ℝ) :
    G.withoutLoops.total (G.restrictNonloops p) = G.stripTotals b ↔ G.total p = b := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun v => by rw [stripTotals, eq_sub_iff_add_eq, G.total_split_loops]

theorem restrictNonloops_mem {p : E → ℝ} {b : V → ℝ} (hp : p ∈ G.body b) :
    G.restrictNonloops p ∈ G.withoutLoops.body (G.stripTotals b) :=
  ⟨fun e => hp.1 e.val, (G.total_eq_stripTotals_iff p b).mpr hp.2⟩

theorem withoutLoops_fullRange {b : V → ℝ} (hfr : FullRange (G.body b)) :
    FullRange (G.withoutLoops.body (G.stripTotals b)) := by
  intro e
  obtain ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy1⟩⟩ := hfr e.val
  exact ⟨⟨_, G.restrictNonloops_mem hx, hx0⟩, ⟨_, G.restrictNonloops_mem hy, hy1⟩⟩

section

variable [Fintype V]

theorem withoutLoops_connected (h : G.Connected) : G.withoutLoops.Connected := by
  intro S hS
  obtain ⟨e, _, he⟩ := h S hS
  have hne : G.left e ≠ G.right e := fun h => he (by rw [h])
  exact ⟨⟨e, hne⟩, mem_univ _, he⟩

theorem withoutLoops_card_pos (hn : 2 ≤ Fintype.card V) (h : G.Connected) :
    1 ≤ Fintype.card G.NonloopEdge := by
  obtain ⟨v, w, hvw⟩ := Fintype.one_lt_card_iff.mp hn
  have hS : Proper ({v} : Finset V) := by
    refine ⟨singleton_nonempty _, fun heq => hvw ?_⟩
    exact (mem_singleton.mp (show w ∈ ({v} : Finset V) by rw [heq]; exact mem_univ _)).symm
  obtain ⟨e, _, _⟩ := G.withoutLoops_connected h {v} hS
  exact Fintype.card_pos_iff.mpr ⟨e⟩

/-- Connected networks with at least two vertices retain a nonempty edge set. -/
theorem withoutLoops_valid (b : V → ℝ) (hn : 2 ≤ Fintype.card V)
    (hcon : G.Connected) (hfr : FullRange (G.body b)) :
    G.withoutLoops.Valid (G.stripTotals b) :=
  ⟨hn, G.withoutLoops_card_pos hn hcon, G.withoutLoops_loopless,
    G.withoutLoops_connected hcon, G.withoutLoops_fullRange hfr⟩

theorem sum_loopDegree : ∑ v, G.loopDegree v = Fintype.card G.LoopEdge := by
  rw [sum_loopDegree_on]
  simp

end

variable {G} {c : V → ℕ} {p : E → ℝ}

/-- An orientation witnessing respect restricts to an orientation of the reduced demand. -/
theorem Realizes.withoutLoops (h : G.Realizes c p) :
    G.withoutLoops.Realizes (G.stripDemand c) (G.restrictNonloops p) := by
  obtain ⟨o, rfl, ho⟩ := h
  refine ⟨G.restrictNonloops o, ?_, fun e => ho e.val⟩
  funext v
  rw [stripDemand, G.indeg_split_loops, Nat.add_sub_cancel]

theorem Realizes.loopDegree_le (h : G.Realizes c p) : ∀ v, G.loopDegree v ≤ c v := by
  obtain ⟨o, rfl, _⟩ := h
  intro v
  rw [G.indeg_split_loops]
  exact Nat.le_add_left ..

theorem stripDemand_sum_on (hl : ∀ v, G.loopDegree v ≤ c v) (S : Finset V) :
    (∑ v ∈ S, c v) = (∑ v ∈ S, G.stripDemand c v) + ∑ v ∈ S, G.loopDegree v := by
  rw [← sum_add_distrib]
  exact sum_congr rfl fun v _ => (Nat.sub_add_cancel (hl v)).symm

variable [Fintype V]

theorem Usable.withoutLoops_of_le (hu : G.Usable c) (hl : ∀ v, G.loopDegree v ≤ c v) :
    G.withoutLoops.Usable (G.stripDemand c) := by
  intro S hS
  have h := hu S hS
  rw [stripDemand_sum_on hl, G.capacity_split_loops] at h
  exact Nat.lt_of_add_lt_add_right h

theorem Realizes.usable_withoutLoops (h : G.Realizes c p) (hu : G.Usable c) :
    G.withoutLoops.Usable (G.stripDemand c) :=
  hu.withoutLoops_of_le h.loopDegree_le

theorem Realizes.sum_stripDemand (h : G.Realizes c p) :
    ∑ v, G.stripDemand c v = Fintype.card G.NonloopEdge := by
  classical
  obtain ⟨o, heq, _⟩ := h.withoutLoops
  rw [← heq, sum_indeg]

/-- Usability and the demand sum alone suffice, even before a point is chosen.
Apply the strict inequality to the complement of each vertex. -/
theorem Usable.loopDegree_le (hu : G.Usable c) (hn : 2 ≤ Fintype.card V)
    (hs : ∑ v, c v = Fintype.card E) (v : V) : G.loopDegree v ≤ c v := by
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨w, hw⟩ := exists_ne v
  have hS : Proper (univ.erase v) := by
    refine ⟨⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩⟩, fun h => ?_⟩
    exact notMem_erase v univ (h.symm ▸ mem_univ v)
  have h := hu (univ.erase v) hS
  rw [G.capacity_split_loops] at h
  have he : G.withoutLoops.capacity (univ.erase v) ≤ Fintype.card G.NonloopEdge :=
    card_le_univ _
  have hc := sum_erase_add univ c (mem_univ v)
  have hl := sum_erase_add univ G.loopDegree (mem_univ v)
  rw [hs, G.card_edges_split] at hc
  rw [G.sum_loopDegree] at hl
  omega

theorem Usable.withoutLoops (hu : G.Usable c) (hn : 2 ≤ Fintype.card V)
    (hs : ∑ v, c v = Fintype.card E) : G.withoutLoops.Usable (G.stripDemand c) :=
  hu.withoutLoops_of_le (hu.loopDegree_le hn hs)

theorem Usable.sum_stripDemand (hu : G.Usable c) (hn : 2 ≤ Fintype.card V)
    (hs : ∑ v, c v = Fintype.card E) :
    ∑ v, G.stripDemand c v = Fintype.card G.NonloopEdge := by
  rw [stripDemand_sum_on (hu.loopDegree_le hn hs), G.sum_loopDegree, G.card_edges_split] at hs
  exact Nat.add_right_cancel hs

theorem stripDemand_excess (hl : ∀ v, G.loopDegree v ≤ c v) (b : V → ℝ) :
    (∑ v, max ((G.stripDemand c v : ℝ) - G.stripTotals b v) 0) =
      ∑ v, max ((c v : ℝ) - b v) 0 := by
  refine sum_congr rfl fun v _ => ?_
  rw [stripDemand, Nat.cast_sub (hl v), stripTotals, sub_sub_sub_cancel_right]

theorem Realizes.excess_withoutLoops (h : G.Realizes c p) (b : V → ℝ) :
    (∑ v, max ((G.stripDemand c v : ℝ) - G.stripTotals b v) 0) =
      ∑ v, max ((c v : ℝ) - b v) 0 :=
  stripDemand_excess h.loopDegree_le b

end Net
end Networks
