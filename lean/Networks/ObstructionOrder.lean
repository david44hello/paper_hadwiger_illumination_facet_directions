-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.Circular
public import Mathlib.Data.List.NodupEquivFin

/-! # Noncrossing lists and gluing at a single vertex -/

@[expose] public section
noncomputable section
namespace Networks
namespace Net
namespace Obstruction
open Finset List

set_option autoImplicit false

variable {V E : Type} {G : Net V E}
open scoped List

variable {a b c d : V} {l m : List V}

/-- A list formulation of nonalternation. -/
def Arranged (G : Net V E) (l : List V) : Prop :=
  ∀ ⦃a b c d : V⦄, [a,b,c,d] <+ l → G.Adj a c → G.Adj b d → False

theorem rotate_of_last (P : List V → Prop)
    (move : ∀ x t, P (t ++ [x]) → P (x :: t)) (h : P (l ++ m)) : P (m ++ l) := by
  induction m generalizing l with
  | nil => simpa using h
  | cons x m ih =>
    apply move x (m ++ l)
    rw [List.append_assoc]
    apply ih
    simpa only [List.append_assoc, List.singleton_append] using h

theorem Arranged.rotate (h : Arranged G (l ++ m)) : Arranged G (m ++ l) := by
  refine rotate_of_last (Arranged G) ?_ h
  intro x t ht a b c d hs e f
  rcases List.cons_sublist_cons'.mp hs with h' | ⟨rfl,h'⟩
  · exact ht (h'.trans (List.sublist_append_left _ _)) e f
  · exact ht (h'.append (List.Sublist.refl [a])) f e.symm

theorem split_four (hs : [a,b,c,d] <+ l ++ m) :
    [a,b,c,d] <+ m ∨
    (a ∈ l ∧ [b,c,d] <+ m) ∨
    ([a,b] <+ l ∧ [c,d] <+ m) ∨
    ([a,b,c] <+ l ∧ d ∈ m) ∨
    [a,b,c,d] <+ l := by
  obtain ⟨s,t,e,hl,hm⟩ := List.sublist_append_iff.mp hs
  rcases s with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨v, u⟩⟩⟩⟩⟩
  all_goals simp only [List.cons_append, List.nil_append, List.cons.injEq,
    reduceCtorEq, and_false] at e
  · subst t
    exact .inl hm
  · obtain ⟨rfl,rfl⟩ := e
    exact .inr (.inl ⟨List.singleton_sublist.mp hl, hm⟩)
  · obtain ⟨rfl,rfl,rfl⟩ := e
    exact .inr (.inr (.inl ⟨hl,hm⟩))
  · obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    exact .inr (.inr (.inr (.inl ⟨hl,List.singleton_sublist.mp hm⟩)))
  · obtain ⟨rfl,rfl,rfl,rfl,_⟩ := e
    exact .inr (.inr (.inr (.inr hl)))

/-- Join orders ending and starting at the cut vertex. -/
theorem Arranged.join (hl : Arranged G (l ++ [a])) (hm : Arranged G (a :: m))
    (sep : ∀ x ∈ l, ∀ y ∈ m, ¬ G.Adj x y) : Arranged G (l ++ a :: m) := by
  intro w x y z hs e f
  rcases split_four hs with h | ⟨hw,hr⟩ | ⟨h₁,h₂⟩ | ⟨h₃,hz⟩ | h
  · exact hm h e f
  · have hy : y ∈ m := by
      rcases List.cons_sublist_cons'.mp hr with t | ⟨_,t⟩ <;> exact t.subset (by simp)
    exact sep w hw y hy e
  · have hz : z ∈ m := by
      rcases List.cons_sublist_cons'.mp h₂ with t | ⟨_,t⟩ <;> exact t.subset (by simp)
    exact sep x (h₁.subset (by simp)) z hz f
  · rcases List.mem_cons.mp hz with he | hz
    · subst z
      exact hl (h₃.append (List.Sublist.refl [a])) e f
    · exact sep x (h₃.subset (by simp)) z hz f
  · exact hl (h.trans (List.sublist_append_left _ _)) e f

/-- An order for the subgraph on a set of vertices. -/
def OrderOn [DecidableEq V] (G : Net V E) (S : Finset V) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧ Arranged G l

variable [DecidableEq V] {S T : Finset V}

theorem OrderOn.start (h : OrderOn G S) (ha : a ∈ S) :
    ∃ t : List V, (a :: t).Nodup ∧ (a :: t).toFinset = S ∧ Arranged G (a :: t) := by
  obtain ⟨l, nd, rfl, good⟩ := h
  obtain ⟨s,t,rfl⟩ := List.append_of_mem (List.mem_toFinset.mp ha)
  refine ⟨t ++ s, List.nodup_append_comm.mp nd, ?_, good.rotate⟩
  ext v
  simp only [List.mem_toFinset, List.mem_cons, List.mem_append]
  tauto

theorem OrderOn.glue (hs : OrderOn G S) (ht : OrderOn G T)
    (ha : a ∈ S) (ha' : a ∈ T)
    (sep : ∀ x ∈ S, x ≠ a → ∀ y ∈ T, y ≠ a → x ≠ y ∧ ¬ G.Adj x y) :
    OrderOn G (S ∪ T) := by
  obtain ⟨l, ndl, rfl, gl⟩ := hs.start ha
  obtain ⟨m, ndm, rfl, gm⟩ := ht.start ha'
  obtain ⟨hal,nl⟩ := List.nodup_cons.mp ndl
  have ham := (List.nodup_cons.mp ndm).1
  have cross : ∀ x ∈ l, ∀ y ∈ m, x ≠ y ∧ ¬ G.Adj x y := by
    intro x hx y hy
    exact sep x (by simp [hx]) (fun h => hal (h ▸ hx)) y (by simp [hy]) (fun h => ham (h ▸ hy))
  have gl' : Arranged G (l ++ [a]) := Arranged.rotate (l := [a]) (m := l) gl
  refine ⟨l ++ a :: m, nl.append ndm ?_, ?_, gl'.join gm (fun x hx y hy => (cross x hx y hy).2)⟩
  · rw [List.disjoint_cons_right]
    exact ⟨hal, List.disjoint_iff_ne.mpr (fun x hx y hy => (cross x hx y hy).1)⟩
  · ext v
    simp only [List.mem_toFinset, mem_union, List.mem_cons, List.mem_append]
    tauto

theorem sublist_of_idxOf_lt (hlt : l.idxOf a < l.idxOf b) (h : b :: m <+ l) :
    a :: b :: m <+ l := by
  induction l with
  | nil => simp at hlt
  | cons x l ih =>
    by_cases xb : x = b
    · subst x
      simp at hlt
    have hl := (List.cons_sublist_cons'.mp h).resolve_right (fun e => xb e.1.symm)
    by_cases xa : x = a
    · subst x
      exact hl.cons_cons a
    rw [List.idxOf_cons_ne _ xa, List.idxOf_cons_ne _ xb] at hlt
    exact (ih (Nat.lt_of_succ_lt_succ hlt) hl).cons x

theorem OrderOn.noAlternation [Fintype V] (h : OrderOn G univ) :
    ∃ f, G.NoAlternation f := by
  obtain ⟨l, nd, all, good⟩ := h
  have mem : ∀ v : V, v ∈ l := fun v => List.mem_toFinset.mp (all.symm ▸ mem_univ v)
  have len : l.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ]
  let e := List.Nodup.getEquivOfForallMemList l nd mem
  refine ⟨e.symm.trans (finCongr len), ?_⟩
  intro a b c d ab bc cd ac bd
  have h : ∀ x y, (e.symm.trans (finCongr len)) x < (e.symm.trans (finCongr len)) y →
      l.idxOf x < l.idxOf y := fun _ _ ht => (Fin.cast_lt_cast len).mp ht
  exact good (sublist_of_idxOf_lt (h a b ab)
    (sublist_of_idxOf_lt (h b c bc)
      (sublist_of_idxOf_lt (h c d cd) (List.singleton_sublist.mpr (mem d))))) ac bd

end Obstruction
end Net
end Networks
