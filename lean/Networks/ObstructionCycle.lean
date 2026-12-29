-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.Circular
public import Networks.ObstructionMinors
public import Networks.ObstructionOrder

/-! # Longest cycles and their possible attachments -/

@[expose] public section
noncomputable section
namespace Networks
namespace Net
namespace Obstruction
open Finset List

set_option autoImplicit false

variable {V E : Type} {G : Net V E}
open scoped List

variable {a b c d : V} {l m n : List V}

/-- Read back to the first vertex. A single edge traversed in both
directions counts, so every nontrivial edge starts the argument. -/
def Closed (G : Net V E) : List V → Prop
  | [] => True
  | x :: t => Arc G x t x

theorem Closed.rotate (h : Closed G (l ++ m)) : Closed G (m ++ l) := by
  refine rotate_of_last (Closed G) ?_ h
  intro x t ht
  cases t with
  | nil => exact ht
  | cons y s =>
    have H : Arc G y (s ++ [x]) y := ht
    obtain ⟨yx,xy⟩ := Arc.split.mp H
    exact (Arc.split (l := [])).mpr ⟨xy,yx⟩

theorem split_first (h : a :: m <+ l) :
    ∃ s t, l = s ++ a :: t ∧ m <+ t := by
  obtain ⟨u,v,rfl,ha,hv⟩ := List.cons_sublist_iff.mp h
  obtain ⟨s,t,rfl⟩ := List.append_of_mem ha
  exact ⟨s,t ++ v, by simp, hv.trans (List.sublist_append_right _ _)⟩

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- In the absence of the four-branch minor, every simple cycle gives a
noncrossing order of its vertices. -/
theorem Closed.arranged (hg : G.Connected) (h4 : ¬ G.HasFour)
    (hc : Closed G l) (nd : l.Nodup) : Arranged G l := by
  intro a b c d hs ac bd
  obtain ⟨s, u, rfl, hu⟩ := split_first hs
  obtain ⟨i, v, rfl, hv⟩ := split_first hu
  obtain ⟨j, w, rfl, hw⟩ := split_first hv
  obtain ⟨k, t, rfl, _⟩ := split_first hw
  have ring : Arc G a (i ++ b :: (j ++ c :: (k ++ d :: (t ++ s)))) a := by
    have hr := hc.rotate
    simp only [List.cons_append, List.append_assoc] at hr
    exact hr
  obtain ⟨ab, rest⟩ := Arc.split.mp ring
  obtain ⟨bc, rest⟩ := Arc.split.mp rest
  obtain ⟨cd, da⟩ := Arc.split.mp rest
  apply h4
  refine four_of_arcs hg ?_ ab bc cd da ac bd
  simpa only [List.cons_append, List.append_assoc] using List.nodup_append_comm.mp nd

variable {S : Finset V}

/-- Maximum is taken over all simple closed walks in the chosen vertex set. -/
structure Longest (G : Net V E) (S : Finset V) (l : List V) : Prop where
  closed : Closed G l
  nodup : l.Nodup
  sub : ∀ x ∈ l, x ∈ S
  two : 2 ≤ l.length
  max : ∀ t : List V, Closed G t → t.Nodup → (∀ x ∈ t, x ∈ S) → t.length ≤ l.length

omit [Fintype V] [Fintype E] in
theorem longest_of_edge (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (e : G.Adj a b) :
    ∃ l, Longest G S l := by
  classical
  let D := S.powerset.filter fun T =>
    ∃ l : List V, Closed G l ∧ l.Nodup ∧ l.toFinset = T
  have edge : Closed G [a,b] := by
    change [a,b,a].IsChain G.Adj
    exact .cons_cons e (.cons_cons e.symm (.singleton _))
  have mem : ({a,b} : Finset V) ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, [a,b], edge, by simp [hab], by simp⟩
    intro v hv
    simp only [mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  obtain ⟨T, ht, mx⟩ := D.exists_max_image Finset.card ⟨_,mem⟩
  obtain ⟨hs,l,hc,nd,rfl⟩ := mem_filter.mp ht
  have eq := List.toFinset_card_of_nodup nd
  refine ⟨l, hc, nd, fun v hv => mem_powerset.mp hs (List.mem_toFinset.mpr hv), ?_, ?_⟩
  · simpa [hab, eq] using mx _ mem
  · intro t h n sub
    rw [← eq, ← List.toFinset_card_of_nodup n]
    apply mx
    exact mem_filter.mpr ⟨mem_powerset.mpr fun v hv => sub v (List.mem_toFinset.mp hv),
      t, h, n, rfl⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Longest.rotate (h : Longest G S (l ++ m)) : Longest G S (m ++ l) := by
  have len : (m ++ l).length = (l ++ m).length := by simp [Nat.add_comm]
  refine ⟨h.closed.rotate, List.nodup_append_comm.mp h.nodup, ?_, len.symm ▸ h.two, ?_⟩
  · intro v hv
    exact h.sub v (List.mem_append.mpr (List.mem_append.mp hv).symm)
  · rw [len]
    exact h.max

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- Replacing one step by a path outside the cycle contradicts maximality. -/
theorem Longest.no_detour (h : Longest G S (a :: b :: m)) (ab : Arc G a n b)
    (hne : n ≠ []) (nd : n.Nodup) (out : ∀ x ∈ n, x ∈ S ∧ x ∉ a :: b :: m) : False := by
  have back : Arc G b m a := (Arc.split (l := []) (b := b) (m := m)).mp h.closed |>.2
  have ring : Closed G (a :: (n ++ b :: m)) := Arc.split.mpr ⟨ab, back⟩
  have dj : n.Disjoint (a :: b :: m) :=
    List.disjoint_left.mpr fun _ hx => (out _ hx).2
  obtain ⟨ha,dj'⟩ := List.disjoint_cons_right.mp dj
  obtain ⟨ha', nd'⟩ := List.nodup_cons.mp h.nodup
  have dup : (a :: (n ++ b :: m)).Nodup :=
    List.nodup_cons.mpr ⟨fun hv => (List.mem_append.mp hv).elim ha ha', nd.append nd' dj'⟩
  have bound := h.max _ ring dup (by
    intro x hx
    rcases List.mem_cons.mp hx with e | hx
    · exact h.sub _ (List.mem_cons.mpr (.inl e))
    rcases List.mem_append.mp hx with hn | hm
    · exact (out _ hn).1
    · exact h.sub _ (List.mem_cons_of_mem _ hm))
  have hn := List.length_pos_iff.mpr hne
  simp only [List.length_cons, List.length_append] at bound
  omega

/-- Two distinct attachments are either consecutive, or the three open
paths between them exhibit the five-branch minor. -/
theorem Longest.two_attachments (hg : G.Connected)
    (h : Longest G S ((a :: l) ++ (b :: m))) (ab : Arc G a n b)
    (hne : n ≠ []) (nd : n.Nodup) (out : ∀ x ∈ n, x ∈ S ∧ x ∉ (a :: l) ++ (b :: m)) :
    G.HasFive := by
  by_cases hl : l = []
  · subst l
    exact False.elim (Longest.no_detour (m := m) h ab hne nd out)
  by_cases hm : m = []
  · subst m
    exfalso
    refine Longest.no_detour (m := l) h.rotate ab.reverse (by simpa using hne)
      (List.nodup_reverse.mpr nd) ?_
    intro x hx
    obtain ⟨hs,hn⟩ := out x (List.mem_reverse.mp hx)
    exact ⟨hs, fun e => hn (List.mem_append.mpr (List.mem_append.mp
      (show x ∈ [b] ++ (a :: l) from e)).symm)⟩
  have ring : Arc G a (l ++ b :: m) a := h.closed
  obtain ⟨al,bm⟩ := Arc.split.mp ring
  have dj : n.Disjoint ((a :: l) ++ (b :: m)) :=
    List.disjoint_left.mpr fun _ hx => (out _ hx).2
  exact five_of_arcs hg (h.nodup.append nd (List.disjoint_comm.mp dj)) hl hm hne al bm ab

theorem Longest.unique_attachment (hg : G.Connected) (h5 : ¬ G.HasFive)
    (h : Longest G S l) (ha : a ∈ l) (hb : b ∈ l) (ab : Arc G a n b)
    (hne : n ≠ []) (nd : n.Nodup) (out : ∀ x ∈ n, x ∈ S ∧ x ∉ l) : a = b := by
  by_contra hab
  obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
  have hb' : b ∈ t ++ s := by
    simp only [List.mem_append, List.mem_cons] at hb ⊢
    exact hb.elim Or.inr (fun e => Or.inl (e.resolve_left (Ne.symm hab)))
  obtain ⟨i, j, eq⟩ := List.append_of_mem hb'
  have rot : Longest G S ((a :: i) ++ (b :: j)) := by
    rw [List.cons_append, ← eq, ← List.cons_append]
    exact h.rotate
  apply h5
  refine Longest.two_attachments hg rot ab hne nd ?_
  intro x hx
  obtain ⟨hs, hn⟩ := out x hx
  rw [List.cons_append, ← eq, ← List.cons_append]
  exact ⟨hs, fun e => hn (List.mem_append.mpr (List.mem_append.mp e).symm)⟩

end Obstruction
end Net
end Networks
