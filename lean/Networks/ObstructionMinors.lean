-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.Circular
public import Networks.ObstructionBranches
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.FinCases

/-! # Two path configurations forcing minors -/

@[expose] public section
noncomputable section
namespace Networks
namespace Net
namespace Obstruction
open Finset List

set_option autoImplicit false

variable {V E : Type} {G : Net V E}

/-- An arc from a to b is specified by its list of interior vertices. -/
def Arc (G : Net V E) (a : V) (l : List V) (b : V) : Prop :=
  (a :: (l ++ [b])).IsChain G.Adj

variable {a b c d : V} {l m n o : List V}

theorem Arc.split :
    Arc G a (l ++ b :: m) c ↔ Arc G a l b ∧ Arc G b m c := by
  unfold Arc
  rw [List.append_assoc, List.cons_append, List.isChain_cons_split]

theorem Arc.reverse (h : Arc G a l b) : Arc G b l.reverse a := by
  have h' : (a :: (l ++ [b])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr ((show (a :: (l ++ [b])).IsChain G.Adj from h).imp
      (fun _ _ e => Adj.symm e))
  simpa [Arc] using h'

theorem Arc.initial (h : Arc G a l b) : (a :: l).IsChain G.Adj := by
  have h' : ((a :: l) ++ [b]).IsChain G.Adj := h
  exact h'.left_of_append

theorem Arc.inside (h : Arc G a l b) : l.IsChain G.Adj := h.initial.tail

theorem Arc.finish (h : Arc G a l b) : ∃ x ∈ a :: l, G.Adj x b := by
  have h' : ((a :: l) ++ [b]).IsChain G.Adj := h
  exact ⟨_, List.getLast_mem (List.cons_ne_nil _ _),
    h'.rel_getLast_head_of_append (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)⟩

theorem Arc.links {C : Type} {q : V → C} {i j k : C} (h : Arc G a l b)
    (hne : l ≠ []) (ha : q a = i) (hb : q b = j) (hl : ∀ x ∈ l, q x = k) :
    G.Linked q i k ∧ G.Linked q j k := by
  have f : ([a] ++ l).IsChain G.Adj := h.initial
  have g : (l ++ [b]).IsChain G.Adj := (show (a :: (l ++ [b])).IsChain G.Adj from h).tail
  exact ⟨link ha (hl _ (List.head_mem hne))
    (f.rel_getLast_head_of_append (List.cons_ne_nil _ _) hne),
    link hb (hl _ (List.getLast_mem hne))
      (g.rel_getLast_head_of_append hne (List.cons_ne_nil _ _)).symm⟩

theorem Arc.next {C : Type} {q : V → C} {i j : C} (h : Arc G a l b)
    (hl : ∀ x ∈ a :: l, q x = i) (hb : q b = j) : G.Linked q i j := by
  obtain ⟨x, hx, e⟩ := h.finish
  exact link (hl x hx) hb e

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- Contract the four consecutive segments of the cycle to the four
endpoints of two alternating chords. -/
theorem four_of_arcs (hg : G.Connected)
    (dup : ((a :: l) ++ (b :: m) ++ (c :: n) ++ (d :: o)).Nodup)
    (ab : Arc G a l b) (bc : Arc G b m c) (cd : Arc G c n d) (da : Arc G d o a)
    (ac : G.Adj a c) (bd : G.Adj b d) : G.HasFour := by
  let B : Fin 4 → List V := ![a :: l, b :: m, c :: n, d :: o]
  simp only [List.nodup_append', List.disjoint_append_left] at dup
  obtain ⟨⟨⟨_, _, h01⟩, _, h02, h12⟩, _, ⟨h03, h13⟩, h23⟩ := dup
  have ne : ∀ i, B i ≠ [] := by
    intro i
    fin_cases i <;> exact List.cons_ne_nil _ _
  have path : ∀ i, (B i).IsChain G.Adj := by
    intro i
    fin_cases i
    · exact ab.initial
    · exact bc.initial
    · exact cd.initial
    · exact da.initial
  have disj : ∀ i j, i ≠ j → (B i).Disjoint (B j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | assumption | exact List.disjoint_comm.mp (by assumption)
  obtain ⟨q, branch, col⟩ := branches_of_paths hg B ne path disj
  have h0 : q a = 0 := col 0 _ List.mem_cons_self
  have h1 : q b = 1 := col 1 _ List.mem_cons_self
  have h2 : q c = 2 := col 2 _ List.mem_cons_self
  have h3 : q d = 3 := col 3 _ List.mem_cons_self
  have e01 := ab.next (col 0) h1
  have e12 := bc.next (col 1) h2
  have e23 := cd.next (col 2) h3
  have e30 := da.next (col 3) h0
  have e02 := link h0 h2 ac
  have e13 := link h1 h3 bd
  refine ⟨q, branch, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | assumption | apply link_symm; assumption

/-- The three open arcs are the degree-two branches. The two common
endpoints give the hubs. -/
theorem five_of_arcs (hg : G.Connected)
    (dup : ((a :: l) ++ (b :: m) ++ n).Nodup)
    (hl : l ≠ []) (hm : m ≠ []) (hn : n ≠ [])
    (al : Arc G a l b) (bm : Arc G b m a) (an' : Arc G a n b) : G.HasFive := by
  let B : Bool ⊕ Fin 3 → List V := Sum.elim (fun t => if t then [a] else [b]) ![l,m,n]
  have dup' : ([b] ++ [a] ++ l ++ m ++ n).Nodup := by
    rw [List.append_assoc] at dup
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      (List.nodup_middle (a := b) (l₁ := a :: l) (l₂ := m ++ n)).mp dup
  simp only [List.nodup_append', List.disjoint_append_left] at dup'
  obtain ⟨⟨⟨⟨_, _, h01⟩, _, h02, h12⟩, _, ⟨h03, h13⟩, h23⟩, _,
    ⟨⟨h04,h14⟩,h24⟩,h34⟩ := dup'
  have ne : ∀ i, B i ≠ [] := by
    rintro (t | i)
    · cases t <;> exact List.cons_ne_nil _ _
    · fin_cases i <;> assumption
  have path : ∀ i, (B i).IsChain G.Adj := by
    rintro (t | i)
    · cases t <;> exact .singleton _
    · fin_cases i
      · exact al.inside
      · exact bm.inside
      · exact an'.inside
  have disj : ∀ i j, i ≠ j → (B i).Disjoint (B j) := by
    rintro (t | i) (u | j) hij
    all_goals first | cases t <;> cases u | cases t <;> fin_cases j |
      fin_cases i <;> cases u | fin_cases i <;> fin_cases j
    all_goals first | exact (hij rfl).elim | assumption | exact List.disjoint_comm.mp (by assumption)
  obtain ⟨q, branch, col⟩ := branches_of_paths hg B ne path disj
  have ha : q a = .inl true := col (.inl true) _ List.mem_cons_self
  have hb : q b = .inl false := col (.inl false) _ List.mem_cons_self
  obtain ⟨ea0, eb0⟩ := al.links hl ha hb (col (.inr 0))
  obtain ⟨eb1, ea1⟩ := bm.links hm hb ha (col (.inr 1))
  obtain ⟨ea2, eb2⟩ := an'.links hn ha hb (col (.inr 2))
  refine ⟨q, branch, ?_⟩
  intro t i
  cases t <;> fin_cases i <;> assumption

end Obstruction
end Net
end Networks
