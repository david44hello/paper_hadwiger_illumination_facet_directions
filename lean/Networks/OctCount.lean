-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Agreement
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

/-! # The 38 balanced orientations of the octahedron -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net.Oct

/-- A part consists of two opposite vertices. The first two parts form the rim. -/
abbrev Vertex := Fin 3 × Bool
abbrev Edge := Fin 3 × Fin 4

def rim : Fin 4 → Vertex := ![(0,false), (1,false), (0,true), (1,true)]

/-- Edge rows are the four-cycle and the spokes to each of the two hubs. -/
def graph : Net Vertex Edge where
  left e := rim e.2
  right e := ![(![rim 1, rim 2, rim 3, rim 0] : Fin 4 → Vertex) e.2,
    (2,false), (2,true)] e.1

theorem different_parts : ∀ e, (graph.left e).1 ≠ (graph.right e).1 := by decide

theorem simple : ∀ i j, ((graph.left i = graph.left j ∧ graph.right i = graph.right j) ∨
    (graph.left i = graph.right j ∧ graph.right i = graph.left j)) → i = j := by
  decide +kernel

theorem regular : ∀ v : Vertex, 2 * 2 =
    (univ.filter fun e => graph.left e = v).card +
    (univ.filter fun e => graph.right e = v).card := by
  decide +kernel

abbrev Row := Bool × Bool × Bool × Bool

private def readRow (t : Row) : Fin 4 → Bool := ![t.1, t.2.1, t.2.2.1, t.2.2.2]

private def orient (a b c : Row) (e : Edge) : Bool :=
  (![readRow a, readRow b, readRow c] : Fin 3 → Fin 4 → Bool) e.1 e.2

private def row (o : Edge → Bool) (i : Fin 3) : Row :=
  (o (i,0), o (i,1), o (i,2), o (i,3))

private lemma rebuild (o : Edge → Bool) : orient (row o 0) (row o 1) (row o 2) = o := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> rfl

private def bit (x : Bool) : ℕ := if x then 1 else 0

private def score (x y z : Bool) : ℕ := bit x + bit (!y) + bit z

private def hub (t : Row) : ℕ :=
  bit (!t.1) + bit (!t.2.1) + bit (!t.2.2.1) + bit (!t.2.2.2)

private abbrev Good (a b c : Row) : Prop :=
  score a.1 a.2.2.2 b.1 + bit c.1 = 2 ∧
  score a.2.1 a.1 b.2.1 + bit c.2.1 = 2 ∧
  score a.2.2.1 a.2.1 b.2.2.1 + bit c.2.2.1 = 2 ∧
  score a.2.2.2 a.2.2.1 b.2.2.2 + bit c.2.2.2 = 2 ∧
  hub b = 2 ∧ hub c = 2

private lemma contribution (o : Edge → Bool) (e : Edge) (v : Vertex) :
    (if graph.head o e = v then 1 else 0 : ℕ) =
      (if graph.left e = v then bit (o e) else 0) +
      (if graph.right e = v then bit (!o e) else 0) := by
  cases h : o e <;> simp [head, bit, h]

private lemma vertex_forall (P : Vertex → Prop) :
    (∀ v, P v) ↔ P (rim 0) ∧ P (rim 1) ∧ P (rim 2) ∧ P (rim 3) ∧
      P (2,false) ∧ P (2,true) := by
  constructor
  · exact fun h => ⟨h _, h _, h _, h _, h _, h _⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩ ⟨i,x⟩
    fin_cases i <;> cases x <;> assumption

private lemma balanced_iff (a b c : Row) :
    graph.indeg (orient a b c) = (fun _ => 2) ↔ Good a b c := by
  have sums (v : Vertex) : graph.indeg (orient a b c) v =
      ∑ e, (if graph.head (orient a b c) e = v then 1 else 0 : ℕ) := by
    simp [indeg]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four,
    contribution] at sums
  rw [funext_iff, vertex_forall]
  simp +decide only [sums, ↓reduceIte, add_zero, zero_add]
  simp [orient, readRow, Good, score, hub, add_comm, add_left_comm, add_assoc]

/-- The last spoke at each rim vertex must supply exactly the missing indegree. -/
private def finish (a b : Row) : Row :=
  (decide (score a.1 a.2.2.2 b.1 = 1),
   decide (score a.2.1 a.1 b.2.1 = 1),
   decide (score a.2.2.1 a.2.1 b.2.2.1 = 1),
   decide (score a.2.2.2 a.2.2.1 b.2.2.2 = 1))

private lemma forced {a b c : Row} (h : Good a b c) : finish a b = c := by
  have one {s : ℕ} {i : Bool} (hi : s + bit i = 2) : decide (s = 1) = i := by
    cases i <;> simp [bit] at hi ⊢ <;> omega
  exact Prod.ext (one h.1) (Prod.ext (one h.2.1)
    (Prod.ext (one h.2.2.1) (one h.2.2.2.1)))

/-- Only the cycle and one set of spokes need to be enumerated. -/
private def codes : Finset (Row × Row) :=
  univ.filter fun p => Good p.1 p.2 (finish p.1 p.2)

private lemma card_codes : codes.card = 38 := by decide +kernel

theorem count_balanced : graph.count (fun _ => 2) = 38 := by
  rw [← card_codes, count]
  symm
  refine card_bij (fun p _ => orient p.1 p.2 (finish p.1 p.2)) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (balanced_iff ..).mpr (mem_filter.mp hp).2⟩
  · intro p _ q _ h
    exact Prod.ext (congrArg (fun o => row o 0) h) (congrArg (fun o => row o 1) h)
  · intro o ho
    have hg : Good (row o 0) (row o 1) (row o 2) := by
      rw [← balanced_iff, rebuild]
      exact (mem_filter.mp ho).2
    refine ⟨(row o 0, row o 1), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa only [forced hg] using hg
    · simpa only [forced hg] using rebuild o

theorem count_le (c : Vertex → ℕ) : graph.count c ≤ 38 := by
  rw [← count_balanced]
  exact graph.count_le_balanced c (fun _ => 2) regular

end Net.Oct
end Networks
