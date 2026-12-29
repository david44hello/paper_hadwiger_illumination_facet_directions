-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.StrongExtreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology

/-! # Strong rounding, Lemma 6.1

The compact rounding polytope has only integral extreme points. Each is the
share vector of an orientation with usable indegrees. Finiteness of the set
of orientations removes the closure in the Krein-Milman theorem.
-/
@[expose] public section

noncomputable section
open Finset
namespace Networks

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Net V E}
    {b : V → ℝ} {p : E → ℝ}

namespace Strong

omit [Fintype V] in
private theorem submodular (G : Net V E) (S T : Finset V) :
    G.capacity (S ∪ T) + G.capacity (S ∩ T) ≤ G.capacity S + G.capacity T := by
  simp only [Net.capacity, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  simp only [mem_union, mem_inter]
  split_ifs <;> grind

/-- Use full range to place one crossing edge entirely outside the cut. -/
private theorem cut_bound (hG : G.Valid b) (S : Finset V) (hS : Proper S) :
    (∑ v ∈ S, b v) + 1 ≤ (G.capacity S : ℝ) := by
  classical
  obtain ⟨e, _, hc⟩ := hG.2.2.2.1 S hS
  have hq : ∃ q ∈ G.body b, part G q S e = 0 := by
    by_cases hl : G.left e ∈ S
    · have hr : G.right e ∉ S := fun hr => hc (iff_of_true hl hr)
      obtain ⟨q, hq, he⟩ := (hG.2.2.2.2 e).1
      exact ⟨q, hq, by simp [part, hl, hr, he]⟩
    · have hr : G.right e ∈ S := by
        by_contra hn
        exact hc (iff_of_false hl hn)
      obtain ⟨q, hq, he⟩ := (hG.2.2.2.2 e).2
      exact ⟨q, hq, by simp [part, hl, hr, he]⟩
  obtain ⟨q, hq, he⟩ := hq
  rw [← hq.2]
  change mass G q S + 1 ≤ _
  rw [mass_eq, Net.capacity, card_filter, Nat.cast_sum]
  calc
    _ = ∑ i, (part G q S i + if i = e then (1 : ℝ) else 0) := by simp [sum_add_distrib]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i = e
      · subst i
        have hor : G.left e ∈ S ∨ G.right e ∈ S := by
          unfold Net.Crosses at hc
          tauto
        simp [he, hor]
      · by_cases hl : G.left i ∈ S <;> by_cases hr : G.right i ∈ S <;>
          simp [hi, part, hl, hr] <;> linarith [(hq.1 i).1, (hq.1 i).2]

end Strong

namespace Net
open Strong

/-- Strong rounding for a point satisfying the cut slack inequalities. -/
theorem strong_rounding_of_cuts (hp : p ∈ G.body b)
    (hcut : ∀ S, Proper S → (∑ v ∈ S, b v) + 1 ≤ (G.capacity S : ℝ))
    (hsub : ∀ S T, G.capacity (S ∪ T) + G.capacity (S ∩ T) ≤ G.capacity S + G.capacity T) :
    p ∈ convexHull ℝ {q | ∃ o, Net.Respects o p ∧ G.Usable (G.indeg o) ∧
      (∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊) ∧
      q = (fun e => if o e then (1 : ℝ) else 0)} := by
  classical
  have hi := fun x hx => integral_orientation G b p x (extremePoints_subset hx)
    (extreme_integral G b p hsub x hx)
  have hf : (poly G b p).extremePoints ℝ ⊆ Set.range (shares (E := E)) := by
    intro x hx
    obtain ⟨o, _, _, _, ho⟩ := hi x hx
    exact ⟨o, ho.symm⟩
  have hfin := (Set.finite_range _).subset hf
  have he := closure_convexHull_extremePoints (compact_poly G b p) (convex_poly G b p)
  rw [(hfin.isClosed_convexHull ℝ).closure_eq] at he
  have hm := mem_poly G b p hp hcut
  rw [← he] at hm
  exact convexHull_mono (fun ⦃x⦄ hx => hi x hx) hm

/-- Lemma 6.1. The given point is a convex combination of respecting
orientations with usable indegrees and simultaneous rounding at all vertices. -/
theorem strong_rounding (hG : G.Valid b) (hp : p ∈ G.body b) :
    p ∈ convexHull ℝ {q | ∃ o, Net.Respects o p ∧ G.Usable (G.indeg o) ∧
      (∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊) ∧
      q = (fun e => if o e then (1 : ℝ) else 0)} :=
  strong_rounding_of_cuts hp (Strong.cut_bound hG) (Strong.submodular G)

end Net
end Networks
