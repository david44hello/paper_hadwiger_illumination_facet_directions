-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Closing
public import Networks.CenteredCombine
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

/-- Theorem 1.1, centered allocations and a packing of weight four. -/
theorem Valid.centered {G : Net V E} (hv : G.Valid b)
    (hc : G.total (fun _ => 1/2) = b) (hp : G.Packing 4) :
    illuminationNumber (G.body b) < 2^G.dim := by
  obtain ⟨k,hk,_⟩ := G.exists_k hv
  have hS := G.centered_size hv hc hk
  by_cases h : k = 0
  · exact hv.centered_empty hp (card_eq_zero.mp (by omega))
  have hpos := Nat.one_le_iff_ne_zero.mpr h
  exact hv.centered_combine hp (terminals b) k hpos hS
    (G.centered_slices hv hc k hpos) (G.centered_lists hv k)

/-- All five alternatives and both strict conclusions of Theorem 1.1. -/
theorem main_result (b : V → ℝ) : G.MainClaim b :=
  G.main_of_centered (fun hv => hv.centered)

namespace StarExample

/-- Three leaves with three parallel copies per leaf, one nonintegral total
at each vertex. The boundary vectors are indexed by singletons. -/
def graph : Net (Option (Fin 3)) (Fin 3 × Fin 3) where
  left e := some e.1
  right _ := none

def totals : Option (Fin 3) → ℝ
  | none => 9/2
  | some _ => 3/2

private theorem mem (j : Fin 3) (z : ℝ) (hz : z = 0 ∨ z = 1) :
    (fun i => if i.2 = j then z else (3/2-z)/2) ∈ graph.body totals := by
  constructor
  · intro e
    by_cases h : e.2 = j <;> rcases hz with rfl | rfl <;> norm_num [h, Set.mem_Icc]
  · funext v
    rcases hz with rfl | rfl <;> fin_cases j <;> cases v with
    | none => norm_num [total, share, graph, totals, Fintype.sum_prod_type, Fin.sum_univ_succ]
    | some i =>
      fin_cases i <;> norm_num [total, share, graph, totals, Fintype.sum_prod_type, Fin.sum_univ_succ]

theorem valid : graph.Valid totals := by
  refine ⟨by decide, by decide, fun e => by simp [graph], ?_, ?_⟩
  · intro S hs
    by_contra hn
    have hmem (i : Fin 3) : some i ∈ S ↔ none ∈ S := by
      by_contra h
      exact hn ⟨(i,0), mem_univ _, h⟩
    obtain ⟨v,hv⟩ := hs.1
    have he : none ∈ S := by
      cases v with
      | none => exact hv
      | some i => exact (hmem i).mp hv
    apply hs.2
    ext v
    cases v with
    | none => simp [he]
    | some i => simp [hmem,he]
  · intro e
    exact ⟨⟨_,mem e.2 0 (Or.inl rfl),by simp⟩,⟨_,mem e.2 1 (Or.inr rfl),by simp⟩⟩

private theorem three_halves : ⌊(3 / 2 : ℝ)⌋₊ = 1 :=
  (Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 3 / 2)).mpr (by norm_num)

private theorem nine_halves : ⌊(9 / 2 : ℝ)⌋₊ = 4 :=
  (Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 9 / 2)).mpr (by norm_num)

theorem two_increments : (∑ v, frac totals v) = (2 : ℝ) := by
  norm_num [Fintype.sum_option, Fin.sum_univ_succ, frac, totals, floorVec, three_halves, nine_halves]

theorem all_terminals : terminals totals = univ := by
  ext v
  cases v <;> norm_num [terminals, frac, totals, floorVec, three_halves, nine_halves]

theorem illumination : Hadwiger (graph.body totals) 6 := by
  have h := (graph.main_result totals valid).2.2.1 (Or.inl (by decide))
  simpa [dim] using h

end StarExample

end Net
end Networks
