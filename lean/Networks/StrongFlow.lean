-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.StrongAtoms
public import Mathlib.Tactic.Ring

/-! # Cut totals and fractional edges -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Strong

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype A] [DecidableEq A] (G : Net V E)

def mass (x : E → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, G.total x v

def part (x : E → ℝ) (S : Finset V) (e : E) : ℝ :=
  (if G.left e ∈ S then x e else 0) + (if G.right e ∈ S then 1 - x e else 0)

def flow (d : E → ℝ) (S : Finset V) : ℝ :=
  ∑ e, ((if G.left e ∈ S then d e else 0) - (if G.right e ∈ S then d e else 0))

def fractional (x : E → ℝ) : Finset E := univ.filter fun e => x e ≠ 0 ∧ x e ≠ 1

@[simp] theorem mem_fractional (x : E → ℝ) (e : E) :
    e ∈ fractional x ↔ x e ≠ 0 ∧ x e ≠ 1 := by simp [fractional]

omit [Fintype V] in
theorem mass_eq (x : E → ℝ) (S : Finset V) : mass G x S = ∑ e, part G x S e := by
  unfold mass Net.total
  rw [sum_comm]
  simp [Net.share, part, sum_add_distrib]

theorem mass_univ (x : E → ℝ) : mass G x univ = Fintype.card E := by
  rw [mass_eq]
  simp [part]

omit [Fintype V] in
@[simp] theorem mass_singleton (x : E → ℝ) (v : V) : mass G x {v} = G.total x v := by
  simp [mass]

omit [Fintype V] in
theorem mass_mix (x y : E → ℝ) (S : Finset V) (a b : ℝ) (hab : a + b = 1) :
    mass G (a • x + b • y) S = a * mass G x S + b * mass G y S := by
  simp only [mass_eq, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [part, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> linarith

omit [Fintype V] in
theorem mass_shift (x d : E → ℝ) (S : Finset V) (t : ℝ) :
    mass G (x + t • d) S = mass G x S + t * flow G d S := by
  simp only [mass_eq, flow, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [part, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

omit [Fintype V] in
theorem continuous_mass (S : Finset V) : Continuous (fun x => mass G x S) := by
  simp only [mass_eq]
  apply continuous_finsetSum
  intro e _
  unfold part
  split_ifs <;> fun_prop

omit [Fintype A] in
theorem flow_fibers (d : E → ℝ) (c : V → A) (B : Finset A) :
    (∑ a ∈ B, flow G d (fiber c a)) = flow G d (univ.filter fun v => c v ∈ B) := by
  unfold flow
  rw [sum_comm]
  simp [sum_sub_distrib]

theorem flow_all (d : E → ℝ) (c : V → A) :
    (∑ a, flow G d (fiber c a)) = 0 := by
  rw [flow_fibers]
  simp [flow]

theorem flow_color (d : E → ℝ) (F : Finset (Finset V))
    (h : ∀ a, flow G d (fiber (color F) a) = 0) (S : Finset V) (hs : S ∈ F) :
    flow G d S = 0 := by
  let B : Finset (Finset (Finset V)) := univ.filter fun a => S ∈ a
  have he : (univ.filter fun v => color F v ∈ B) = S := by
    ext v
    simp [B, color, hs]
  rw [← he, ← flow_fibers]
  exact sum_eq_zero fun a _ => h a

omit [Fintype V] in
theorem part_whole (x : E → ℝ) (S : Finset V) (e : E)
    (h : ¬ (e ∈ fractional x ∧ G.Crosses S e)) : Whole (part G x S e) := by
  by_cases he : e ∈ fractional x
  · have hn : G.left e ∈ S ↔ G.right e ∈ S := not_not.mp fun hc => h ⟨he, hc⟩
    by_cases hl : G.left e ∈ S
    · simpa [part, hl, hn.mp hl] using Whole.one
    · simpa [part, hl, mt hn.mpr hl] using Whole.zero
  · simp only [mem_fractional, not_and_or, not_not] at he
    rcases he with he | he <;> simp [part, he] <;> split <;> first | exact Whole.one | exact Whole.zero

omit [Fintype V] in
theorem part_not_whole (x : E → ℝ) (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset V) (e : E) (hf : e ∈ fractional x) (hc : G.Crosses S e) :
    ¬ Whole (part G x S e) := by
  obtain ⟨hn₀, hn₁⟩ := (mem_fractional x e).mp hf
  have h₀ := lt_of_le_of_ne (hx e).1 hn₀.symm
  have h₁ := lt_of_le_of_ne (hx e).2 hn₁
  intro hw
  apply hw.not_between
  · unfold Net.Crosses at hc
    unfold part
    split_ifs <;> first | linarith | tauto
  · unfold Net.Crosses at hc
    unfold part
    split_ifs <;> first | linarith | tauto

open scoped Classical in
def incident (x : E → ℝ) (S : Finset V) := (fractional x).filter fun e => G.Crosses S e

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_incident (x : E → ℝ) (S : Finset V) (e : E) :
    e ∈ incident G x S ↔ e ∈ fractional x ∧ G.Crosses S e := by
  simp only [incident, mem_filter]

omit [Fintype V] in
/-- A cut of integral mass cannot have exactly one fractional edge across it. -/
theorem degree (x : E → ℝ) (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset V) (hw : Whole (mass G x S)) (hn : (incident G x S).Nonempty) :
    2 ≤ (incident G x S).card := by
  classical
  by_contra! h
  have hpos := card_pos.mpr hn
  obtain ⟨e, he⟩ := card_eq_one.mp (show (incident G x S).card = 1 by omega)
  have he' := (mem_incident G x S e).mp (by rw [he]; simp)
  apply part_not_whole G x hx S e he'.1 he'.2
  have hw' : Whole (∑ i ∈ univ.erase e, part G x S i) := by
    apply Whole.sum
    intro i hi
    apply part_whole
    intro hif
    have hmem := (mem_incident G x S i).mpr hif
    rw [he, mem_singleton] at hmem
    exact (mem_erase.mp hi).1 hmem
  rw [mass_eq] at hw
  have heq := sum_erase_add _ (part G x S) (mem_univ e)
  rw [← heq] at hw
  simpa using hw.sub hw'

end Strong
end Networks
