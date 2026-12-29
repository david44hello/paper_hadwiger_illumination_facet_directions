-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

theorem share_sum (x : E → ℝ) (e : E) (S : Finset V) :
    ∑ v ∈ S, G.share x e v =
      (if G.left e ∈ S then x e else 0) + (if G.right e ∈ S then 1 - x e else 0) := by
  simp [share, sum_add_distrib]

theorem sum_total (x : E → ℝ) : ∑ v, G.total x v = (Fintype.card E : ℝ) := by
  unfold total
  rw [sum_comm]
  simp [G.share_sum]

theorem sum_indeg_on (o : E → Bool) (S : Finset V) :
    (∑ v ∈ S, G.indeg o v) = (univ.filter fun e => G.head o e ∈ S).card := by
  exact sum_card_fiberwise_eq_card_filter univ S (G.head o)

theorem sum_indeg (o : E → Bool) : ∑ v, G.indeg o v = Fintype.card E := by
  rw [sum_indeg_on]
  simp

theorem total_bits (o : E → Bool) :
    G.total (fun e => if o e then (1 : ℝ) else 0) = fun v => (G.indeg o v : ℝ) := by
  funext v
  simp only [total, indeg, ← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  cases h : o e <;> simp [share, head, h]

theorem valid_nonempty (hv : G.Valid b) : (G.body b).Nonempty := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv.2.1
  obtain ⟨x,hx,_⟩ := (hv.2.2.2.2 e).1
  exact ⟨x,hx⟩

theorem sum_demands (hv : G.Valid b) : ∑ v, b v = (Fintype.card E : ℝ) := by
  obtain ⟨x,_,rfl⟩ := G.valid_nonempty hv
  exact G.sum_total x

theorem demands_nonneg (hv : G.Valid b) (v : V) : 0 ≤ b v := by
  obtain ⟨x,hx,rfl⟩ := G.valid_nonempty hv
  apply sum_nonneg
  intro e _
  have he := hx e
  unfold share
  exact add_nonneg (ite_nonneg he.1 le_rfl) (ite_nonneg (sub_nonneg.mpr he.2) le_rfl)

/-- The allowed heads count whole edges, including edges with two eligible ends just once. -/
theorem allowed_lower (hp : p ∈ G.body b) (S : Finset V) :
    ∑ v ∈ S, b v ≤ (G.allowed p S : ℝ) := by
  rw [← hp.2]
  unfold total allowed
  rw [sum_comm, ← sum_boole]
  refine sum_le_sum fun e _ => ?_
  have h0 := (hp.1 e).1
  have h1 := (hp.1 e).2
  rw [share_sum]
  by_cases hl : G.left e ∈ S <;> by_cases hr : G.right e ∈ S <;>
    by_cases ha : p e = 0 <;> by_cases hb : p e = 1 <;>
    simp [hl, hr, ha, hb] <;> linarith

theorem allowed_le_capacity (p : E → ℝ) (S : Finset V) : G.allowed p S ≤ G.capacity S := by
  apply card_le_card
  intro e he
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  exact he.imp And.left And.left

/-- Full range supplies one more edge at each proper cut, including a singleton. -/
theorem cut_lower (hv : G.Valid b) (S : Finset V) (hS : Proper S) :
    (∑ v ∈ S, b v) + 1 ≤ (G.capacity S : ℝ) := by
  obtain ⟨e,_,he⟩ := hv.2.2.2.1 S hS
  have h : ∃ x ∈ G.body b, e ∈ univ.filter (fun i => G.left i ∈ S ∨ G.right i ∈ S) ∧
      e ∉ univ.filter (fun i => (G.left i ∈ S ∧ x i ≠ 0) ∨ (G.right i ∈ S ∧ x i ≠ 1)) := by
    by_cases hl : G.left e ∈ S
    · have hr : G.right e ∉ S := fun hr => he (iff_of_true hl hr)
      obtain ⟨x,hx,h0⟩ := (hv.2.2.2.2 e).1
      exact ⟨x,hx,by simp [hl,hr,h0]⟩
    · have hr : G.right e ∈ S := by by_contra hr; exact he (iff_of_false hl hr)
      obtain ⟨x,hx,h1⟩ := (hv.2.2.2.2 e).2
      exact ⟨x,hx,by simp [hl,hr,h1]⟩
  obtain ⟨x,hx,he₁,he₂⟩ := h
  have hlt : G.allowed x S < G.capacity S := by
    apply card_lt_card
    refine ⟨?_, fun hsub => he₂ (hsub he₁)⟩
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact hi.imp And.left And.left
  have hi : (G.allowed x S : ℝ) + 1 ≤ (G.capacity S : ℝ) := by exact_mod_cast hlt
  exact le_trans (add_le_add_left (G.allowed_lower hx S) 1) hi

private theorem submodular_touch (r : E → V → Prop) [DecidableRel r]
    (S T : Finset V) :
    let f := fun U : Finset V => univ.filter (fun e => ∃ v ∈ U, r e v)
    (f (S ∪ T)).card + (f (S ∩ T)).card ≤ (f S).card + (f T).card := by
  intro f
  have hu : f (S ∪ T) = f S ∪ f T := by
    ext e
    simp [f, or_and_right, exists_or]
  have hi : f (S ∩ T) ⊆ f S ∩ f T := by
    intro e he
    simp only [f, mem_filter, mem_univ, true_and, mem_inter] at he ⊢
    obtain ⟨v,⟨hs,ht⟩,hv⟩ := he
    exact ⟨⟨v,hs,hv⟩,⟨v,ht,hv⟩⟩
  rw [hu, ← card_union_add_card_inter (f S) (f T)]
  exact Nat.add_le_add_left (card_le_card hi) _

theorem capacity_submodular (S T : Finset V) :
    G.capacity (S ∪ T) + G.capacity (S ∩ T) ≤ G.capacity S + G.capacity T := by
  have h := submodular_touch (fun e v => G.left e = v ∨ G.right e = v) S T
  simpa [capacity, and_or_left, exists_or] using h

theorem allowed_submodular (x : E → ℝ) (S T : Finset V) :
    G.allowed x (S ∪ T) + G.allowed x (S ∩ T) ≤ G.allowed x S + G.allowed x T := by
  have h := submodular_touch
    (fun e v => (G.left e = v ∧ x e ≠ 0) ∨ (G.right e = v ∧ x e ≠ 1)) S T
  simpa [allowed, and_or_left, exists_or, ← and_assoc, ← exists_and_right] using h

end Net
end Networks
