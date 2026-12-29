-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchDefs
public import Networks.PairCauchy
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

open ConditionalCS

namespace Net.TwoLists

lemma support_weight {E : Type} [Fintype E] (x : E → ZMod 2) :
    (2 / 3 : ℝ) ^ (univ.filter fun e => x e ≠ 0).card =
      ∏ e, w (x e) := by
  rw [← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : x e = 0 <;> simp [w, he]

lemma coord_weight {E : Type} (A : Finset E) (x : E → ZMod 2) :
    weight (Coord A x) = ∏ e ∈ A, w (x e) := by
  exact Finset.prod_coe_sort A (fun e => w (x e))

lemma weight_le_two_coords {E : Type} [Fintype E] [DecidableEq E]
    {A B : Finset E} (hAB : Disjoint A B) (x : E → ZMod 2) :
    (2 / 3 : ℝ) ^ (univ.filter fun e => x e ≠ 0).card ≤
      weight (Coord A x) * weight (Coord B x) := by
  rw [support_weight, coord_weight, coord_weight, ← Finset.prod_union hAB]
  have hw (e : E) : 0 ≤ w (x e) ∧ w (x e) ≤ 1 := by
    unfold w
    split <;> norm_num
  exact Finset.prod_le_prod_of_subset_of_le_one₀
    (Finset.subset_univ (A ∪ B))
    (fun e _ => (hw e).1) (fun e _ _ => (hw e).2)

lemma paired_weight_sum {I U V : Type}
    [Fintype I] [DecidableEq I]
    [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (a : (I → ZMod 2) →ₗ[ZMod 2] (U → ZMod 2))
    (b : (I → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    (ha : Function.Bijective a) (hb : Function.Surjective b) :
    (∑ s : I → ZMod 2, weight (a s) * weight (b s)) ≤
      (5 / 3 : ℝ) ^ (Fintype.card U - Fintype.card V) *
        (13 / 9 : ℝ) ^ Fintype.card V := by
  let e := LinearEquiv.ofBijective a ha
  let f := b.comp e.symm.toLinearMap
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨s, rfl⟩ := hb y
    refine ⟨e s, ?_⟩
    change b (e.symm (e s)) = b s
    rw [e.symm_apply_apply]
  calc
    _ = ∑ x : U → ZMod 2, weight x * weight (f x) := by
      refine Fintype.sum_bijective e e.bijective _ _ ?_
      intro s
      change weight (e s) * weight (b s) =
        weight (e s) * weight (b (e.symm (e s)))
      rw [e.symm_apply_apply]
    _ ≤ _ := conditional_cauchy_schwarz f hf

lemma normalize_bound {n l : ℕ} (h : l ≤ n) :
    ((5 / 3 : ℝ) ^ (n - l) * (13 / 9 : ℝ) ^ l) / 2 ^ n =
      (5 / 6 : ℝ) ^ n * (13 / 15 : ℝ) ^ l := by
  rw [show (13 / 9 : ℝ) = (5 / 3) * (13 / 15) by norm_num,
    mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h,
    mul_div_right_comm, ← div_pow,
    show (5 / 3 : ℝ) / 2 = 5 / 6 by norm_num]

theorem weight_bound {I E : Type}
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    (D : (I → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2))
    (l : ℕ) (hl : Networks.Net.TwoLists D l) :
    (∑ s : I → ZMod 2, (2 / 3 : ℝ) ^
      (univ.filter fun e => D s e ≠ 0).card) / (2 ^ Fintype.card I : ℝ) ≤
      (5 / 6 : ℝ) ^ Fintype.card I * (13 / 15 : ℝ) ^ l := by
  obtain ⟨A, B, hAB, hA, hB, ha, hb⟩ := hl
  have hle : l ≤ Fintype.card I := by
    obtain ⟨s, hs, -⟩ := exists_pivots ((Coord B).comp D) hb
    rw [Fintype.card_coe, hB] at hs
    rw [← hs]
    exact s.card_le_univ
  have hsum := paired_weight_sum ((Coord A).comp D) ((Coord B).comp D) ha hb
  simp only [Fintype.card_coe, hA, hB] at hsum
  rw [← normalize_bound hle]
  refine div_le_div_of_nonneg_right (le_trans ?_ hsum) (pow_nonneg (by norm_num) _)
  refine Finset.sum_le_sum fun s _ => ?_
  exact weight_le_two_coords hAB (D s)

end Net.TwoLists

end Networks
