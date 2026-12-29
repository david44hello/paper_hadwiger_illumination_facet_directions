-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Condensation
public import Networks.Single
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

namespace Net

open Module

variable {C V E : Type}

abbrev Internal (G : Net V E) (q : V → C) :=
  {e : E // q (G.left e) = q (G.right e)}

def internalNet (G : Net V E) (q : V → C) : Net V (G.Internal q) where
  left e := G.left e.val
  right e := G.right e.val

variable [Fintype E] [DecidableEq C]

lemma card_internal_add_outside (G : Net V E) (q : V → C) :
    Fintype.card (G.Internal q) + Fintype.card (G.Outside q) = Fintype.card E := by
  rw [← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.sumCompl fun e : E => q (G.left e) = q (G.right e))

variable [DecidableEq V]

lemma indeg_internal_add_outside (G : Net V E) (q : V → C) (u : E → Bool) (v : V) :
    (G.internalNet q).indeg (u ∘ Subtype.val) v +
      (univ.filter fun e : G.Outside q => G.head u e.val = v).card = G.indeg u v := by
  simp only [indeg, Finset.card_filter]
  exact Fintype.sum_subtype_add_sum_subtype
    (fun e : E => q (G.left e) = q (G.right e))
    (fun e => if G.head u e = v then (1 : ℕ) else 0)

namespace Components

variable [Fintype V]
variable {G : Net V E} {q : V → C} {c : V → ℕ} {o : E → Bool}

lemma internal_indeg_eq (h : G.Components q c o) (u : E → Bool) (hu : G.indeg u = c) :
    (G.internalNet q).indeg (u ∘ Subtype.val) =
      (G.internalNet q).indeg (o ∘ Subtype.val) := by
  funext v
  have hout : (univ.filter fun e : G.Outside q => G.head u e.val = v) =
      (univ.filter fun e : G.Outside q => G.head o e.val = v) := by
    apply Finset.filter_congr
    intro e _
    change G.head u e.val = v ↔ G.head o e.val = v
    unfold head
    rw [h.fixed u hu e.val e.property]
  have hs := G.indeg_internal_add_outside q u v
  rw [hout, hu, ← h.base, ← G.indeg_internal_add_outside q o v] at hs
  exact Nat.add_right_cancel hs

def restrictChoices [DecidableEq E] (h : G.Components q c o) :
    ↥(Single.choices G c) ↪
      ↥(Single.choices (G.internalNet q) ((G.internalNet q).indeg (o ∘ Subtype.val))) where
  toFun u := ⟨u.val ∘ Subtype.val, by
    rw [Single.choices, mem_filter]
    exact ⟨mem_univ _, h.internal_indeg_eq u.val (mem_filter.mp u.property).2⟩⟩
  inj' := by
    intro u w he
    apply Subtype.ext
    funext e
    by_cases hi : q (G.left e) = q (G.right e)
    · have he' : (fun i : G.Internal q => u.val i.val) =
          (fun i : G.Internal q => w.val i.val) := congrArg Subtype.val he
      exact congrFun he' ⟨e, hi⟩
    · exact (h.fixed u.val (mem_filter.mp u.property).2 e hi).trans
        (h.fixed w.val (mem_filter.mp w.property).2 e hi).symm

omit [DecidableEq C] in
lemma eq_of_internal (h : G.Components q c o) {p : V → ℝ}
    (hp : ∀ e : G.Internal q, p (G.left e.val) = p (G.right e.val))
    {v w : V} (hvw : q v = q w) : p v = p w := by
  classical
  by_contra hne
  let S := univ.filter fun u => p v = p u
  have hv : v ∈ S := by simp [S]
  have hw : w ∉ S := fun hw => hne (mem_filter.mp hw).2
  obtain ⟨e, hi, ht, hh⟩ := h.inside S ⟨v, hv, w, hw, hvw⟩
  have he : p (G.left e) = p (G.right e) := hp ⟨e, hi⟩
  apply hh
  cases ho : o e <;> simpa [S, tail, head, ho, he] using ht

lemma internal_transpose_ker (h : G.Components q c o) :
    LinearMap.ker (Single.incidence (G.internalNet q)).transpose.mulVecLin =
      LinearMap.range (LinearMap.funLeft ℝ ℝ q) := by
  have he (p : V → ℝ) (e : G.Internal q) :
      (Single.incidence (G.internalNet q)).transpose.mulVecLin p e =
        p (G.left e.val) - p (G.right e.val) := by
    have hs (v : V) :
        (∑ x : V, (if v = x then (1 : ℝ) else 0) * p x) = p v := by
      rw [Finset.sum_eq_single_of_mem v (mem_univ v)]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Single.incidence, Matrix.of_apply, sub_mul, sum_sub_distrib]
    exact congrArg₂ (fun a b : ℝ => a - b) (hs (G.left e.val)) (hs (G.right e.val))
  ext p
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hp
    have hp' (e : G.Internal q) : p (G.left e.val) = p (G.right e.val) := by
      have hz := congrFun hp e
      rw [he, Pi.zero_apply, sub_eq_zero] at hz
      exact hz
    obtain ⟨r, hr⟩ := h.onto.hasRightInverse
    refine ⟨p ∘ r, ?_⟩
    funext v
    change p (r (q v)) = p v
    exact h.eq_of_internal hp' (hr (q v))
  · rintro ⟨g, rfl⟩
    funext e
    rw [he, Pi.zero_apply, sub_eq_zero]
    exact congrArg g e.property

variable [Fintype C]

lemma internal_rank_add_card (h : G.Components q c o) :
    (Single.incidence (G.internalNet q)).rank + Fintype.card C = Fintype.card V := by
  have ht :=
    (Single.incidence (G.internalNet q)).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, h.internal_transpose_ker,
    LinearMap.finrank_range_of_inj
      (LinearMap.funLeft_injective_of_surjective ℝ ℝ q h.onto)] at ht
  simpa only [finrank_pi] using ht

lemma internal_dimensions (h : G.Components q c o) :
    Fintype.card V + Fintype.card (G.Outside q) +
      finrank ℝ (Single.circulation (G.internalNet q)) =
        Fintype.card E + Fintype.card C := by
  have hr := h.internal_rank_add_card
  have he := G.card_internal_add_outside q
  have hm := (Single.incidence (G.internalNet q)).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, finrank_pi] at hm
  unfold Single.circulation
  omega

theorem card_le (h : G.Components q c o) :
    Fintype.card V + Fintype.card (G.Outside q) ≤ Fintype.card E + Fintype.card C := by
  have hd := h.internal_dimensions
  omega

lemma finrank_internal_circulation (h : G.Components q c o) :
    finrank ℝ (Single.circulation (G.internalNet q)) =
      Fintype.card E - Fintype.card (G.Outside q) -
        (Fintype.card V - Fintype.card C) := by
  have hd := h.internal_dimensions
  have hc := Fintype.card_le_of_surjective q h.onto
  omega

theorem count_le [DecidableEq E] (h : G.Components q c o) :
    G.count c ≤ 2 ^ (Fintype.card E - Fintype.card (G.Outside q) -
      (Fintype.card V - Fintype.card C)) := by
  obtain ⟨a, f, hf⟩ := Single.coordinates _ h.finrank_internal_circulation
  have hi := (Single.choices_injective hf ((G.internalNet q).indeg (o ∘ Subtype.val))).comp
    h.restrictChoices.injective
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  exact hc

end Components
end Net
end Networks
