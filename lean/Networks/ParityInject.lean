-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Even subgraphs and independent edge indicators -/

@[expose] public section
noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

variable {V E : Type}

section Coordinates

variable {K M : Type} [Field K]

private theorem exists_basis_on_finset [Fintype E] [AddCommGroup M] [Module K M]
    (p : E → M) (hp : Submodule.span K (Set.range p) = ⊤) :
    ∃ T : Finset E, ∃ b : Module.Basis ↥T K M, ∀ e : ↥T, b e = p e.val := by
  classical
  obtain ⟨s, _, _, hspan, hi⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty K p)
      (Set.empty_subset (Set.univ : Set E))
  obtain ⟨T, rfl⟩ : ∃ T : Finset E, (T : Set E) = s :=
    ⟨s.toFinset, Set.coe_toFinset s⟩
  rw [Set.image_univ, Set.image_eq_range] at hspan
  change LinearIndependent K (fun e : ↥T => p e.val) at hi
  have ht : ⊤ ≤ Submodule.span K (Set.range (fun e : ↥T => p e.val)) :=
    hp.ge.trans (Submodule.span_le.mpr hspan)
  exact ⟨T, Module.Basis.mk hi ht, Module.Basis.mk_apply hi ht⟩

private def coordinateForm (W : Submodule K (E → K)) (e : E) :
    Module.Dual K W :=
  (LinearMap.proj e : (E → K) →ₗ[K] K).comp W.subtype

private theorem span_coordinateForm [Fintype E] (W : Submodule K (E → K)) :
    Submodule.span K (Set.range (coordinateForm W)) = ⊤ := by
  classical
  apply Submodule.span_eq_top_of_ne_zero
  intro x hx
  by_contra h
  apply hx
  apply Subtype.ext
  funext e
  change coordinateForm W e x = 0
  by_contra he
  exact h ⟨coordinateForm W e, ⟨e, rfl⟩, he⟩

/-- A subspace of a finite function space has a set of free coordinates. -/
theorem exists_bijective_restriction [Fintype E] (W : Submodule K (E → K)) :
    ∃ T : Finset E, T.card = Module.finrank K W ∧
      Function.Bijective (fun x : W => fun e : ↥T => x.val e.val) := by
  classical
  obtain ⟨T, b, hb⟩ :=
    exists_basis_on_finset (K := K) (coordinateForm W) (span_coordinateForm W)
  let f : W ≃ₗ[K] (↥T → K) :=
    (Module.evalEquiv K W).trans b.dualBasis.equivFun
  refine ⟨T, ?_, ?_⟩
  · simpa only [Module.finrank_pi, Fintype.card_coe] using f.finrank_eq.symm
  · have hf : ⇑f = (fun x : W => fun e : ↥T => x.val e.val) := by
      funext x e
      change b.dualBasis.equivFun (Module.evalEquiv K W x) e = x.val e.val
      rw [b.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply]
      exact congrArg (fun l : Module.Dual K W => l x) (hb e)
    rw [← hf]
    exact f.bijective

private theorem rank_add_finrank_ker_mulVecLin [Fintype E] (A : Matrix V E K) :
    A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card E := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.range_mulVecLin, Matrix.finrank_span_range_col, Module.finrank_pi] at h
  exact h

end Coordinates

namespace Net

/-- The binary indicator of a chosen set of edges. -/
def edgeBits [DecidableEq E] (A : Finset E) (e : E) : ZMod 2 :=
  if e ∈ A then 1 else 0

theorem edgeBits_eq_one [DecidableEq E] (A : Finset E) (e : E) :
    edgeBits A e = 1 ↔ e ∈ A := by
  by_cases he : e ∈ A <;> simp [edgeBits, he]

theorem edgeBits_bijective [Fintype E] [DecidableEq E] :
    Function.Bijective (edgeBits (E := E)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro A B h
    ext e
    rw [← edgeBits_eq_one A e, ← edgeBits_eq_one B e, h]
  · rw [Fintype.card_finset, Fintype.card_fun, ZMod.card]

variable (J : Net V E)

/-- A function agreeing across every edge of a connected network is constant. -/
theorem eq_of_eq_on_edges [Fintype V] [Fintype E] {α : Type}
    (hJ : J.Connected) (x : V → α)
    (hx : ∀ e, x (J.left e) = x (J.right e)) (u v : V) :
    x u = x v := by
  classical
  let S : Finset V := univ.filter fun w => x w = x u
  have hS (w : V) : w ∈ S ↔ x w = x u := by simp [S]
  by_contra h
  have hne : S ≠ univ := by
    intro hs
    have hv : v ∈ S := by
      rw [hs]
      exact mem_univ v
    exact h ((hS v).mp hv).symm
  obtain ⟨e, _, hc⟩ := hJ S ⟨⟨u, (hS u).mpr rfl⟩, hne⟩
  apply hc
  rw [hS (J.left e), hS (J.right e), hx e]

variable [DecidableEq V]

/-- Each endpoint contributes one, so a loop contributes twice. -/
def incidenceMatrix : Matrix V E (ZMod 2) :=
  Matrix.of fun v e =>
    (if J.left e = v then (1 : ZMod 2) else 0) +
    (if J.right e = v then 1 else 0)

/-- Degree parity in the subgraph with edge set `A`. -/
def parity (A : Finset E) (v : V) : ZMod 2 :=
  ∑ e ∈ A, J.incidenceMatrix v e

theorem parity_eq_sum (A : Finset E) (v : V) :
    J.parity A v =
      ∑ e ∈ A, ((if J.left e = v then (1 : ZMod 2) else 0) +
        (if J.right e = v then 1 else 0)) := by
  rfl

/-- The binary incidence map from edge indicators to vertex parities. -/
def incidence [Fintype E] : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  J.incidenceMatrix.mulVecLin

theorem incidence_edgeBits [Fintype E] [DecidableEq E] (A : Finset E) :
    J.incidence (edgeBits A) = J.parity A := by
  funext v
  rw [incidence, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]
  simp only [edgeBits, mul_ite, mul_one, mul_zero, Fintype.sum_extend_by_zero, parity]

variable [Fintype V]

/-- In characteristic two the transpose records endpoint differences. -/
theorem incidence_transpose_apply (x : V → ZMod 2) (e : E) :
    J.incidenceMatrix.transpose.mulVecLin x e = x (J.left e) - x (J.right e) := by
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]
  simp only [Matrix.transpose_apply, incidenceMatrix, Matrix.of_apply,
    add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Fintype.sum_ite_eq, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

theorem mem_ker_incidence_transpose (x : V → ZMod 2) :
    x ∈ LinearMap.ker J.incidenceMatrix.transpose.mulVecLin ↔
      ∀ e, x (J.left e) = x (J.right e) := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [incidence_transpose_apply, Pi.zero_apply, sub_eq_zero]

variable [Fintype E]

/-- All edge sets whose degree parity vanishes at every vertex. -/
def evenSubgraphs : Finset (Finset E) :=
  univ.filter fun A => ∀ v, J.parity A v = 0

theorem mem_evenSubgraphs (A : Finset E) :
    A ∈ J.evenSubgraphs ↔ ∀ v, J.parity A v = 0 := by
  simp only [evenSubgraphs, mem_filter, mem_univ, true_and]

/-- Edge indicators identify even subgraphs with the incidence kernel. -/
def evenSubgraphsEquivKer [DecidableEq E] :
    ↥(J.evenSubgraphs) ≃ ↥(LinearMap.ker J.incidence) :=
  Equiv.subtypeEquiv
    (p := fun A => A ∈ J.evenSubgraphs)
    (q := fun x => x ∈ LinearMap.ker J.incidence)
    (Equiv.ofBijective edgeBits edgeBits_bijective)
    (by
      intro A
      change A ∈ J.evenSubgraphs ↔ edgeBits A ∈ LinearMap.ker J.incidence
      simp only [mem_evenSubgraphs, LinearMap.mem_ker, incidence_edgeBits,
        funext_iff, Pi.zero_apply])

theorem evenSubgraphsEquivKer_apply [DecidableEq E] (A : ↥(J.evenSubgraphs)) :
    (J.evenSubgraphsEquivKer A).val = edgeBits A.val := by
  rfl

variable [Nonempty V]

/-- Connectedness makes the transpose kernel precisely the constant functions. -/
theorem ker_incidence_transpose (hJ : J.Connected) :
    LinearMap.ker J.incidenceMatrix.transpose.mulVecLin =
      LinearMap.range (LinearMap.const : ZMod 2 →ₗ[ZMod 2] (V → ZMod 2)) := by
  obtain ⟨u⟩ := ‹Nonempty V›
  ext x
  rw [J.mem_ker_incidence_transpose, LinearMap.mem_range]
  constructor
  · intro hx
    refine ⟨x u, ?_⟩
    funext v
    exact J.eq_of_eq_on_edges hJ x hx u v
  · rintro ⟨c, rfl⟩ e
    rfl

theorem finrank_ker_incidence_transpose (hJ : J.Connected) :
    Module.finrank (ZMod 2) (LinearMap.ker J.incidenceMatrix.transpose.mulVecLin) = 1 := by
  have hi : Function.Injective
      (LinearMap.const : ZMod 2 →ₗ[ZMod 2] (V → ZMod 2)) := by
    intro a b hab
    exact congrFun hab (Classical.choice ‹Nonempty V›)
  rw [J.ker_incidence_transpose hJ, LinearMap.finrank_range_of_inj hi,
    Module.finrank_self]

theorem rank_incidence_add_one (hJ : J.Connected) :
    J.incidenceMatrix.rank + 1 = Fintype.card V := by
  have h := rank_add_finrank_ker_mulVecLin J.incidenceMatrix.transpose
  rw [Matrix.rank_transpose, J.finrank_ker_incidence_transpose hJ] at h
  exact h

/-- The dimension of the binary cycle space of a connected network. -/
theorem finrank_ker_incidence (hJ : J.Connected) :
    Module.finrank (ZMod 2) (LinearMap.ker J.incidence) = J.dim := by
  have h := rank_add_finrank_ker_mulVecLin J.incidenceMatrix
  rw [incidence, dim, ← h, ← J.rank_incidence_add_one hJ, Nat.add_right_comm,
    Nat.add_sub_cancel_left]

/-- The first list of independent bits in Lemma 8.1. Every assignment on `T`
extends uniquely to a vector of zero vertex parity. -/
theorem exists_independent_bits (hJ : J.Connected) :
    ∃ T : Finset E, T.card = Fintype.card E + 1 - Fintype.card V ∧
      Function.Bijective
        (fun x : LinearMap.ker J.incidence => fun e : ↥T => x.val e.val) := by
  obtain ⟨T, hT, hb⟩ := exists_bijective_restriction (LinearMap.ker J.incidence)
  exact ⟨T, hT.trans (J.finrank_ker_incidence hJ), hb⟩

variable [DecidableEq E]

/-- The same restriction bijection expressed on actual edge sets. -/
theorem exists_independent_edgeBits (hJ : J.Connected) :
    ∃ T : Finset E, T.card = Fintype.card E + 1 - Fintype.card V ∧
      Function.Bijective
        (fun A : ↥(J.evenSubgraphs) => fun e : ↥T => edgeBits A.val e.val) := by
  obtain ⟨T, hT, hb⟩ := J.exists_independent_bits hJ
  refine ⟨T, hT, ?_⟩
  have h := hb.comp J.evenSubgraphsEquivKer.bijective
  simpa only [Function.comp_def, evenSubgraphsEquivKer_apply] using h

/-- A connected network on a nonempty vertex set has exactly `2 ^ (m + 1 - n)`
even subgraphs, with loops and parallel edges allowed. -/
theorem card_evenSubgraphs (hJ : J.Connected) :
    J.evenSubgraphs.card = 2 ^ (Fintype.card E + 1 - Fintype.card V) := by
  obtain ⟨T, hT, hb⟩ := J.exists_independent_edgeBits hJ
  calc
    J.evenSubgraphs.card = Fintype.card ↥(J.evenSubgraphs) :=
      (Fintype.card_coe J.evenSubgraphs).symm
    _ = Fintype.card (↥T → ZMod 2) := Fintype.card_of_bijective hb
    _ = 2 ^ (Fintype.card E + 1 - Fintype.card V) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hT]

end Net
end Networks
