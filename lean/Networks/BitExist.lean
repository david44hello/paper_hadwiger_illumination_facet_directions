-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchDefs
public import Networks.Load
public import Networks.ParityInject
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

namespace Net

variable {V E I : Type} [DecidableEq V] [Fintype E] [Fintype I]
variable {G : Net V E} {M : Net V I} {S : Finset V}

/-- Each edge contributes its bit at both endpoints. -/
theorem incidence_apply (G : Net V E) (x : E → F₂) (v : V) :
    G.incidence x v =
      ∑ e, ((if G.left e = v then x e else 0) +
        (if G.right e = v then x e else 0)) := by
  rw [incidence, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]
  simp only [incidenceMatrix, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul]

theorem Matching.right_injective (hm : M.Matching S) :
    Function.Injective M.right := by
  intro i j h
  have hp : M.ports (i, false) = M.ports (j, false) := by
    simpa [ports] using h
  exact congrArg Prod.fst (hm.1 hp)

theorem Matching.left_ne_right (hm : M.Matching S) (i j : I) :
    M.left i ≠ M.right j := by
  intro h
  have hp : M.ports (i, true) = M.ports (j, false) := by
    simpa [ports] using h
  have hb : true = false := congrArg Prod.snd (hm.1 hp)
  cases hb

/-- Reading the parity at a right endpoint recovers its matching bit. -/
theorem Matching.incidence_right (hm : M.Matching S) (x : I → F₂) (i : I) :
    M.incidence x (M.right i) = x i := by
  rw [incidence_apply, sum_eq_single_of_mem i (mem_univ i)]
  · simp [hm.left_ne_right]
  · intro j _ hji
    have hr : M.right j ≠ M.right i :=
      fun h => hji (hm.right_injective h)
    simp [hm.left_ne_right, hr]

theorem Matching.incidence_injective (hm : M.Matching S) :
    Function.Injective M.incidence := by
  intro x y hxy
  funext i
  rw [← hm.incidence_right x i, ← hm.incidence_right y i, hxy]

theorem Matching.foldVertex_right (hm : M.Matching S) (i : I) :
    M.foldVertex (M.right i) = M.left i := by
  have hi : ∃ j, M.right j = M.right i := ⟨i, rfl⟩
  rw [foldVertex, dite_eq_left hi, hm.right_injective hi.choose_spec]

private theorem foldVertex_of_notMem (M : Net V I) (w : V)
    (hw : w ∉ univ.image M.right) : M.foldVertex w = w := by
  have hn : ¬ ∃ i, M.right i = w := by
    simpa only [mem_image, mem_univ, true_and] using hw
  rw [foldVertex, dite_eq_right hn]

variable [Fintype V]

/-- The sum of all vertex parities vanishes, including in the presence of loops. -/
theorem sum_incidence (G : Net V E) (x : E → F₂) :
    (∑ v, G.incidence x v) = 0 := by
  simp only [incidence_apply]
  rw [sum_comm]
  refine sum_eq_zero fun e _ => ?_
  simp only [sum_add_distrib, Fintype.sum_ite_eq]
  exact neg_eq_iff_add_eq_zero.mp (ZMod.neg_eq_self_mod_two (x e))

private theorem sum_endpoint_on_fiber (M : Net V I) (u v : V) (a : F₂) :
    (∑ w with M.foldVertex w = v, if u = w then a else 0) =
      if M.foldVertex u = v then a else 0 := by
  rw [sum_ite_eq _ u (fun _ => a)]
  by_cases hu : M.foldVertex u = v <;> simp [hu]

/-- The incidence row of an identified vertex sums all its original rows.
An empty fiber gives a zero row. -/
theorem incidence_folded_apply (G : Net V E) (M : Net V I)
    (x : E → F₂) (v : V) :
    (G.folded M).incidence x v =
      ∑ w with M.foldVertex w = v, G.incidence x w := by
  symm
  simp only [incidence_apply]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_add_distrib]
  exact congrArg₂ (fun a b : F₂ => a + b)
    (sum_endpoint_on_fiber M (G.left e) v (x e))
    (sum_endpoint_on_fiber M (G.right e) v (x e))

/-- The change in the vertex vector comes entirely from moving the right
endpoints of the matching to their respective left endpoints. -/
private theorem Matching.sub_fold_sum (hm : M.Matching S)
    (y : V → F₂) (v : V) :
    y v - (∑ w with M.foldVertex w = v, y w) =
      M.incidence (y ∘ M.right) v := by
  let d : V → F₂ := fun w =>
    (if w = v then y w else 0) -
      (if M.foldVertex w = v then y w else 0)
  have hz (w : V) (_ : w ∈ (univ : Finset V))
      (hw : w ∉ univ.image M.right) : d w = 0 := by
    simp only [d, foldVertex_of_notMem M w hw, sub_self]
  calc
    _ = ∑ w, d w := by
      simp only [d, sum_sub_distrib, Fintype.sum_ite_eq', sum_filter]
    _ = ∑ w ∈ univ.image M.right, d w :=
      (sum_subset (subset_univ (univ.image M.right)) hz).symm
    _ = M.incidence (y ∘ M.right) v := by
      rw [sum_image hm.right_injective.injOn, incidence_apply]
      refine sum_congr rfl fun i _ => ?_
      simp only [d, hm.foldVertex_right, Function.comp_apply,
        sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
      exact add_comm _ _

theorem incidence_sub_folded (G : Net V E) (hm : M.Matching S) (x : E → F₂) :
    G.incidence x - (G.folded M).incidence x =
      M.incidence (G.incidence x ∘ M.right) := by
  funext v
  rw [Pi.sub_apply, incidence_folded_apply]
  exact hm.sub_fold_sum (G.incidence x) v

/-- Evenness after identification is equivalent to having the original
odd vertices prescribed by a subset of the matching edges. -/
theorem incidence_folded_eq_zero_iff (G : Net V E) (hm : M.Matching S)
    (x : E → F₂) :
    (G.folded M).incidence x = 0 ↔
      G.incidence x ∈ LinearMap.range M.incidence := by
  have hd := incidence_sub_folded (M := M) G hm x
  constructor
  · intro hx
    rw [hx, sub_zero] at hd
    exact LinearMap.mem_range.mpr ⟨G.incidence x ∘ M.right, hd.symm⟩
  · intro hx
    obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hx
    have hr : G.incidence x ∘ M.right = a := by
      rw [← ha]
      funext i
      exact hm.incidence_right a i
    rw [hr, ha] at hd
    exact sub_eq_self.mp hd

private def vertexSum (α : Type) [Fintype α] :
    (α → F₂) →ₗ[F₂] F₂ :=
  ∑ v : α, (LinearMap.proj v : (α → F₂) →ₗ[F₂] F₂)

private theorem vertexSum_apply {α : Type} [Fintype α] (y : α → F₂) :
    vertexSum α y = ∑ v, y v := by
  simp only [vertexSum, LinearMap.sum_apply, LinearMap.proj_apply]

omit [DecidableEq V] in
private theorem Tree.edge_card_add_one (h : G.Tree univ) :
    Fintype.card E + 1 = Fintype.card V := by
  simpa only [card_univ] using h.2

variable [Nonempty V]

private theorem finrank_ker_vertexSum :
    Module.finrank F₂ (LinearMap.ker (vertexSum V)) + 1 = Fintype.card V := by
  obtain ⟨r⟩ := ‹Nonempty V›
  have hs : Function.Surjective (vertexSum V) := by
    intro a
    refine ⟨fun v => if r = v then a else 0, ?_⟩
    rw [vertexSum_apply, Fintype.sum_ite_eq]
  have h := (vertexSum V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_pi, Nat.add_comm] at h
  exact h

/-- A tree has trivial binary cycle space. -/
theorem Tree.incidence_injective (h : G.Tree univ) :
    Function.Injective G.incidence := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  rw [G.finrank_ker_incidence h.1, dim, h.edge_card_add_one, Nat.sub_self]

private theorem Tree.range_incidence (h : G.Tree univ) :
    LinearMap.range G.incidence = LinearMap.ker (vertexSum V) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    rw [LinearMap.mem_ker, vertexSum_apply, sum_incidence]
  · rw [LinearMap.finrank_range_of_inj h.incidence_injective, Module.finrank_pi]
    exact Nat.add_right_cancel
      (h.edge_card_add_one.trans (finrank_ker_vertexSum (V := V)).symm)

/-- The binary incidence map of a tree has precisely the zero-sum vectors
as its image. -/
theorem Tree.mem_range_incidence (h : G.Tree univ) (y : V → F₂) :
    y ∈ LinearMap.range G.incidence ↔ (∑ v, y v) = 0 := by
  rw [h.range_incidence, LinearMap.mem_ker, vertexSum_apply]

/-- Every zero-sum vertex vector has a unique realization on the tree. -/
theorem Tree.existsUnique_incidence (h : G.Tree univ) (y : V → F₂)
    (hy : (∑ v, y v) = 0) :
    ∃! x : E → F₂, G.incidence x = y := by
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp ((h.mem_range_incidence y).mpr hy)
  exact ⟨x, hx, fun z hz => h.incidence_injective (hz.trans hx.symm)⟩

theorem Tree.pathBits_of_incidence (h : G.Tree univ) (hm : M.Matching S)
    {D : (I → F₂) →ₗ[F₂] (E → F₂)}
    (hD : ∀ x, G.incidence (D x) = M.incidence x) :
    G.PathBits M D := by
  refine ⟨hD, ?_, ?_⟩
  · intro x y hxy
    apply hm.incidence_injective
    rw [← hD x, ← hD y, hxy]
  · apply SetLike.ext
    intro y
    rw [LinearMap.mem_ker, incidence_folded_eq_zero_iff (M := M) G hm y]
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
      exact LinearMap.mem_range.mpr
        ⟨x, (hD x).symm.trans (congrArg G.incidence hx)⟩
    · intro hy
      obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
      exact LinearMap.mem_range.mpr
        ⟨x, h.incidence_injective ((hD x).trans hx)⟩

/-- Lemma 8.1. The matching bits correspond bijectively to the even
subgraphs of the folded tree, retaining every isolated vertex. -/
theorem Tree.exists_pathBits [DecidableEq E] [DecidableEq I]
    (h : G.Tree univ) (hm : M.Matching S) :
    ∃ D, G.PathBits M D := by
  have hr (x : I → F₂) : M.incidence x ∈ Set.range G.incidence :=
    (h.existsUnique_incidence (M.incidence x) (M.sum_incidence x)).exists
  let D := M.incidence.codLift G.incidence h.incidence_injective hr
  have hc : G.incidence.comp D = M.incidence := by
    unfold D
    rw [LinearMap.comp_codLift]
  exact ⟨D, h.pathBits_of_incidence hm (D := D)
    (fun x => LinearMap.congr_fun hc x)⟩

end Net
end Networks
