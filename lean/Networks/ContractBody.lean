-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.ContractBasic
public import Networks.Single
public import SlabsIllumination.Basic

/-! # Removing a coordinate on a two-edge cut

The equation at the deleted vertex recovers its missing coordinate. The cut
equation bounds the variation of this coordinate by one even before we impose
its interval constraint, so full range makes that constraint redundant.
-/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open Finset SlabsIllumination

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Net V E} {b : V → ℝ}

namespace Contraction

variable (C : Contraction G)

/-- The edge crosses a cut with at most one other crossing edge. -/
def SmallCut : Prop :=
  ∃ S : Finset V, G.Crosses S C.edge ∧
    (univ.filter fun i => ¬ (G.left i ∈ S ↔ G.right i ∈ S)).card ≤ 2

omit [DecidableEq E] in
lemma exists_smallCut (hv : G.Valid b) (ht : ¬ G.TripleCut) :
    ∃ C : Contraction G, C.SmallCut := by
  unfold TripleCut at ht
  obtain ⟨S, hs⟩ := not_forall.mp ht
  obtain ⟨hS, hs⟩ := not_imp.mp hs
  obtain ⟨e, _, he⟩ := hv.2.2.2.1 S hS
  exact ⟨⟨e, hv.2.2.1 e⟩, S, he, Nat.le_of_lt_succ (lt_of_not_ge hs)⟩

private lemma shore_variation (S : Finset V) (hc : G.Crosses S C.edge)
    (hs : (univ.filter fun i => ¬ (G.left i ∈ S ↔ G.right i ∈ S)).card ≤ 2)
    (x y : E → ℝ) (ht : G.total x = G.total y)
    (hx : ∀ i : C.Edge, x i.val ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i : C.Edge, y i.val ∈ Set.Icc (0 : ℝ) 1) :
    (∑ v ∈ S, G.share x C.edge v) - (∑ v ∈ S, G.share y C.edge v) ≤ 1 := by
  have hsum := congrArg (fun f : V → ℝ => ∑ v ∈ S, f v) ht
  change (∑ v ∈ S, ∑ i, G.share x i v) = ∑ v ∈ S, ∑ i, G.share y i v at hsum
  rw [sum_comm, sum_comm (s := S), Fintype.sum_eq_add_sum_subtype_ne _ C.edge,
    Fintype.sum_eq_add_sum_subtype_ne (fun i => ∑ v ∈ S, G.share y i v) C.edge] at hsum
  let k (i : E) := if ¬ (G.left i ∈ S ↔ G.right i ∈ S) then (1 : ℕ) else 0
  have hcard : (∑ i : C.Edge, k i.val) ≤ 1 := by
    unfold Crosses at hc
    rw [card_filter, Fintype.sum_eq_add_sum_subtype_ne _ C.edge, ite_eq_left hc] at hs
    change 1 + (∑ i : C.Edge, k i.val) ≤ 2 at hs
    omega
  have hle :
      (∑ i : C.Edge, ∑ v ∈ S, G.share y i.val v) -
        (∑ i : C.Edge, ∑ v ∈ S, G.share x i.val v) ≤ 1 := by
    refine le_trans ?_ (show (↑(∑ i : C.Edge, k i.val) : ℝ) ≤ 1 by exact_mod_cast hcard)
    rw [← sum_sub_distrib, Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    rw [G.share_sum, G.share_sum]
    by_cases hl : G.left i.val ∈ S <;> by_cases hr : G.right i.val ∈ S <;>
      simp [k, hl, hr] <;> linarith only [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
  linarith only [hsum, hle]

lemma recovered_mem (hc : C.SmallCut) (hf : FullRange (G.body b))
    {x : E → ℝ} (ht : G.total x = b)
    (hx : ∀ i : C.Edge, x i.val ∈ Set.Icc (0 : ℝ) 1) :
    x C.edge ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨S, he, hs⟩ := hc
  have h (y : E → ℝ) (hy : y ∈ G.body b) :
      x C.edge - y C.edge ≤ 1 ∧ y C.edge - x C.edge ≤ 1 := by
    have ha := C.shore_variation S he hs x y (ht.trans hy.2.symm) hx (fun i => hy.1 _)
    have hb := C.shore_variation S he hs y x (hy.2.trans ht.symm) (fun i => hy.1 _) hx
    unfold Crosses at he
    by_cases hl : G.left C.edge ∈ S <;> by_cases hr : G.right C.edge ∈ S <;>
      simp [G.share_sum, hl, hr] at he ha hb <;> constructor <;> linarith only [ha, hb]
  obtain ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq1⟩⟩ := hf C.edge
  constructor <;> linarith only [(h q hq).2, (h p hp).1, hp0, hq1]

/-- The contribution at the deleted vertex from all surviving edges. -/
def remaining (y : C.Edge → ℝ) : ℝ :=
  ∑ i : C.Edge, ((if G.left i.val = G.left C.edge then y i else 0) +
    if G.right i.val = G.left C.edge then 1 - y i else 0)

omit [Fintype V] in
lemma deleted_total (x : E → ℝ) :
    G.total x (G.left C.edge) = x C.edge + C.remaining (C.restrict x) := by
  rw [total, Fintype.sum_eq_add_sum_subtype_ne _ C.edge]
  have he : G.share x C.edge (G.left C.edge) = x C.edge := by
    simp [share, C.ne.symm]
  rw [he]
  rfl

lemma total_iff (x : E → ℝ) :
    C.net.total (C.restrict x) = C.totals b ↔ C.push (G.total x) = C.push b := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun w => by
    rw [totals, C.push_total, eq_sub_iff_add_eq, add_comm]

lemma restrict_mem {x : E → ℝ} (hx : x ∈ G.body b) :
    C.restrict x ∈ C.net.body (C.totals b) :=
  ⟨fun i => hx.1 i.val, (C.total_iff x).2 (congrArg C.push hx.2)⟩

lemma fullRange (hf : FullRange (G.body b)) : FullRange (C.net.body (C.totals b)) := by
  intro i
  obtain ⟨⟨x, hx, he⟩, ⟨y, hy, he'⟩⟩ := hf i.val
  exact ⟨⟨_, C.restrict_mem hx, he⟩, ⟨_, C.restrict_mem hy, he'⟩⟩

/-- Lift through the merged total equations, then recover the interval constraint. -/
lemma lift (hc : C.SmallCut) (hf : FullRange (G.body b))
    {y : C.Edge → ℝ} (hy : y ∈ C.net.body (C.totals b)) :
    ∃ x ∈ G.body b, C.restrict x = y := by
  let x (i : E) : ℝ :=
    if h : i = C.edge then b (G.left C.edge) - C.remaining y else y ⟨i, h⟩
  have hr : C.restrict x = y := by
    funext i
    simp [restrict, x, i.property]
  have hl : G.total x (G.left C.edge) = b (G.left C.edge) := by
    rw [C.deleted_total, hr]
    simp [x]
  have ht : G.total x = b := by
    have hpush := (C.total_iff (b := b) x).1 (by rw [hr]; exact hy.2)
    funext v
    by_cases hv : v = G.left C.edge
    · exact hv.symm ▸ hl
    have he := congrFun hpush ⟨v, hv⟩
    rw [C.push_apply, C.push_apply, hl] at he
    exact add_left_cancel he
  have hx (i : C.Edge) : x i.val ∈ Set.Icc (0 : ℝ) 1 := by
    change C.restrict x i ∈ _
    rw [hr]
    exact hy.1 i
  refine ⟨x, ⟨fun i => ?_, ht⟩, hr⟩
  by_cases hi : i = C.edge
  · rw [hi]
    exact C.recovered_mem hc hf ht hx
  · exact hx ⟨i, hi⟩

/-- Restrict the edge coordinates, including on the ambient space. -/
def projection : (E → ℝ) →ₗ[ℝ] (C.Edge → ℝ) where
  toFun := C.restrict
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma projection_image (hc : C.SmallCut) (hf : FullRange (G.body b)) :
    C.projection.toAffineMap '' G.body b = C.net.body (C.totals b) := by
  refine Set.Subset.antisymm ?_ fun _ hy => C.lift hc hf hy
  rintro _ ⟨x, hx, rfl⟩
  exact C.restrict_mem hx

lemma projection_injOn (hv : G.Valid b) :
    Set.InjOn C.projection.toAffineMap (affineSpan ℝ (G.body b)) := by
  intro x hx y hy heq
  change C.restrict x = C.restrict y at heq
  have ht : G.total x = G.total y := by
    rw [Single.total_eq_iff, ← Single.span_body hv]
    exact sub_mem_vectorSpan_of_mem_affineSpan hx hy
  funext i
  by_cases hi : i = C.edge
  · subst i
    have he := congrFun ht (G.left C.edge)
    rw [C.deleted_total, C.deleted_total, heq] at he
    exact add_right_cancel he
  · exact congrFun heq ⟨i, hi⟩

/-- The projection preserves the illumination number and the equality case. -/
lemma hadwiger_iff (hv : G.Valid b) (hc : C.SmallCut) :
    Hadwiger (C.net.body (C.totals b)) C.net.dim ↔ Hadwiger (G.body b) G.dim := by
  have hi := C.projection_injOn hv
  rw [← C.projection_image hc hv.2.2.2.2, C.dim_eq, Hadwiger, Hadwiger,
    illuminationNumber_image_of_injOn _ hi, isParallelotope_image_of_injOn _ hi]

lemma cover (hc : C.SmallCut) (hf : FullRange (G.body b)) {c d : V → ℕ}
    (h : ∀ x ∈ G.body b, G.Realizes c x ∨ G.Realizes d x) :
    ∀ y ∈ C.net.body (C.totals b),
      C.net.Realizes (C.demand c) y ∨ C.net.Realizes (C.demand d) y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := C.lift hc hf hy
  exact (h x hx).imp (C.realizes) (C.realizes)

end Contraction
end Net
end Networks
