-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.LoopsBasic
public import Networks.LoopsProduct
public import Networks.Vertex
public import Networks.Four

/-! # Loop splitting and Proposition 3.1 with loops -/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open SlabsIllumination

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Net V E)

/-- The total equations cut out an affine subspace of the edge-coordinate space. -/
theorem convex_body (b : V → ℝ) : Convex ℝ (G.body b) := by
  intro x hx y hy a t ha ht hat
  refine ⟨fun e => convex_Icc (0 : ℝ) 1 (hx.1 e) (hy.1 e) ha ht hat, ?_⟩
  refine Eq.trans ((Single.total_eq_iff G _ x).2 ?_) hx.2
  have heq : a • x + t • y - x = t • (y - x) := by
    calc
      _ = a • x + t • y - (a + t) • x := by rw [hat, one_smul]
      _ = _ := by rw [add_smul, smul_sub, add_sub_add_left_eq_sub]
  rw [heq]
  exact (Single.circulation G).smul_mem _ ((Single.total_eq_iff G y x).1 (hy.2.trans hx.2.symm))

theorem isConvexBody_body {b : V → ℝ} (hne : (G.body b).Nonempty) :
    IsConvexBody (G.body b) :=
  ⟨G.convex_body b, G.isCompact_body b, hne⟩

/-- Put the nonloops first and enumerate the remaining independent coordinates. -/
def loopIndex : G.NonloopEdge ⊕ Fin (Fintype.card G.LoopEdge) ≃ E :=
  ((Equiv.refl G.NonloopEdge).sumCongr (Fintype.equivFin G.LoopEdge).symm).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl fun e => G.left e = G.right e))

def splitLoops :
    (E → ℝ) ≃ₗ[ℝ] (G.NonloopEdge → ℝ) × (Fin (Fintype.card G.LoopEdge) → ℝ) :=
  splitCoords G.loopIndex

@[simp] theorem splitLoops_fst (p : E → ℝ) :
    (G.splitLoops p).1 = G.restrictNonloops p := rfl

theorem splitLoops_mem_iff (p : E → ℝ) (b : V → ℝ) :
    G.splitLoops p ∈ G.withoutLoops.body (G.stripTotals b) ×ˢ unitCube (Fintype.card G.LoopEdge)
      ↔ p ∈ G.body b := by
  constructor
  · intro hp
    refine ⟨fun e => ?_, (G.total_eq_stripTotals_iff p b).mp hp.1.2⟩
    obtain ⟨e | i, rfl⟩ := G.loopIndex.surjective e
    · exact hp.1.1 e
    · exact hp.2 i
  · intro hp
    exact ⟨G.restrictNonloops_mem hp, fun i => hp.1 (G.loopIndex (.inr i))⟩

/-- The body in the split coordinates is precisely the Cartesian product. -/
theorem splitLoops_image (b : V → ℝ) :
    G.splitLoops '' G.body b =
      G.withoutLoops.body (G.stripTotals b) ×ˢ unitCube (Fintype.card G.LoopEdge) := by
  ext y
  obtain ⟨p, rfl⟩ := G.splitLoops.surjective y
  rw [G.splitLoops.injective.mem_set_image, G.splitLoops_mem_iff]

theorem mergeLoops_image (b : V → ℝ) :
    G.splitLoops.symm '' (G.withoutLoops.body (G.stripTotals b) ×ˢ
      unitCube (Fintype.card G.LoopEdge)) = G.body b := by
  rw [LinearEquiv.image_symm_eq_preimage]
  exact Set.ext fun p => G.splitLoops_mem_iff p b

/-- The loop contribution to the illumination number is exact, even for a point
or a network with no nonloop edges. -/
theorem illuminationNumber_split_loops {b : V → ℝ} (hne : (G.body b).Nonempty) :
    illuminationNumber (G.body b) =
      illuminationNumber (G.withoutLoops.body (G.stripTotals b)) * 2 ^ Fintype.card G.LoopEdge := by
  obtain ⟨p, hp⟩ := hne
  have h := G.withoutLoops.isConvexBody_body ⟨_, G.restrictNonloops_mem hp⟩
  rw [← G.mergeLoops_image b]
  exact (illuminationNumber_image_of_injOn G.splitLoops.symm.toLinearMap.toAffineMap
    G.splitLoops.symm.injective.injOn).trans (illuminationNumber_prod_unitCube h _)

theorem isParallelotope_of_withoutLoops {b : V → ℝ}
    (h : IsParallelotope (G.withoutLoops.body (G.stripTotals b))) :
    IsParallelotope (G.body b) := by
  rw [← G.mergeLoops_image b]
  exact (isParallelotope_image_of_injOn G.splitLoops.symm.toLinearMap.toAffineMap
    G.splitLoops.symm.injective.injOn).2 (isParallelotope_prod h (isParallelotope_unitCube _))

/-- Every reduced point lifts, with any choice of the free shares. -/
theorem lift_withoutLoops {b : V → ℝ} {q : G.NonloopEdge → ℝ}
    (hq : q ∈ G.withoutLoops.body (G.stripTotals b))
    {z : Fin (Fintype.card G.LoopEdge) → ℝ} (hz : z ∈ unitCube (Fintype.card G.LoopEdge)) :
    G.splitLoops.symm (q, z) ∈ G.body b := by
  rw [← G.splitLoops_mem_iff, G.splitLoops.apply_symm_apply]
  exact ⟨hq, hz⟩

theorem exists_restrictNonloops {b : V → ℝ} {q : G.NonloopEdge → ℝ}
    (hq : q ∈ G.withoutLoops.body (G.stripTotals b)) :
    ∃ p ∈ G.body b, G.restrictNonloops p = q := by
  refine ⟨_, G.lift_withoutLoops hq (cornerVec_mem_unitCube fun _ => false), ?_⟩
  rw [← splitLoops_fst, G.splitLoops.apply_symm_apply]

/-- Choosing endpoints for the free shares lifts a reduced vertex to a vertex. -/
theorem lift_vertex_withoutLoops {b : V → ℝ} {q : G.NonloopEdge → ℝ}
    (hq : IsVertex (G.withoutLoops.body (G.stripTotals b)) q)
    (z : Fin (Fintype.card G.LoopEdge) → Bool) :
    IsVertex (G.body b) (G.splitLoops.symm (q, cornerVec z)) := by
  have hz : cornerVec z ∈ Set.extremePoints ℝ (unitCube (Fintype.card G.LoopEdge)) := by
    rw [unitCube_eq_pi, extremePoints_pi]
    intro i _
    rw [Set.extremePoints_Icc zero_le_one]
    cases he : z i <;> simp [cornerVec, he]
  unfold IsVertex
  rw [← G.mergeLoops_image b, ← image_extremePoints]
  exact Set.mem_image_of_mem _ (by rw [extremePoints_prod]; exact ⟨hq, hz⟩)

theorem exists_vertex_restrictNonloops {b : V → ℝ} {q : G.NonloopEdge → ℝ}
    (hq : IsVertex (G.withoutLoops.body (G.stripTotals b)) q) :
    ∃ p, IsVertex (G.body b) p ∧ G.restrictNonloops p = q := by
  refine ⟨_, G.lift_vertex_withoutLoops hq (fun _ => false), ?_⟩
  rw [← splitLoops_fst, G.splitLoops.apply_symm_apply]

/-- Transfer a two-demand cover of the whole body through the projection. -/
theorem two_demands_withoutLoops {b : V → ℝ} {c d : V → ℕ}
    (h : ∀ p ∈ G.body b, G.Realizes c p ∨ G.Realizes d p) :
    ∀ q ∈ G.withoutLoops.body (G.stripTotals b),
      G.withoutLoops.Realizes (G.stripDemand c) q ∨
      G.withoutLoops.Realizes (G.stripDemand d) q := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := G.exists_restrictNonloops hq
  exact (h p hp).imp Realizes.withoutLoops Realizes.withoutLoops

/-- The vertex-only hypothesis of Proposition 4.3 also descends. -/
theorem two_vertex_demands_withoutLoops {b : V → ℝ} {c d : V → ℕ}
    (h : ∀ p, IsVertex (G.body b) p → G.Realizes c p ∨ G.Realizes d p) :
    ∀ q, IsVertex (G.withoutLoops.body (G.stripTotals b)) q →
      G.withoutLoops.Realizes (G.stripDemand c) q ∨
      G.withoutLoops.Realizes (G.stripDemand d) q := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := G.exists_vertex_restrictNonloops hq
  exact (h p hp).imp Realizes.withoutLoops Realizes.withoutLoops

variable [Fintype V]

theorem Valid.isConvexBody {H : Net V E} {b : V → ℝ} (h : H.Valid b) :
    IsConvexBody (H.body b) := by
  classical
  exact H.isConvexBody_body (H.valid_nonempty h)

theorem dim_split_loops {b : V → ℝ} (h : G.withoutLoops.Valid b) :
    G.dim = G.withoutLoops.dim + Fintype.card G.LoopEdge := by
  have hd := h.one_le_dim
  unfold dim at hd ⊢
  rw [G.card_edges_split]
  omega

theorem affineDim_body_with_loops {b : V → ℝ} (hn : 2 ≤ Fintype.card V)
    (hcon : G.Connected) (hfr : FullRange (G.body b)) :
    affineDim (G.body b) = G.dim := by
  have h := G.withoutLoops_valid b hn hcon hfr
  have hdim := affineDim_image_of_injOn (K := G.body b) G.splitLoops.toLinearMap.toAffineMap
    G.splitLoops.injective.injOn
  change affineDim (G.splitLoops '' G.body b) = _ at hdim
  rw [← hdim, G.splitLoops_image, affineDim_prod h.isConvexBody.2.2
    (isConvexBody_unitCube _).2.2, h.affineDim_body, affineDim_unitCube, G.dim_split_loops h]

/-- Reattach all the segment factors in one step. -/
theorem hadwiger_of_withoutLoops {b : V → ℝ}
    (h : G.withoutLoops.Valid (G.stripTotals b))
    (hr : Hadwiger (G.withoutLoops.body (G.stripTotals b)) G.withoutLoops.dim) :
    Hadwiger (G.body b) G.dim := by
  rw [← G.mergeLoops_image b, G.dim_split_loops h]
  exact hr.prod_cube_image h.isConvexBody h.affineDim_body _
    G.splitLoops.symm.toLinearMap.toAffineMap G.splitLoops.symm.injective.injOn

/-- General loop reduction, with explicit reduced network and totals.
Connectedness and two vertices already imply the existence of a nonloop edge. -/
theorem reduce_loops (b : V → ℝ) (hn : 2 ≤ Fintype.card V)
    (hcon : G.Connected) (hfr : FullRange (G.body b)) :
    G.withoutLoops.Valid (G.stripTotals b) ∧
    (Hadwiger (G.withoutLoops.body (G.stripTotals b)) G.withoutLoops.dim →
      Hadwiger (G.body b) G.dim) := by
  have h := G.withoutLoops_valid b hn hcon hfr
  exact ⟨h, G.hadwiger_of_withoutLoops h⟩

/-- Terminal case of contraction. On one vertex all shares are independent.
Nonemptiness covers the edgeless case, where full range would be vacuous. -/
theorem hadwiger_one_vertex {b : V → ℝ} (hn : Fintype.card V = 1)
    (hne : (G.body b).Nonempty) : Hadwiger (G.body b) G.dim := by
  obtain ⟨p, hp⟩ := hne
  have ht (x : E → ℝ) : G.total x = b := by
    rw [← hp.2]
    funext v
    refine Finset.sum_congr rfl fun e _ => ?_
    have hs := Fintype.card_le_one_iff.mp hn.le
    simp [share, hs (G.left e) v, hs (G.right e) v]
  let e := LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin E)
  have hi : e '' unitCube (Fintype.card E) = G.body b := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨fun i => hx (Fintype.equivFin E i), ht _⟩
    · intro x hx
      exact ⟨e.symm x, fun i => hx.1 ((Fintype.equivFin E).symm i), e.apply_symm_apply _⟩
  have hd : G.dim = Fintype.card E := by simp [dim, hn]
  rw [Hadwiger, ← hi, hd]
  have heq : illuminationNumber (e '' unitCube (Fintype.card E)) = 2 ^ Fintype.card E :=
    (illuminationNumber_image_of_injOn e.toLinearMap.toAffineMap e.injective.injOn).trans
      (illuminationNumber_unitCube _)
  exact ⟨heq.le, fun _ => (isParallelotope_image_of_injOn e.toLinearMap.toAffineMap
    e.injective.injOn).2 (isParallelotope_unitCube _), fun _ => heq⟩

variable [DecidableEq E]

/-- Proposition 3.1, allowing arbitrarily many loops. -/
theorem four_with_loops (b : V → ℝ) (hn : 2 ≤ Fintype.card V)
    (hm : 1 ≤ Fintype.card E) (hcon : G.Connected) (hfr : FullRange (G.body b))
    (hv : Fintype.card V ≤ 4) : Hadwiger (G.body b) G.dim := by
  by_cases hl : G.Loopless
  · exact Valid.four (G := G) (b := b) ⟨hn, hm, hl, hcon, hfr⟩ hv
  obtain ⟨h, lift⟩ := G.reduce_loops b hn hcon hfr
  exact lift (h.four hv)

end Net
end Networks
