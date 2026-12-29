-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchDefs
public import Networks.BitExist
public import Networks.ParityInject
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Card

/-! # The rank estimate for the matching path bits -/

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

namespace Net

variable {V E I : Type} [DecidableEq V]
variable {G : Net V E} {M : Net V I} {S : Finset V}

section Folding

variable [Fintype I]

theorem Matching.left_injective (hm : M.Matching S) :
    Function.Injective M.left := by
  intro i j hij
  have hp : M.ports (i, true) = M.ports (j, true) := by
    simpa [ports] using hij
  exact congrArg Prod.fst (hm.1 hp)

theorem Matching.right_ne_left (hm : M.Matching S) (i j : I) :
    M.right i ≠ M.left j := by
  intro hij
  have hp : M.ports (i, false) = M.ports (j, true) := by
    simpa [ports] using hij
  have h : false = true := congrArg Prod.snd (hm.1 hp)
  cases h

theorem Matching.foldVertex_left (hm : M.Matching S) (i : I) :
    M.foldVertex (M.left i) = M.left i := by
  classical
  have hn : ¬ ∃ j, M.right j = M.left i := by
    rintro ⟨j, hj⟩
    exact hm.right_ne_left j i hj
  unfold foldVertex
  rw [dif_neg hn]

theorem Matching.foldVertex_left_injective (hm : M.Matching S) :
    Function.Injective (M.foldVertex ∘ M.left) := by
  intro i j hij
  change M.foldVertex (M.left i) = M.foldVertex (M.left j) at hij
  rw [hm.foldVertex_left i, hm.foldVertex_left j] at hij
  exact hm.left_injective hij

private theorem foldVertex_cases (M : Net V I) (v : V) :
    M.foldVertex v = v ∨
      ∃ i, M.right i = v ∧ M.left i = M.foldVertex v := by
  classical
  by_cases h : ∃ i, M.right i = v
  · right
    refine ⟨h.choose, h.choose_spec, ?_⟩
    unfold foldVertex
    rw [dif_pos h]
  · left
    unfold foldVertex
    rw [dif_neg h]

/-- Two distinct vertices coincide after folding exactly when they are paired. -/
theorem Matching.foldVertex_eq_iff_paired (hm : M.Matching S)
    {u v : V} (hne : u ≠ v) :
    M.foldVertex u = M.foldVertex v ↔ M.Paired u v := by
  constructor
  · intro h
    rcases foldVertex_cases M u with hu | ⟨i, hri, hli⟩
    · rcases foldVertex_cases M v with hv | ⟨j, hrj, hlj⟩
      · exact (hne (hu.symm.trans (h.trans hv))).elim
      · exact ⟨j, Or.inl ⟨hlj.trans (h.symm.trans hu), hrj⟩⟩
    · rcases foldVertex_cases M v with hv | ⟨j, hrj, hlj⟩
      · exact ⟨i, Or.inr ⟨hli.trans (h.trans hv), hri⟩⟩
      · have hij := hm.left_injective (hli.trans (h.trans hlj.symm))
        exact (hne (hri.symm.trans ((congrArg M.right hij).trans hrj))).elim
  · rintro ⟨i, hi | hi⟩
    · rw [← hi.1, ← hi.2, hm.foldVertex_left, hm.foldVertex_right]
    · rw [← hi.1, ← hi.2, hm.foldVertex_left, hm.foldVertex_right]

/-- The row at a matching left endpoint reads its own matching bit. -/
theorem Matching.incidence_left (hm : M.Matching S) (x : I → F₂) (i : I) :
    M.incidence x (M.left i) = x i := by
  rw [incidence, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    Finset.sum_eq_single_of_mem i (mem_univ i)]
  · simp [incidenceMatrix, hm.right_ne_left i i]
  · intro j _ hji
    have hl : M.left j ≠ M.left i :=
      fun h => hji (hm.left_injective h)
    simp [incidenceMatrix, hl, hm.right_ne_left j i]

end Folding

section Endpoints

private def edgeEnds (G : Net V E) (U : Finset E) : Finset V :=
  U.image G.left ∪ U.image G.right

private theorem mem_edgeEnds {U : Finset E} {v : V} :
    v ∈ edgeEnds G U ↔ ∃ e ∈ U, G.left e = v ∨ G.right e = v := by
  simp only [edgeEnds, mem_union, mem_image, and_or_left, exists_or]

private theorem card_edgeEnds_le (G : Net V E) (U : Finset E) :
    (edgeEnds G U).card ≤ 2 * U.card := by
  unfold edgeEnds
  calc
    _ ≤ (U.image G.left).card + (U.image G.right).card :=
      card_union_le _ _
    _ ≤ U.card + U.card := Nat.add_le_add card_image_le card_image_le
    _ = 2 * U.card := (two_mul U.card).symm

private theorem endpoint_of_entry_ne_zero {e : E} {v : V}
    (h : G.incidenceMatrix v e ≠ 0) :
    G.left e = v ∨ G.right e = v := by
  by_cases hl : G.left e = v
  · exact Or.inl hl
  right
  by_contra hr
  exact h (by simp [incidenceMatrix, hl, hr])

private theorem nonloop_entry_ne_zero {e : E} {v : V}
    (hne : G.left e ≠ G.right e)
    (hv : G.left e = v ∨ G.right e = v) :
    G.incidenceMatrix v e ≠ 0 := by
  rcases hv with rfl | rfl
  · simp [incidenceMatrix, Ne.symm hne]
  · simp [incidenceMatrix, hne]

/-- A free coordinate can be turned on while all other free coordinates vanish. -/
private theorem free_vector {α : Type} [DecidableEq α]
    {W : Submodule F₂ (α → F₂)} {T : Finset α}
    (hs : Function.Surjective (fun x : W => fun e : ↥T => x.val e.val))
    {e : α} (he : e ∈ T) :
    ∃ x ∈ W, x e ≠ 0 ∧ ∀ f ∈ T, f ≠ e → x f = 0 := by
  obtain ⟨x, hx⟩ := hs (fun f : ↥T => if f.val = e then 1 else 0)
  have h (f : α) (hf : f ∈ T) :
      x.val f = if f = e then 1 else 0 :=
    congrFun hx (⟨f, hf⟩ : ↥T)
  refine ⟨x.val, x.property, ?_, ?_⟩
  · rw [h e he, if_pos rfl]
    exact one_ne_zero
  · intro f hf hne
    rw [h f hf, if_neg hne]

variable [Fintype E]

/-- At a nonzero incidence entry of an even vector, some other edge in
the support must meet the same vertex. -/
private theorem mem_edgeEnds_of_even {x : E → F₂} {B : Finset E}
    {e : E} {v : V} (heven : G.incidence x = 0) (he : x e ≠ 0)
    (hrest : ∀ f, f ≠ e → x f ≠ 0 → f ∈ B)
    (hv : G.incidenceMatrix v e ≠ 0) :
    v ∈ edgeEnds G B := by
  by_contra h
  have hother (f : E) (_ : f ∈ (univ : Finset E)) (hne : f ≠ e) :
      G.incidenceMatrix v f * x f = 0 := by
    by_contra hf
    apply h
    exact mem_edgeEnds.mpr
      ⟨f, hrest f hne (right_ne_zero_of_mul hf),
        endpoint_of_entry_ne_zero (left_ne_zero_of_mul hf)⟩
  have hzero : G.incidence x v = 0 := congrFun heven v
  rw [incidence, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum,
    Finset.sum_eq_single_of_mem e (mem_univ e) hother] at hzero
  exact mul_ne_zero hv he hzero

variable [DecidableEq E]

/-- Outside a set of free coordinates, the remaining edges cover every
nonloop endpoint. Each loop needs at most one additional vertex. -/
private theorem edgeEnds_covered {U L T : Finset E}
    {W : Submodule F₂ (E → F₂)}
    (hL : ∀ e, G.left e = G.right e → e ∈ L)
    (heven : ∀ x ∈ W, G.incidence x = 0)
    (hsupp : ∀ x ∈ W, ∀ e, x e ≠ 0 → e ∈ U)
    (ht : Function.Surjective (fun x : W => fun e : ↥T => x.val e.val)) :
    edgeEnds G U ⊆ edgeEnds G (U \ T) ∪ L.image G.left := by
  intro v hv
  obtain ⟨e, he, hev⟩ := mem_edgeEnds.mp hv
  by_cases hl : G.left e = G.right e
  · have hleft : G.left e = v := hev.elim (fun h => h) (fun h => hl.trans h)
    exact mem_union_right _ (mem_image.mpr ⟨e, hL e hl, hleft⟩)
  apply mem_union_left
  by_cases het : e ∈ T
  · obtain ⟨x, hx, hxe, hxT⟩ := free_vector ht het
    refine mem_edgeEnds_of_even (heven x hx) hxe ?_
      (nonloop_entry_ne_zero hl hev)
    intro f hfe hxf
    exact mem_sdiff.mpr
      ⟨hsupp x hx f hxf, fun hft => hxf (hxT f hft hfe)⟩
  · exact mem_edgeEnds.mpr ⟨e, mem_sdiff.mpr ⟨he, het⟩, hev⟩

/-- The endpoint bound for an even subspace supported on `U`.
The complement of its free coordinates has size `U.card - finrank W`. -/
private theorem card_edgeEnds_add_twice_finrank_le
    (G : Net V E) (U L : Finset E) (W : Submodule F₂ (E → F₂))
    (hL : ∀ e, G.left e = G.right e → e ∈ L)
    (heven : ∀ x ∈ W, G.incidence x = 0)
    (hsupp : ∀ x ∈ W, ∀ e, x e ≠ 0 → e ∈ U) :
    (edgeEnds G U).card + 2 * Module.finrank F₂ W ≤
      2 * U.card + L.card := by
  obtain ⟨T, hcard, hbij⟩ := exists_bijective_restriction W
  have hsub : T ⊆ U := by
    intro e he
    obtain ⟨x, hx, hxe, _⟩ := free_vector hbij.2 he
    exact hsupp x hx e hxe
  have hcover := edgeEnds_covered hL heven hsupp hbij.2
  have hbound := (card_le_card hcover).trans (card_union_le _ _)
  have hends := card_edgeEnds_le G (U \ T)
  have himage : (L.image G.left).card ≤ L.card := card_image_le
  have hsize := card_sdiff_add_card_eq_card hsub
  omega

end Endpoints

section PathRank

variable [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
variable {D : (I → F₂) →ₗ[F₂] (E → F₂)}

private theorem coord_kernel_support {R : Finset E} {x : I → F₂} {e : E}
    (hx : x ∈ LinearMap.ker ((Coord R).comp D)) (he : D x e ≠ 0) :
    e ∈ Rᶜ := by
  apply mem_compl.mpr
  intro her
  have h := congrFun (LinearMap.mem_ker.mp hx) (⟨e, her⟩ : ↥R)
  exact he h

/-- A nonzero matching bit forces an incident edge at its left endpoint. -/
private theorem exists_incident_edge (hm : M.Matching S)
    (hd : G.PathBits M D) {x : I → F₂} {i : I} (hxi : x i ≠ 0) :
    ∃ e, D x e ≠ 0 ∧ (G.left e = M.left i ∨ G.right e = M.left i) := by
  have h : G.incidence (D x) (M.left i) ≠ 0 := by
    rw [hd.1 x, hm.incidence_left x i]
    exact hxi
  rw [incidence, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum] at h
  obtain ⟨e, _, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨e, right_ne_zero_of_mul he,
    endpoint_of_entry_ne_zero (left_ne_zero_of_mul he)⟩

/-- Free matching coordinates inject into the folded endpoints of `Rᶜ`. -/
private theorem ker_finrank_le_folded_ends (hm : M.Matching S)
    (hd : G.PathBits M D) (R : Finset E) :
    Module.finrank F₂ (LinearMap.ker ((Coord R).comp D)) ≤
      (edgeEnds (G.folded M) Rᶜ).card := by
  obtain ⟨T, hcard, hbij⟩ :=
    exists_bijective_restriction (LinearMap.ker ((Coord R).comp D))
  have hsub :
      T.image (M.foldVertex ∘ M.left) ⊆ edgeEnds (G.folded M) Rᶜ := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨x, hx, hxi, _⟩ := free_vector hbij.2 hi
    obtain ⟨e, he, hev⟩ := exists_incident_edge hm hd hxi
    refine mem_edgeEnds.mpr ⟨e, coord_kernel_support hx he, ?_⟩
    rcases hev with hl | hr
    · exact Or.inl (congrArg M.foldVertex hl)
    · exact Or.inr (congrArg M.foldVertex hr)
  have h := card_le_card hsub
  rw [card_image_of_injective T hm.foldVertex_left_injective, hcard] at h
  exact h

/-- The image of the coordinate kernel under `D` is an even subspace
of the folded network supported on the complementary edges. -/
private theorem folded_ends_add_twice_ker_finrank_le
    (hG : G.Loopless) (hm : M.Matching S) (hd : G.PathBits M D)
    (R : Finset E) :
    (edgeEnds (G.folded M) Rᶜ).card +
        2 * Module.finrank F₂ (LinearMap.ker ((Coord R).comp D)) ≤
      2 * (Rᶜ).card + G.loopCount M univ := by
  classical
  let W := LinearMap.ker ((Coord R).comp D)
  let L : Finset E := univ.filter fun e => M.Paired (G.left e) (G.right e)
  have hL : ∀ e, (G.folded M).left e = (G.folded M).right e → e ∈ L := by
    intro e he
    exact mem_filter.mpr
      ⟨mem_univ e, (hm.foldVertex_eq_iff_paired (hG e)).mp he⟩
  have heven : ∀ y ∈ W.map D, (G.folded M).incidence y = 0 := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Submodule.mem_map.mp hy
    apply LinearMap.mem_ker.mp
    rw [← hd.2.2]
    exact LinearMap.mem_range_self D x
  have hsupp : ∀ y ∈ W.map D, ∀ e, y e ≠ 0 → e ∈ Rᶜ := by
    intro y hy e he
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact coord_kernel_support hx he
  have h := card_edgeEnds_add_twice_finrank_le
    (G.folded M) Rᶜ L (W.map D) hL heven hsupp
  have hdim : Module.finrank F₂ (W.map D) = Module.finrank F₂ W :=
    (Submodule.equivMapOfInjective D hd.2.1 W).finrank_eq.symm
  rw [hdim] at h
  exact h

/-- The rank estimate follows from the path-bit identities alone. -/
theorem PathBits.rank_estimate (hd : G.PathBits M D)
    (hG : G.Loopless) (hm : M.Matching S) (R : Finset E) :
    3 * Module.finrank F₂ (LinearMap.ker ((Coord R).comp D)) ≤
      2 * (Rᶜ).card + G.loopCount M univ := by
  have h₁ := ker_finrank_le_folded_ends hm hd R
  have h₂ := folded_ends_add_twice_ker_finrank_le hG hm hd R
  omega

/-- The matching path-bit rank estimate for a tree. -/
theorem pathBits_rank_estimate [Fintype V] [Nonempty V]
    (G : Net V E) (_hT : G.Tree univ) (hG : G.Loopless)
    (hm : M.Matching S) (hd : G.PathBits M D) (R : Finset E) :
    3 * Module.finrank (ZMod 2) (LinearMap.ker ((Net.Coord R).comp D)) ≤
      2 * (Rᶜ).card + G.loopCount M univ :=
  hd.rank_estimate hG hm R

end PathRank

end Net
end Networks
