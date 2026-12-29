-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.FacetsStatement
public import Networks.Minor
public import SlabsIllumination.PolytopeFacets
public import SlabsIllumination.TwoHeights
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Dual

/-! # Corollary 1.3. Illumination from normalized facet heights -/

@[expose] public section

noncomputable section
namespace Networks

open SlabsIllumination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- The coefficient set is already a subspace. Taking its span introduces
no new relations. -/
theorem mem_heightRelations (K : Set E) (h : Fin m → (E →ᵃ[ℝ] ℝ)) (c : Fin m → ℝ) :
    c ∈ heightRelations K h ↔ ∃ b : ℝ, ∀ x ∈ K, ∑ j, c j * h j x = b := by
  refine ⟨fun hc => ?_, fun hc => Submodule.subset_span hc⟩
  induction hc using Submodule.span_induction with
  | mem _ hmem => exact hmem
  | zero => exact ⟨0,by simp⟩
  | add a d _ _ ha hd =>
    obtain ⟨b,hb⟩ := ha
    obtain ⟨b',hb'⟩ := hd
    refine ⟨b+b',fun x hx => ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hb x hx, hb' x hx]
  | smul a d _ hd =>
    obtain ⟨b,hb⟩ := hd
    refine ⟨a*b,fun x hx => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb x hx]

/-- Relations on a nonempty set correspond under the dot product to functionals
vanishing on the direction space of its height image. -/
theorem heightRelations_eq_comap {K : Set E} (hne : K.Nonempty)
    (h : Fin m → (E →ᵃ[ℝ] ℝ)) :
    heightRelations K h =
      (vectorSpan ℝ (AffineMap.pi h '' K)).dualAnnihilator.comap
        (dotProductEquiv ℝ (Fin m)).toLinearMap := by
  apply Submodule.ext
  intro c
  rw [mem_heightRelations, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  let φ := (dotProductEquiv ℝ (Fin m) c).toAffineMap
  constructor
  · rintro ⟨b, hb⟩
    apply affineMap_linear_eq_zero_of_const_on (φ := φ) (c := b)
    rintro _ ⟨x, hx, rfl⟩
    exact hb x hx
  · intro hc
    obtain ⟨b, hb⟩ := affineMap_const_on_of_linear_eq_zero (φ := φ)
      (hne.image (AffineMap.pi h)) hc
    exact ⟨b, fun x hx => hb _ ⟨x, hx, rfl⟩⟩

/-- The number of independent affine relations is the codimension of the image. -/
theorem affineDim_add_finrank_heightRelations {K : Set E} (hne : K.Nonempty)
    (h : Fin m → (E →ᵃ[ℝ] ℝ)) :
    affineDim (AffineMap.pi h '' K) + Module.finrank ℝ (heightRelations K h) = m := by
  rw [heightRelations_eq_comap hne h,
    ((dotProductEquiv ℝ (Fin m)).ofSubmodule' _).finrank_eq, affineDim,
    Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi, Fintype.card_fin]

variable [FiniteDimensional ℝ E]

/-- The complete height map embeds the affine hull, by the common kernel lemma. -/
theorem directionHeights_injOn {K : Set E} (hK : IsPolytope K) (hd : 1 ≤ affineDim K)
    (W : Fin m → Submodule ℝ E) (hW : facetDirections K ⊆ Set.range W)
    (h : Fin m → (E →ᵃ[ℝ] ℝ)) (hh : ∀ i, IsDirectionHeight K (W i) (h i)) :
    Set.InjOn (AffineMap.pi h) (affineSpan ℝ K) := by
  intro x hx y hy he
  apply sub_eq_zero.mp
  apply directionHeights_common_ker_eq_bot hK hd W hW h hh
    (sub_mem_vectorSpan_of_mem_affineSpan hx hy)
  intro j
  have hj : h j x = h j y := congrFun he j
  simpa only [vsub_eq_sub, hj, sub_self] using (h j).linear_apply_vsub x y

/-- The image lies in the section imposed by any rows of relations. When
the dimensions agree, the section is in the affine hull of the image.
The normalized bounds there cut out exactly the polytope. -/
private theorem heightImage_eq_of_subset {K : Set E} (hK : IsPolytope K)
    (hd : 1 ≤ affineDim K) (W : Fin m → Submodule ℝ E) (hW : facetDirections K ⊆ Set.range W)
    (h : Fin m → (E →ᵃ[ℝ] ℝ)) (hh : ∀ i, IsDirectionHeight K (W i) (h i))
    {S : Set (Fin m → ℝ)} (hsub : AffineMap.pi h '' K ⊆ S) (hcube : S ⊆ unitCube m)
    (hdim : affineDim (AffineMap.pi h '' K) = affineDim S) :
    AffineMap.pi h '' K = S := by
  have hspan : affineSpan ℝ (AffineMap.pi h '' K) = affineSpan ℝ S := by
    apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _
      (((nonempty_of_one_le_affineDim hd).image (AffineMap.pi h)).affineSpan ℝ)
      (affineSpan_mono ℝ hsub)
    rw [direction_affineSpan, direction_affineSpan]
    exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hsub) hdim
  refine Set.Subset.antisymm hsub ?_
  intro y hy
  have hy' := subset_affineSpan ℝ S hy
  rw [← hspan, ← AffineSubspace.map_span, AffineSubspace.coe_map] at hy'
  obtain ⟨x, hx, rfl⟩ := hy'
  refine ⟨x, ?_, rfl⟩
  rw [polytope_eq_inter_directionHeights hK hd W hW h hh]
  exact ⟨hx, hcube hy⟩

/-- Corollary 1.3. The normalized heights have three independent relations.
A basis with equal nonzero maximal minor moduli gives the illumination bound
and its equality case. -/
theorem Net.facets_result (K : Set E) (d : ℕ) (W : Fin (d + 3) → Submodule ℝ E)
    (h : Fin (d + 3) → (E →ᵃ[ℝ] ℝ)) : Net.FacetsClaim K d W h := by
  intro hK hd hdim _hWinj hrange hh
  have hpos : 1 ≤ affineDim K := hdim.symm ▸ hd
  have hne := nonempty_of_one_le_affineDim hpos
  have hW := hrange.ge
  have hinj := directionHeights_injOn hK hpos W hW h hh
  have himdim := (affineDim_image_of_injOn (AffineMap.pi h) hinj).trans hdim
  constructor
  · have hcodim := affineDim_add_finrank_heightRelations hne h
    rw [himdim] at hcodim
    exact Nat.add_left_cancel hcodim
  intro A hli hrows hminor
  choose a ha using fun i => (mem_heightRelations K h (A i)).mp (hrows i)
  let S := {y | (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec y = a}
  have hsub : AffineMap.pi h '' K ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun j => ?_, funext fun i => ha i x hx⟩
    rw [← (hh j).1]
    exact ⟨x, hx, rfl⟩
  have hfull : FullRange S := by
    intro j
    have hends (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃ y ∈ S, y j = t := by
      rw [← (hh j).1] at ht
      obtain ⟨x, hx, rfl⟩ := ht
      exact ⟨_, hsub ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨hends 0 (Set.left_mem_Icc.mpr zero_le_one),
      hends 1 (Set.right_mem_Icc.mpr zero_le_one)⟩
  obtain ⟨_, hsdim, hbound⟩ := Net.minor_bound A a (by omega) le_rfl hli hminor hfull
  rw [Nat.add_sub_cancel] at hsdim hbound
  have heq : AffineMap.pi h '' K = S :=
    heightImage_eq_of_subset hK hpos W hW h hh hsub (fun _ hy => hy.1) (himdim.trans hsdim.symm)
  change Hadwiger S d at hbound
  rw [← heq, Hadwiger, illuminationNumber_image_of_injOn _ hinj,
    isParallelotope_image_of_injOn _ hinj] at hbound
  exact hbound

end Networks
