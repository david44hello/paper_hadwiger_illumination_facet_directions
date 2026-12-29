-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import SlabsIllumination.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Illumination of products and extensions by free coordinates -/

@[expose] public section

noncomputable section
namespace Networks

open Finset SlabsIllumination

section Product

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {K : Set A} {L : Set B}

/-- A minimum list works at every point. At an interior point we reuse a direction that
illuminates some boundary point, hence belongs to the direction space of the hull. -/
theorem exists_illuminates_all (hK : IsConvexBody K) :
    ∃ U : Finset A, U.Nonempty ∧ U.card ≤ illuminationNumber K ∧
      ∀ x ∈ K, ∃ u ∈ U, IlluminatesBy K u x := by
  classical
  by_cases hf : (intrinsicFrontier ℝ K).Nonempty
  · have hn : {n : ℕ | ∃ U : Finset A, U.card ≤ n ∧ Illuminates K (U : Set A)}.Nonempty := by
      obtain ⟨U, hU⟩ := hK.exists_finset_illuminates
      exact ⟨U.card, U, le_rfl, hU⟩
    obtain ⟨U, hcard, hU⟩ := Nat.sInf_mem hn
    obtain ⟨z, hz⟩ := hf
    obtain ⟨v, hv, s, hs, hzv⟩ := hU z hz
    refine ⟨U, ⟨v, hv⟩, ?_, fun x hx => ?_⟩
    · simpa only [illuminationNumber, show (intrinsicFrontier ℝ K).Nonempty from ⟨z, hz⟩,
        ↓reduceIte] using hcard
    by_cases hi : x ∈ intrinsicInterior ℝ K
    · have hvs : (z + s • v) - z ∈ vectorSpan ℝ K :=
        vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hzv)
          (intrinsicFrontier_subset hK.isClosed hz)
      rw [add_sub_cancel_left, Submodule.smul_mem_iff _ hs.ne'] at hvs
      obtain ⟨δ, hδ, hd⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hi hvs
      exact ⟨v, hv, δ / 2, half_pos hδ, hd _ (by
        rw [abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ)⟩
    · exact hU x (by rw [intrinsicFrontier_eq_sdiff hK.isClosed]; exact ⟨hx, hi⟩)
  · refine ⟨{0}, singleton_nonempty _, by simp [illuminationNumber, hf], fun x hx => ?_⟩
    have hi : x ∈ intrinsicInterior ℝ K := by
      by_contra h
      exact hf ⟨x, by rw [intrinsicFrontier_eq_sdiff hK.isClosed]; exact ⟨hx, h⟩⟩
    exact ⟨0, mem_singleton_self _, 1, one_pos, by simpa using hi⟩

/-- Pair the two lists and use the smaller of the two positive step sizes. -/
theorem illuminationNumber_prod_le (hK : IsConvexBody K) (hL : IsConvexBody L) :
    illuminationNumber (K ×ˢ L) ≤ illuminationNumber K * illuminationNumber L := by
  obtain ⟨U, hu, hu', hU⟩ := exists_illuminates_all hK
  obtain ⟨W, hw, hw', hW⟩ := exists_illuminates_all hL
  refine le_trans (illuminationNumber_le_of_illuminates_body (V := U ×ˢ W) ?_
    (hu.product hw)) (by rw [card_product]; exact Nat.mul_le_mul hu' hw')
  rintro ⟨x, y⟩ hxy
  have h : (x, y) ∈ K ×ˢ L :=
    intrinsicFrontier_subset (hK.isClosed.prod hL.isClosed) hxy
  obtain ⟨u, hu, s, hs, hxs⟩ := hU x h.1
  obtain ⟨w, hw, t, ht, hyt⟩ := hW y h.2
  have hp := lt_min hs ht
  refine ⟨(u, w), mem_product.mpr ⟨hu, hw⟩, min s t, hp, ?_⟩
  rw [intrinsicInterior_prod_eq]
  exact ⟨illuminatesBy_mono hK.1 h.1 hs hxs hp (min_le_left ..),
    illuminatesBy_mono hL.1 h.2 ht hyt hp (min_le_right ..)⟩

/-- A product with a cube has the exact product illumination number. For each corner,
the lights pointing inward there must project to a full list for the first factor.
Distinct corners use disjoint lists. -/
theorem illuminationNumber_prod_unitCube (hK : IsConvexBody K) (k : ℕ) :
    illuminationNumber (K ×ˢ unitCube k) = illuminationNumber K * 2 ^ k := by
  classical
  have hC := isConvexBody_unitCube k
  refine le_antisymm (by
    rw [← illuminationNumber_unitCube]
    exact illuminationNumber_prod_le hK hC) ?_
  have hP : IsConvexBody (K ×ˢ unitCube k) :=
    ⟨hK.1.prod hC.1, hK.2.1.prod hC.2.1, hK.2.2.prod hC.2.2⟩
  obtain ⟨U, _, hcard, hU⟩ := exists_illuminates_all hP
  let W (v : Fin k → Bool) := U.filter fun u => IlluminatesBy (unitCube k) u.2 (cornerVec v)
  have hproj (v : Fin k → Bool) (x : A) (hx : x ∈ K) :
      ∃ w ∈ (W v).image Prod.fst, IlluminatesBy K w x := by
    obtain ⟨u, hu, s, hs, h⟩ := hU (x, cornerVec v) ⟨hx, cornerVec_mem_unitCube v⟩
    rw [intrinsicInterior_prod_eq] at h
    have hw : u ∈ W v := mem_filter.mpr ⟨hu, s, hs, h.2⟩
    exact ⟨_, mem_image_of_mem _ hw, s, hs, h.1⟩
  have hbound (v : Fin k → Bool) : illuminationNumber K ≤ (W v).card := by
    obtain ⟨x, hx⟩ := hK.2.2
    obtain ⟨w, hw, _⟩ := hproj v x hx
    exact (illuminationNumber_le_of_illuminates_body (V := (W v).image Prod.fst)
      (fun y hy => hproj v y (intrinsicFrontier_subset hK.isClosed hy)) ⟨w, hw⟩).trans
      card_image_le
  have hd : (↑(univ : Finset (Fin k → Bool)) : Set (Fin k → Bool)).PairwiseDisjoint W := by
    intro v _ v' _ hne
    exact disjoint_left.mpr fun _ hw hw' => not_illuminatesBy_both_of_areAntipodal
      (areAntipodal_unitCube_corners hne) (mem_filter.mp hw).2 (mem_filter.mp hw').2
  calc
    _ = ∑ _v : Fin k → Bool, illuminationNumber K := by
      simp [Nat.mul_comm]
    _ ≤ ∑ v, (W v).card := sum_le_sum fun v _ => hbound v
    _ = (univ.biUnion W).card := (card_biUnion hd).symm
    _ ≤ U.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)
    _ ≤ _ := hcard

theorem affineDim_prod (hK : K.Nonempty) (hL : L.Nonempty) :
    affineDim (K ×ˢ L) = affineDim K + affineDim L := by
  unfold affineDim
  rw [vectorSpan_prod_eq hK hL, (Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]

end Product

/-- Restrict coordinates to two complementary families. -/
def splitCoords {I J E : Type} (σ : I ⊕ J ≃ E) :
    (E → ℝ) ≃ₗ[ℝ] (I → ℝ) × (J → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ σ).trans (LinearEquiv.sumArrowLequivProdArrow I J ℝ ℝ)

theorem splitCoords_cube {m n : ℕ} :
    splitCoords (finSumFinEquiv (m := m) (n := n)) '' unitCube (m + n) =
      unitCube m ×ˢ unitCube n := by
  let e := splitCoords (finSumFinEquiv (m := m) (n := n))
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun i => hx (finSumFinEquiv (.inl i)), fun j => hx (finSumFinEquiv (.inr j))⟩
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply _⟩
    have h : e (e.symm y) ∈ unitCube m ×ˢ unitCube n := by rwa [e.apply_symm_apply]
    intro k
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
    · exact h.1 i
    · exact h.2 j

/-- Concatenating the affine parametrizations produces a parallelotope. -/
theorem isParallelotope_prod {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {K : Set A} {L : Set B} (hK : IsParallelotope K) (hL : IsParallelotope L) :
    IsParallelotope (K ×ˢ L) := by
  obtain ⟨f, hf, hfi⟩ := hK
  obtain ⟨g, hg, hgi⟩ := hL
  let e := splitCoords (finSumFinEquiv (m := affineDim K) (n := affineDim L))
  have h : IsParallelotope (unitCube (affineDim K) ×ˢ unitCube (affineDim L)) := by
    rw [← splitCoords_cube]
    exact (isParallelotope_image_of_injOn e.toLinearMap.toAffineMap e.injective.injOn).2
      (isParallelotope_unitCube _)
  have hinj : Function.Injective (f.prodMap g) := by
    intro x y hxy
    exact Prod.ext (hf (congrArg Prod.fst hxy)) (hg (congrArg Prod.snd hxy))
  have hp := (isParallelotope_image_of_injOn (f.prodMap g) hinj.injOn).2 h
  rwa [AffineMap.coe_prodMap, Set.prodMap_image_prod, hfi, hgi] at hp

section Hadwiger

variable {I J E : Type} [Fintype I] [Fintype J] [Fintype E]
  {K : Set (I → ℝ)} {L : Set (J → ℝ)} {d k : ℕ}

/-- Product bound, with the equality case, in any affine coordinates on the product hull. -/
theorem Hadwiger.prod_image (hK : Hadwiger K d) (hL : Hadwiger L k)
    (hc : IsConvexBody K) (hc' : IsConvexBody L)
    (hd : affineDim K = d) (hk : affineDim L = k)
    (f : (I → ℝ) × (J → ℝ) →ᵃ[ℝ] (E → ℝ))
    (hf : Set.InjOn f (affineSpan ℝ (K ×ˢ L))) :
    Hadwiger (f '' (K ×ˢ L)) (d + k) := by
  unfold Hadwiger
  rw [illuminationNumber_image_of_injOn f hf, isParallelotope_image_of_injOn f hf]
  have hb := illuminationNumber_prod_le hc hc'
  refine ⟨hb.trans (by rw [pow_add]; exact Nat.mul_le_mul hK.1 hL.1), ?_, ?_⟩
  · intro he
    rw [he, pow_add] at hb
    apply isParallelotope_prod
    · apply hK.2.mp
      apply hK.1.eq_or_lt.resolve_right
      intro hlt
      exact (not_lt_of_ge hb) ((Nat.mul_le_mul_left _ hL.1).trans_lt
        (Nat.mul_lt_mul_of_pos_right hlt (by positivity)))
    · apply hL.2.mp
      apply hL.1.eq_or_lt.resolve_right
      intro hlt
      exact (not_lt_of_ge hb) ((Nat.mul_le_mul_right _ hK.1).trans_lt
        (Nat.mul_lt_mul_of_pos_left hlt (by positivity)))
  · intro hp
    rw [illuminationNumber_of_isParallelotope hp, affineDim_prod hc.2.2 hc'.2.2, hd, hk]

/-- Version for coordinates which split a given section into two factors. -/
theorem Hadwiger.of_split (hK : Hadwiger K d) (hL : Hadwiger L k)
    (hc : IsConvexBody K) (hc' : IsConvexBody L)
    (hd : affineDim K = d) (hk : affineDim L = k)
    {M : Set (E → ℝ)} (e : (E → ℝ) ≃ₗ[ℝ] (I → ℝ) × (J → ℝ))
    (he : ∀ x, x ∈ M ↔ (e x).1 ∈ K ∧ (e x).2 ∈ L) : Hadwiger M (d + k) := by
  have heq : e.symm '' (K ×ˢ L) = M := by
    rw [LinearEquiv.image_symm_eq_preimage]
    exact Set.ext fun x => (he x).symm
  rw [← heq]
  exact hK.prod_image hL hc hc' hd hk e.symm.toLinearMap.toAffineMap e.symm.injective.injOn

/-- Adjoining any number of independent unit intervals, including zero, preserves (H). -/
theorem Hadwiger.prod_cube_image (hK : Hadwiger K d) (hc : IsConvexBody K)
    (hd : affineDim K = d) (k : ℕ)
    (f : (I → ℝ) × (Fin k → ℝ) →ᵃ[ℝ] (E → ℝ))
    (hf : Set.InjOn f (affineSpan ℝ (K ×ˢ unitCube k))) :
    Hadwiger (f '' (K ×ˢ unitCube k)) (d + k) := by
  have hL : Hadwiger (unitCube k) k := by
    rw [Hadwiger, illuminationNumber_unitCube]
    exact ⟨le_rfl, fun _ => isParallelotope_unitCube k, fun _ => rfl⟩
  exact hK.prod_image hL hc (isConvexBody_unitCube k) hd (affineDim_unitCube k) f hf

end Hadwiger

end Networks
