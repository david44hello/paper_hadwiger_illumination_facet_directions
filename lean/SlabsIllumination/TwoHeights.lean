-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.PolytopeFacets
public import SlabsIllumination.TwoHeightsCube

/-!
# Section 2: Max-Determinant Coordinates and Theorem 1.1

Combines `PolytopeFacets` (V-polytope ⇒ facet H-representation and direction heights)
with `TwoHeightsCube` (cube-coordinate lighting for two extra heights) to prove both:
- `theorem_1_1_stronger_proof`: the stronger `2^d - 1` open-orthant illumination theorem
  with prescribed neighbor signs in max-determinant height coordinates, and
- `theorem_1_1_proof`: Hadwiger's conjecture `I(K) ≤ 2^d` with equality iff `K` is a
  parallelotope for every real `d`-polytope (`d ≥ 1`) with at most `d + 2` facet directions.
-/

@[expose] public section

namespace SlabsIllumination

section MaxDetCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Boundedness of a polytope implies the linear parts of any complete family of direction heights
have trivial common kernel on `vectorSpan ℝ K`. -/
theorem directionHeights_common_ker_eq_bot {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K)
    {k : ℕ} (W : Fin k → Submodule ℝ E) (hW_range : facetDirections K ⊆ Set.range W)
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (hh : ∀ j, IsDirectionHeight K (W j) (h j))
    {v : E} (hv_span : v ∈ vectorSpan ℝ K) (hv_ker : ∀ j : Fin k, (h j).linear v = 0) :
    v = 0 := by
  have hK_eq := polytope_eq_inter_directionHeights hPoly hd W hW_range h hh
  obtain ⟨p, hpK⟩ := nonempty_of_one_le_affineDim hd
  have hp_span : p ∈ affineSpan ℝ K := subset_affineSpan ℝ K hpK
  have hline : ∀ t : ℝ, p + t • v ∈ K := by
    intro t
    rw [hK_eq]
    refine ⟨add_mem_affineSpan_of_mem_vectorSpan hp_span ((vectorSpan ℝ K).smul_mem t hv_span),
      fun j => ?_⟩
    have h1 := (h j).map_vadd p (t • v)
    simp only [vadd_eq_add, map_smul, hv_ker j, smul_zero, zero_add] at h1
    rw [add_comm, h1]
    rw [← (hh j).1]
    exact ⟨p, hpK, rfl⟩
  by_contra hv_ne
  obtain ⟨R, hR⟩ := hPoly.isCompact.isBounded.subset_closedBall p
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let t := (|R| + 1) / ‖v‖
  have ht_pos : 0 < t := by positivity
  have hle := mem_closedBall_iff_norm.mp (hR (hline t))
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)] at hle
  have hmul : t * ‖v‖ = |R| + 1 := div_mul_cancel₀ _ (ne_of_gt hv_pos)
  rw [hmul] at hle
  linarith [le_abs_self R]

/-- The row vectors `row j i = (h j).linear (B i)` span `Fin (affineDim K) → ℝ`,
so some `d`-tuple `τ : Fin d → Fin k` has nonzero determinant. -/
theorem exists_heightCoordMatrix_det_ne_zero {K : Set E} (hPoly : IsPolytope K)
    (hd : 1 ≤ affineDim K)
    {k : ℕ} (W : Fin k → Submodule ℝ E) (hW_range : facetDirections K ⊆ Set.range W)
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (hh : ∀ j, IsDirectionHeight K (W j) (h j))
    (B : Module.Basis (Fin (affineDim K)) ℝ (vectorSpan ℝ K)) :
    ∃ τ : Fin (affineDim K) → Fin k, (heightCoordMatrix K B h τ).det ≠ 0 := by
  let d := affineDim K
  let row : Fin k → (Fin d → ℝ) := fun j i => (h j).linear (B i)
  have hspan : Submodule.span ℝ (Set.range row) = ⊤ := by
    by_contra hne
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range row))
    have hC_ne : C ≠ ⊥ := by
      intro hbot
      have htop := hC.sup_eq_top
      rw [hbot, sup_bot_eq] at htop
      exact hne htop
    obtain ⟨c₀, hc₀C, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    let projC : (Fin d → ℝ) →ₗ[ℝ] C :=
      (LinearMap.snd ℝ (Submodule.span ℝ (Set.range row)) C).comp
        (Submodule.prodEquivOfIsCompl _ C hC).symm.toLinearMap
    let BC := Module.Basis.ofVectorSpace ℝ C
    have hproj_c₀ : projC c₀ = ⟨c₀, hc₀C⟩ := by
      have h1 : (Submodule.prodEquivOfIsCompl (Submodule.span ℝ (Set.range row)) C hC)
          (0, ⟨c₀, hc₀C⟩) = c₀ := zero_add c₀
      have h2 := congrArg (Submodule.prodEquivOfIsCompl (Submodule.span ℝ (Set.range row)) C hC).symm h1
      rw [LinearEquiv.symm_apply_apply] at h2
      change ((Submodule.prodEquivOfIsCompl (Submodule.span ℝ (Set.range row)) C hC).symm c₀).2 = ⟨c₀, hc₀C⟩
      rw [← h2]
    have hproj_span : ∀ x ∈ Submodule.span ℝ (Set.range row), projC x = 0 := by
      intro x hx
      have h1 : (Submodule.prodEquivOfIsCompl (Submodule.span ℝ (Set.range row)) C hC)
          (⟨x, hx⟩, 0) = x := add_zero x
      have h2 := congrArg (Submodule.prodEquivOfIsCompl (Submodule.span ℝ (Set.range row)) C hC).symm h1
      rw [LinearEquiv.symm_apply_apply] at h2
      change ((Submodule.prodEquivOfIsCompl (Submodule.span ℝ (Set.range row)) C hC).symm x).2 = 0
      rw [← h2]
    have hex_idx : ∃ α, BC.repr ⟨c₀, hc₀C⟩ α ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : (⟨c₀, hc₀C⟩ : C) = 0 := by
        apply BC.repr.injective
        ext α; simpa using hall α
      exact hc₀_ne (congrArg Subtype.val h0)
    obtain ⟨α, hα⟩ := hex_idx
    let ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ := ((Finsupp.lapply α).comp BC.repr.toLinearMap).comp projC
    let coeff : Fin d → ℝ := fun i => ℓ (Pi.single i 1)
    let v : E := ∑ i : Fin d, coeff i • (B i : E)
    have hv_span : v ∈ vectorSpan ℝ K :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (B i).2
    have hv_ker : ∀ j : Fin k, (h j).linear v = 0 := by
      intro j
      have hrow_eq : row j = ∑ i : Fin d, row j i • Pi.single i (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hℓ_row : ℓ (row j) = 0 := by
        change ((Finsupp.lapply α).comp BC.repr.toLinearMap) (projC (row j)) = 0
        rw [hproj_span (row j) (Submodule.subset_span ⟨j, rfl⟩), map_zero]
      have hsum_eq : (h j).linear v = ℓ (row j) := by
        calc (h j).linear v
            = ∑ i : Fin d, coeff i * row j i := by
                simp only [v, map_sum, map_smul, smul_eq_mul, row]
          _ = ∑ i : Fin d, row j i * ℓ (Pi.single i 1) := by
                refine Finset.sum_congr rfl fun i _ => by simp [coeff, mul_comm]
          _ = ℓ (∑ i : Fin d, row j i • Pi.single i (1 : ℝ)) := by
                rw [map_sum]; simp [map_smul, smul_eq_mul]
          _ = ℓ (row j) := by rw [← hrow_eq]
      rw [hsum_eq, hℓ_row]
    have hv0 : v = 0 := directionHeights_common_ker_eq_bot hPoly hd W hW_range h hh hv_span hv_ker
    have hcoeff0 : ∀ i : Fin d, coeff i = 0 := by
      have hv0' : (∑ i : Fin d, coeff i • B i : vectorSpan ℝ K) = 0 := by
        ext; simpa [v] using hv0
      intro i
      exact linearIndependent_iff'.mp B.linearIndependent Finset.univ coeff hv0' i (Finset.mem_univ i)
    have hℓ_c₀ : ℓ c₀ = 0 := by
      have hc₀_eq : c₀ = ∑ i : Fin d, c₀ i • Pi.single i (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hc₀_eq, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, show ℓ (Pi.single i 1) = 0 from hcoeff0 i, smul_zero]
    have hℓ_c₀_ne : ℓ c₀ ≠ 0 := by
      change (BC.repr (projC c₀)) α ≠ 0
      rw [hproj_c₀]
      exact hα
    exact hℓ_c₀_ne hℓ_c₀
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℝ (Set.range row)
  have hs_span_top : Submodule.span ℝ s = ⊤ := by rw [hs_span, hspan]
  let Bs : Module.Basis s ℝ (Fin d → ℝ) :=
    Module.Basis.mk hs_li (by rw [Subtype.range_coe, hs_span_top])
  have hfin_s : Finite s := by
    have : Set.Finite s := by
      have hr : (Set.range row).Finite := Set.finite_range row
      exact hr.subset hs_sub
    exact this.to_subtype
  letI : Fintype s := Fintype.ofFinite s
  have hcard_s : Fintype.card s = d := by
    have hfin := Module.finrank_eq_card_basis Bs
    rw [Module.finrank_fin_fun] at hfin
    exact hfin.symm
  let e_d : Fin d ≃ s := Fintype.equivOfCardEq (by simp [hcard_s])
  have hmem : ∀ i : Fin d, ∃ j : Fin k, row j = (e_d i : Fin d → ℝ) := fun i =>
    hs_sub (e_d i).2
  choose τ hτ using hmem
  refine ⟨τ, ?_⟩
  have hli : LinearIndependent ℝ (fun i : Fin d => heightCoordMatrix K B h τ i) := by
    have hEq : (fun i : Fin d => heightCoordMatrix K B h τ i) = fun i => (e_d i : Fin d → ℝ) := by
      ext i j; exact congrFun (hτ i) j
    rw [hEq]
    exact hs_li.comp e_d e_d.injective
  intro hdet0
  have hdetT : (Matrix.transpose (heightCoordMatrix K B h τ)).det = 0 := by
    rw [Matrix.det_transpose, hdet0]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hsum0 : ∑ i : Fin d, v i • heightCoordMatrix K B h τ i = 0 := by
    ext c
    have hc := congrFun hv_mul c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [mul_comm] using hc
  exact hv_ne (funext fun i => linearIndependent_iff'.mp hli Finset.univ v hsum0 i (Finset.mem_univ i))

private theorem det_updateRow_finset_sum {n : ℕ} {ι : Type*} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (s : Finset ι) (f : ι → Fin n → ℝ) :
    (M.updateRow i (∑ k ∈ s, f k)).det = ∑ k ∈ s, (M.updateRow i (f k)).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Matrix.det_eq_zero_of_row_eq_zero i (by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Matrix.det_updateRow_add, ih, Finset.sum_insert ha]

theorem maxDet_minor_bounds {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    {k : ℕ} (W : Fin k → Submodule ℝ E) (hW_range : facetDirections K ⊆ Set.range W)
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (hh : ∀ j, IsDirectionHeight K (W j) (h j))
    (B : Module.Basis (Fin (affineDim K)) ℝ (vectorSpan ℝ K))
    (σ : Fin (affineDim K) → Fin k)
    (hσ_max : ∀ τ : Fin (affineDim K) → Fin k,
      |(heightCoordMatrix K B h τ).det| ≤ |(heightCoordMatrix K B h σ).det|)
    (Ψ : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E)
    (hΨ_mem : ∀ y, Ψ y ∈ affineSpan ℝ K)
    (hΨ_right : ∀ (y : Fin (affineDim K) → ℝ) (i : Fin (affineDim K)),
      h (σ i) (Ψ y) = y i) :
    (heightCoordMatrix K B h σ).det ≠ 0 ∧
      Function.Injective σ ∧
      (∀ (j : Fin k) (i : Fin (affineDim K)),
        |((h j).comp Ψ).linear (Pi.single i 1)| ≤ 1) ∧
      (∀ (j₁ j₂ : Fin k) (i l : Fin (affineDim K)),
        |((h j₁).comp Ψ).linear (Pi.single i 1) * ((h j₂).comp Ψ).linear (Pi.single l 1) -
          ((h j₁).comp Ψ).linear (Pi.single l 1) * ((h j₂).comp Ψ).linear (Pi.single i 1)| ≤ 1) := by
  let d := affineDim K
  let A := heightCoordMatrix K B h σ
  have hdet_ne : A.det ≠ 0 := by
    obtain ⟨τ, hτ⟩ := exists_heightCoordMatrix_det_ne_zero hPoly hd W hW_range h hh B
    have hpos : 0 < |A.det| := lt_of_lt_of_le (abs_pos.mpr hτ) (hσ_max τ)
    exact abs_pos.mp hpos
  have hdet_pos : 0 < |A.det| := abs_pos.mpr hdet_ne
  have hσ_inj : Function.Injective σ := by
    intro i₁ i₂ hEq
    by_contra hne
    have hrow : A i₁ = A i₂ := by ext c; simp [A, heightCoordMatrix, hEq]
    exact hdet_ne (Matrix.det_zero_of_row_eq hne hrow)
  -- Key identity: Ψ.linear maps vector y to vectorSpan ℝ K, and for every x ∈ affineSpan ℝ K,
  -- Ψ (fun i => h (σ i) x) = x!
  have hΨ_lin_mem : ∀ y : Fin d → ℝ, Ψ.linear y ∈ vectorSpan ℝ K := by
    intro y
    have h1 := Ψ.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at h1
    have h2 : Ψ.linear y = Ψ y - Ψ 0 := eq_sub_of_add_eq h1.symm
    rw [h2]
    exact sub_mem_vectorSpan_of_mem_affineSpan (hΨ_mem y) (hΨ_mem 0)
  have hΨ_lin_right : ∀ (y : Fin d → ℝ) (i : Fin d), (h (σ i)).linear (Ψ.linear y) = y i := by
    intro y i
    have h1 := ((h (σ i)).comp Ψ).map_vadd 0 y
    simp only [vadd_eq_add, add_zero, AffineMap.coe_comp, Function.comp_apply,
      AffineMap.comp_linear, LinearMap.coe_comp, hΨ_right, Pi.zero_apply] at h1
    exact h1.symm
  have hB_eq : ∀ c : Fin d, (B c : E) = Ψ.linear (fun r => A r c) := by
    intro c
    let w : vectorSpan ℝ K := B c - ⟨Ψ.linear (fun r => A r c), hΨ_lin_mem _⟩
    have hw_zero : ∀ i : Fin d, (h (σ i)).linear (w : E) = 0 := by
      intro i
      simp only [w, Submodule.coe_sub, map_sub, hΨ_lin_right, A, heightCoordMatrix]
      exact sub_self _
    let u : Fin d → ℝ := fun j => B.repr w j
    have hAu : A.mulVec u = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hw_sum : (w : E) = ∑ j : Fin d, u j • (B j : E) := by
        have hrepr := congrArg Subtype.val (B.sum_repr w).symm
        rw [Submodule.coe_sum] at hrepr
        exact hrepr
      have h0 := hw_zero i
      rw [hw_sum, map_sum] at h0
      simpa [A, heightCoordMatrix, map_smul, smul_eq_mul, mul_comm] using h0
    have hu0 : u = 0 := by
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
      have hmul := congrArg (A⁻¹.mulVec) hAu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    have hw0 : w = 0 := by
      apply B.repr.injective
      ext j; simpa [u] using congrFun hu0 j
    exact sub_eq_zero.mp (congrArg Subtype.val hw0)
  have hrow_exp : ∀ (j : Fin k),
      (fun c : Fin d => (h j).linear (B c)) =
        ∑ r : Fin d, ((h j).comp Ψ).linear (Pi.single r 1) • A r := by
    intro j
    ext c
    rw [hB_eq c]
    have hvec : (fun r => A r c) = ∑ r : Fin d, A r c • Pi.single r (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hvec]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
      AffineMap.comp_linear, LinearMap.coe_comp, Function.comp_apply]
    refine Finset.sum_congr rfl fun r _ => mul_comm _ _
  have h1x1 : ∀ (j : Fin k) (i : Fin d), |((h j).comp Ψ).linear (Pi.single i 1)| ≤ 1 := by
    intro j i
    let τ := Function.update σ i j
    have hmat : heightCoordMatrix K B h τ =
        A.updateRow i (∑ r : Fin d, ((h j).comp Ψ).linear (Pi.single r 1) • A r) := by
      ext r c
      by_cases hri : r = i
      · subst hri
        simp only [heightCoordMatrix, τ, Function.update_self, Matrix.updateRow_self]
        exact congrFun (hrow_exp j) c
      · simp [heightCoordMatrix, A, τ, Function.update_of_ne hri, Matrix.updateRow_ne hri]
    have hdet_eq : (heightCoordMatrix K B h τ).det =
        ((h j).comp Ψ).linear (Pi.single i 1) * A.det := by
      rw [hmat, det_updateRow_finset_sum]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.det_updateRow_smul]
      · intro r _ hri
        rw [Matrix.det_updateRow_smul,
          Matrix.det_zero_of_row_eq hri.symm (by simp [Matrix.updateRow_ne hri]), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hle := hσ_max τ
    rw [hdet_eq, abs_mul] at hle
    exact (mul_le_iff_le_one_left hdet_pos).mp hle
  have h2x2 : ∀ (j₁ j₂ : Fin k) (i l : Fin d),
      |((h j₁).comp Ψ).linear (Pi.single i 1) * ((h j₂).comp Ψ).linear (Pi.single l 1) -
        ((h j₁).comp Ψ).linear (Pi.single l 1) * ((h j₂).comp Ψ).linear (Pi.single i 1)| ≤ 1 := by
    intro j₁ j₂ i l
    by_cases hil : i = l
    · subst hil; simp
    · let τ := Function.update (Function.update σ i j₁) l j₂
      let a : Fin d → ℝ := fun r => ((h j₁).comp Ψ).linear (Pi.single r 1)
      let b : Fin d → ℝ := fun s => ((h j₂).comp Ψ).linear (Pi.single s 1)
      have hmat : heightCoordMatrix K B h τ =
          (A.updateRow i (∑ r : Fin d, a r • A r)).updateRow l (∑ s : Fin d, b s • A s) := by
        ext r c
        by_cases hrl : r = l
        · subst hrl
          simp only [heightCoordMatrix, τ, Function.update_self, Matrix.updateRow_self]
          exact congrFun (hrow_exp j₂) c
        · rw [Matrix.updateRow_ne hrl]
          by_cases hri : r = i
          · subst hri
            simp only [heightCoordMatrix, τ, Function.update_of_ne hrl, Function.update_self,
              Matrix.updateRow_self]
            exact congrFun (hrow_exp j₁) c
          · simp [heightCoordMatrix, A, τ, Function.update_of_ne hrl, Function.update_of_ne hri,
              Matrix.updateRow_ne hri]
      have hdet_eq : (heightCoordMatrix K B h τ).det = (a i * b l - a l * b i) * A.det := by
        rw [hmat, det_updateRow_finset_sum]
        have hinner : ∀ s : Fin d,
            ((A.updateRow i (∑ r : Fin d, a r • A r)).updateRow l (b s • A s)).det =
              ∑ r : Fin d, a r * b s * ((A.updateRow i (A r)).updateRow l (A s)).det := by
          intro s
          rw [Matrix.det_updateRow_smul]
          have hcomm : (A.updateRow i (∑ r : Fin d, a r • A r)).updateRow l (A s) =
              (A.updateRow l (A s)).updateRow i (∑ r : Fin d, a r • A r) :=
            Matrix.updateRow_comm A hil _ _
          rw [hcomm, det_updateRow_finset_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Matrix.det_updateRow_smul, Matrix.updateRow_comm A hil (A r) (A s)]
          ring
        simp_rw [hinner]
        have hterm : ∀ r s : Fin d,
            ((A.updateRow i (A r)).updateRow l (A s)).det =
              if r = i ∧ s = l then A.det else if r = l ∧ s = i then -A.det else 0 := by
          intro r s
          by_cases h1 : r = i ∧ s = l
          · rw [if_pos h1, h1.1, h1.2]
            simp
          · by_cases h2 : r = l ∧ s = i
            · rw [if_neg h1, if_pos h2, h2.1, h2.2]
              have hswap : (A.updateRow i (A l)).updateRow l (A i) =
                  A.submatrix (Equiv.swap i l) id := by
                ext x y
                by_cases hxl : x = l
                · subst hxl; simp [Matrix.updateRow_self]
                · rw [Matrix.updateRow_ne hxl]
                  by_cases hxi : x = i
                  · subst hxi; simp [Matrix.updateRow_self, Equiv.swap_apply_left]
                  · simp [Matrix.updateRow_ne hxi, Equiv.swap_apply_of_ne_of_ne hxi hxl]
              rw [hswap, Matrix.det_permute, Equiv.Perm.sign_swap hil]
              simp
            · rw [if_neg h1, if_neg h2]
              by_cases hrs : r = s
              · rw [hrs]
                exact Matrix.det_zero_of_row_eq hil (by simp [Matrix.updateRow_ne hil])
              · by_cases hs : s ≠ i ∧ s ≠ l
                · exact Matrix.det_zero_of_row_eq hs.2.symm
                    (by simp [Matrix.updateRow_ne hs.2, Matrix.updateRow_ne hs.1])
                · push Not at hs
                  by_cases hr : r ≠ i ∧ r ≠ l
                  · exact Matrix.det_zero_of_row_eq hr.1.symm
                      (by simp [Matrix.updateRow_ne hil, Matrix.updateRow_ne hr.2,
                        Matrix.updateRow_ne hr.1])
                  · push Not at hr
                    exfalso
                    by_cases hri : r = i
                    · have hsl : s ≠ l := fun h => h1 ⟨hri, h⟩
                      have hsi : s = i := by by_contra h; exact hsl (hs h)
                      exact hrs (hri.trans hsi.symm)
                    · have hrl : r = l := hr hri
                      have hsi : s ≠ i := fun h => h2 ⟨hrl, h⟩
                      exact hrs (hrl.trans (hs hsi).symm)
        simp_rw [hterm]
        rw [Finset.sum_comm]
        have hsum_i : ∀ r : Fin d,
            ∑ s : Fin d, a r * b s *
              (if r = i ∧ s = l then A.det else if r = l ∧ s = i then -A.det else 0) =
              if r = i then a i * b l * A.det else if r = l then -(a l * b i * A.det) else 0 := by
          intro r
          by_cases hri : r = i
          · subst hri
            rw [if_pos rfl, Finset.sum_eq_single l]
            · simp
            · intro s _ hsl; simp [hsl, hil]
            · intro h; exact absurd (Finset.mem_univ l) h
          · rw [if_neg hri]
            by_cases hrl : r = l
            · subst hrl
              rw [if_pos rfl, Finset.sum_eq_single i]
              · simp [Ne.symm hil]
              · intro s _ hsi; simp [hsi, Ne.symm hil]
              · intro h; exact absurd (Finset.mem_univ i) h
            · rw [if_neg hrl]
              exact Finset.sum_eq_zero fun s _ => by simp [hri, hrl]
        simp_rw [hsum_i]
        rw [Finset.sum_eq_add i l hil]
        · simp [Ne.symm hil]; ring
        · intro r _ ⟨hri, hrl⟩; simp [hri, hrl]
        · intro h; exact absurd (Finset.mem_univ i) h
        · intro h; exact absurd (Finset.mem_univ l) h
      have hle := hσ_max τ
      rw [hdet_eq, abs_mul] at hle
      exact (mul_le_iff_le_one_left hdet_pos).mp hle
  exact ⟨hdet_ne, hσ_inj, h1x1, h2x2⟩

/-- Existence of the affine inverse coordinate map `Ψ` for a determinant-maximizing `σ`. -/
theorem exists_coordInverse_of_maxDet {K : Set E} (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    {k : ℕ} (W : Fin k → Submodule ℝ E) (hW_range : facetDirections K ⊆ Set.range W)
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (hh : ∀ j, IsDirectionHeight K (W j) (h j))
    (B : Module.Basis (Fin (affineDim K)) ℝ (vectorSpan ℝ K))
    (σ : Fin (affineDim K) → Fin k)
    (hσ_max : ∀ τ : Fin (affineDim K) → Fin k,
      |(heightCoordMatrix K B h τ).det| ≤ |(heightCoordMatrix K B h σ).det|) :
    ∃ Ψ : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E,
      (∀ y, Ψ y ∈ affineSpan ℝ K) ∧
      (∀ (y : Fin (affineDim K) → ℝ) (i : Fin (affineDim K)), h (σ i) (Ψ y) = y i) := by
  let d := affineDim K
  let A := heightCoordMatrix K B h σ
  have hdet_ne : A.det ≠ 0 := by
    obtain ⟨τ, hτ⟩ := exists_heightCoordMatrix_det_ne_zero hPoly hd W hW_range h hh B
    exact abs_pos.mp (lt_of_lt_of_le (abs_pos.mpr hτ) (hσ_max τ))
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
  obtain ⟨p₀, hp₀K⟩ := nonempty_of_one_le_affineDim hd
  have hp₀_span : p₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hp₀K
  let L : (Fin d → ℝ) →ₗ[ℝ] E :=
    { toFun := fun y => ∑ c : Fin d, (A⁻¹.mulVec y) c • (B c : E)
      map_add' := fun y₁ y₂ => by
        simp only [Matrix.mulVec_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }
  have hL_mem : ∀ y, L y ∈ vectorSpan ℝ K := fun y => by
    change ∑ c : Fin d, (A⁻¹.mulVec y) c • (B c : E) ∈ vectorSpan ℝ K
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (B c).2
  have hL_right : ∀ (y : Fin d → ℝ) (i : Fin d), (h (σ i)).linear (L y) = y i := by
    intro y i
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul]
    have hmul : ∑ c : Fin d, (A⁻¹.mulVec y) c * (h (σ i)).linear (B c) =
        (A.mulVec (A⁻¹.mulVec y)) i := by
      simp only [Matrix.mulVec, dotProduct, A, heightCoordMatrix]
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  let y₀ : Fin d → ℝ := fun i => h (σ i) p₀
  let Ψ : (Fin d → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun y => p₀ + L (y - y₀)
      linear := L
      map_vadd' := fun y v => by
        simp only [vadd_eq_add]
        have h1 : v + y - y₀ = v + (y - y₀) := by abel
        rw [h1, map_add]; abel }
  refine ⟨Ψ, fun y => add_mem_affineSpan_of_mem_vectorSpan hp₀_span (hL_mem (y - y₀)),
    fun y i => ?_⟩
  simp only [Ψ, AffineMap.coe_mk]
  have h1 := (h (σ i)).map_vadd p₀ (L (y - y₀))
  simp only [vadd_eq_add] at h1
  rw [add_comm, h1, hL_right]
  simp [y₀]

end MaxDetCoordinates

section Theorem11

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Proof of the stronger open-orthant form of Theorem 1.1 (§1 & §2). -/
theorem theorem_1_1_stronger_proof
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hNotBox : ¬ IsParallelotope K)
    {k : ℕ} (hk : k ≤ affineDim K + 2)
    (W : Fin k → Submodule ℝ E) (hW_inj : Function.Injective W)
    (hW_range : Set.range W = facetDirections K)
    (h : Fin k → (E →ᵃ[ℝ] ℝ)) (hh : ∀ j, IsDirectionHeight K (W j) (h j))
    (B : Module.Basis (Fin (affineDim K)) ℝ (vectorSpan ℝ K))
    (σ : Fin (affineDim K) → Fin k)
    (hσ_max : ∀ τ : Fin (affineDim K) → Fin k,
      |(heightCoordMatrix K B h τ).det| ≤ |(heightCoordMatrix K B h σ).det|)
    (Ψ : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E)
    (hΨ_mem : ∀ y, Ψ y ∈ affineSpan ℝ K)
    (hΨ_right : ∀ (y : Fin (affineDim K) → ℝ) (i : Fin (affineDim K)),
      h (σ i) (Ψ y) = y i)
    (v₀ : Fin (affineDim K) → Bool)
    (j₀ : Fin k) (hj₀ : j₀ ∉ Set.range σ)
    (hv₀_max : ∀ (v : Fin (affineDim K) → Bool) (j : Fin k), j ∉ Set.range σ →
      unitIntervalExcess (h j (Ψ (cornerVec v))) ≤
        unitIntervalExcess (h j₀ (Ψ (cornerVec v₀)))) :
    ∃ w : {v : Fin (affineDim K) → Bool // v ≠ v₀} → E,
      (∀ v, w v ∈ vectorSpan ℝ K) ∧
      (∀ v, IsStrictlyInwardAtCorner v.1 (fun i => (h (σ i)).linear (w v))) ∧
      (∀ (v : {v : Fin (affineDim K) → Bool // v ≠ v₀}) (i : Fin (affineDim K)),
        v.1 = Function.update v₀ i (!v₀ i) →
          (h j₀ (Ψ (cornerVec v₀)) < 0 → 0 < (h j₀).linear (w v)) ∧
          (1 < h j₀ (Ψ (cornerVec v₀)) → (h j₀).linear (w v) < 0)) ∧
      Illuminates K (Set.range w) := by
  classical
  let d := affineDim K
  have hW_sub : facetDirections K ⊆ Set.range W := hW_range.symm.subset
  obtain ⟨hdet_ne, hσ_inj, h1x1, h2x2⟩ :=
    maxDet_minor_bounds hPoly hd W hW_sub h hh B σ hσ_max Ψ hΨ_mem hΨ_right
  have hΨ_inj : Function.Injective Ψ := by
    intro y₁ y₂ hEq
    ext i
    rw [← hΨ_right y₁ i, ← hΨ_right y₂ i, hEq]
  have hΨ_lin_mem : ∀ y : Fin d → ℝ, Ψ.linear y ∈ vectorSpan ℝ K := by
    intro y
    have h1 := Ψ.map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at h1
    have h2 : Ψ.linear y = Ψ y - Ψ 0 := eq_sub_of_add_eq h1.symm
    rw [h2]
    exact sub_mem_vectorSpan_of_mem_affineSpan (hΨ_mem y) (hΨ_mem 0)
  have hΨ_lin_right : ∀ (y : Fin d → ℝ) (i : Fin d), (h (σ i)).linear (Ψ.linear y) = y i := by
    intro y i
    have h1 := ((h (σ i)).comp Ψ).map_vadd 0 y
    simp only [vadd_eq_add, add_zero, AffineMap.coe_comp, Function.comp_apply,
      AffineMap.comp_linear, LinearMap.coe_comp, hΨ_right, Pi.zero_apply] at h1
    exact h1.symm
  have hΨ_surj : ∀ x ∈ affineSpan ℝ K, ∃ y : Fin d → ℝ, Ψ y = x := by
    intro x hx
    let y : Fin d → ℝ := fun i => h (σ i) x
    refine ⟨y, ?_⟩
    have hdiff_span : Ψ y - x ∈ vectorSpan ℝ K :=
      sub_mem_vectorSpan_of_mem_affineSpan (hΨ_mem y) hx
    let A := heightCoordMatrix K B h σ
    let u : Fin d → ℝ := fun c => B.repr ⟨Ψ y - x, hdiff_span⟩ c
    have hAu : A.mulVec u = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsum : Ψ y - x = ∑ c : Fin d, u c • (B c : E) := by
        have hrepr := congrArg Subtype.val (B.sum_repr ⟨Ψ y - x, hdiff_span⟩).symm
        rw [Submodule.coe_sum] at hrepr
        exact hrepr
      have h0 : (h (σ i)).linear (Ψ y - x) = 0 := by
        have h1 := (h (σ i)).map_vadd x (Ψ y - x)
        simp only [vadd_eq_add, sub_add_cancel, hΨ_right] at h1
        dsimp only [y] at h1
        linarith
      rw [hsum, map_sum] at h0
      simpa [A, heightCoordMatrix, map_smul, smul_eq_mul, mul_comm] using h0
    have hu0 : u = 0 := by
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
      have hmul := congrArg A⁻¹.mulVec hAu
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    have hw0 : (⟨Ψ y - x, hdiff_span⟩ : vectorSpan ℝ K) = 0 := by
      apply B.repr.injective; ext c; simpa [u] using congrFun hu0 c
    exact sub_eq_zero.mp (congrArg Subtype.val hw0)
  let extra : Finset (Fin k) := Finset.univ.filter (fun j => j ∉ Set.range σ)
  have hj₀_extra : j₀ ∈ extra := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
  have hextra_card : extra.card ≤ 2 := by
    have h1 : extra.card + (Finset.univ.image σ).card = k := by
      have hdisj : Disjoint extra (Finset.univ.image σ) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rcases Finset.mem_image.mp hj2 with ⟨i, _, rfl⟩
        exact (Finset.mem_filter.mp hj1).2 ⟨i, rfl⟩
      have hunion : extra ∪ Finset.univ.image σ = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image, iff_true]
        by_cases hmem : j ∈ Set.range σ
        · rcases hmem with ⟨i, rfl⟩; exact Or.inr ⟨i, rfl⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]
    have himg : (Finset.univ.image σ).card = d := by
      rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_fin]
    omega
  have hex_j₁ : ∃ j₁ : Fin k, j₁ ∉ Set.range σ ∧ ∀ j ∈ extra, j = j₀ ∨ j = j₁ := by
    by_cases hother : (extra.erase j₀).Nonempty
    · obtain ⟨j₁, hj₁_er⟩ := hother
      have hj₁_ex : j₁ ∈ extra := Finset.mem_of_mem_erase hj₁_er
      have hj₁_ne : j₁ ≠ j₀ := Finset.ne_of_mem_erase hj₁_er
      refine ⟨j₁, (Finset.mem_filter.mp hj₁_ex).2, fun j hj => ?_⟩
      by_contra hneither
      push Not at hneither
      have hsub : ({j₀, j₁, j} : Finset (Fin k)) ⊆ extra := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : ({j₀, j₁, j} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hneither.2.symm]
        · simp [hj₁_ne.symm, hneither.1.symm]
      have := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hother
      refine ⟨j₀, hj₀, fun j hj => Or.inl ?_⟩
      by_contra hne
      have : j ∈ extra.erase j₀ := Finset.mem_erase.mpr ⟨hne, hj⟩
      rw [hother] at this
      exact Finset.notMem_empty j this
  obtain ⟨j₁, hj₁, hextra_cover⟩ := hex_j₁
  let f : (Fin d → ℝ) →ᵃ[ℝ] ℝ := (h j₀).comp Ψ
  let g : (Fin d → ℝ) →ᵃ[ℝ] ℝ := (h j₁).comp Ψ
  let K₀ : Set (Fin d → ℝ) := {y ∈ unitCube d | f y ∈ Set.Icc (0 : ℝ) 1 ∧ g y ∈ Set.Icc (0 : ℝ) 1}
  have hΨ_K₀ : Ψ '' K₀ = K := by
    have hK_slabs := polytope_eq_inter_directionHeights hPoly hd W hW_sub h hh
    ext x
    constructor
    · rintro ⟨y, ⟨hyCube, hyf, hyg⟩, rfl⟩
      rw [Set.ext_iff.mp hK_slabs (Ψ y)]
      refine ⟨hΨ_mem y, fun j => ?_⟩
      by_cases hmem : j ∈ Set.range σ
      · rcases hmem with ⟨i, rfl⟩
        rw [hΨ_right y i]
        exact hyCube i
      · have hjex : j ∈ extra := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        rcases hextra_cover j hjex with rfl | rfl
        · exact hyf
        · exact hyg
    · intro hxK
      have hx_span : x ∈ affineSpan ℝ K := subset_affineSpan ℝ K hxK
      obtain ⟨y, rfl⟩ := hΨ_surj x hx_span
      have hxS := (Set.ext_iff.mp hK_slabs (Ψ y)).mp hxK
      refine ⟨y, ⟨fun i => ?_, hxS.2 j₀, hxS.2 j₁⟩, rfl⟩
      simpa [hΨ_right y i] using hxS.2 (σ i)
  have hK₀_end : AttainsEndpoints K₀ := by
    intro i
    have hrange := (hh (σ i)).1
    have h0 : (0 : ℝ) ∈ h (σ i) '' K := hrange.symm ▸ ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ h (σ i) '' K := hrange.symm ▸ ⟨zero_le_one, le_rfl⟩
    rcases h0 with ⟨x₀, hx₀K, hx₀0⟩
    rcases h1 with ⟨x₁, hx₁K, hx₁1⟩
    rw [← hΨ_K₀] at hx₀K hx₁K
    rcases hx₀K with ⟨y₀, hy₀, rfl⟩
    rcases hx₁K with ⟨y₁, hy₁, rfl⟩
    exact ⟨⟨y₀, hy₀, by simpa [hΨ_right] using hx₀0⟩, ⟨y₁, hy₁, by simpa [hΨ_right] using hx₁1⟩⟩
  have hf_range : f '' K₀ = Set.Icc (0 : ℝ) 1 := by
    rw [show f '' K₀ = h j₀ '' (Ψ '' K₀) by simp [f, Set.image_comp], hΨ_K₀, (hh j₀).1]
  have hg_range : g '' K₀ = Set.Icc (0 : ℝ) 1 := by
    rw [show g '' K₀ = h j₁ '' (Ψ '' K₀) by simp [g, Set.image_comp], hΨ_K₀, (hh j₁).1]
  have hK₀_ne_cube : K₀ ≠ unitCube d := by
    intro hEq
    apply hNotBox
    refine ⟨Ψ, hΨ_inj, ?_⟩
    rw [← hEq, hΨ_K₀]
  obtain ⟨w₀, hw₀_inward, hw₀_neigh, hw₀_ill⟩ :=
    twoHeightsCube_illuminates hd f g (h1x1 j₀) (h1x1 j₁) (h2x2 j₀ j₁) K₀ rfl
      hK₀_end hf_range hg_range hK₀_ne_cube v₀
      (fun v => hv₀_max v j₀ hj₀) (fun v => hv₀_max v j₁ hj₁)
  refine ⟨fun v => Ψ.linear (w₀ v), fun v => hΨ_lin_mem (w₀ v), ?_, ?_, ?_⟩
  · intro v
    have hlin : (fun i => (h (σ i)).linear (Ψ.linear (w₀ v))) = w₀ v := by
      ext i; exact hΨ_lin_right (w₀ v) i
    rw [hlin]
    exact hw₀_inward v
  · intro v i hvi
    have hfj : (h j₀).linear (Ψ.linear (w₀ v)) = f.linear (w₀ v) := rfl
    rw [hfj]
    exact hw₀_neigh v i hvi
  · intro x hx
    rw [← hΨ_K₀, intrinsicFrontier_image_of_injOn Ψ hΨ_inj.injOn] at hx
    rcases hx with ⟨y, hy, rfl⟩
    obtain ⟨u, ⟨v, rfl⟩, huv⟩ := hw₀_ill y hy
    refine ⟨Ψ.linear (w₀ v), ⟨v, rfl⟩, ?_⟩
    have him := illuminatesBy_image_of_injOn_forward Ψ hΨ_inj.injOn huv
    rwa [hΨ_K₀] at him

/-- Proof of Theorem 1.1 (`\label{main}`): every real `d`-polytope (`d ≥ 1`) with at most
`d + 2` facet directions satisfies `I(K) ≤ 2^d`, with equality iff `K` is a parallelotope. -/
theorem theorem_1_1_proof
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hdir : (facetDirections K).ncard ≤ affineDim K + 2) :
    illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  classical
  by_cases hBox : IsParallelotope K
  · have hEq := illuminationNumber_of_isParallelotope hBox
    exact ⟨le_of_eq hEq, ⟨fun _ => hBox, fun _ => hEq⟩⟩
  · -- Show illuminationNumber K < 2^(affineDim K) via theorem_1_1_stronger_proof!
    have hfin := finite_facetDirections hPoly
    let k := (facetDirections K).ncard
    have hk : k ≤ affineDim K + 2 := hdir
    -- Enumerate facetDirections K as W : Fin k → Submodule ℝ E
    have hcard_eq : Fintype.card hfin.toFinset = k := by
      simp [k, Set.ncard_eq_toFinset_card _ hfin]
    let eW : Fin k ≃ hfin.toFinset := Fintype.equivOfCardEq (by simp [hcard_eq])
    let W : Fin k → Submodule ℝ E := fun j => (eW j).1
    have hW_inj : Function.Injective W := fun j₁ j₂ hEq => eW.injective (Subtype.ext hEq)
    have hW_range : Set.range W = facetDirections K := by
      ext U
      simp only [Set.mem_range, W]
      constructor
      · rintro ⟨j, rfl⟩; exact hfin.mem_toFinset.mp (eW j).2
      · intro hU; exact ⟨eW.symm ⟨U, hfin.mem_toFinset.mpr hU⟩, by simp⟩
    choose h hh using fun j : Fin k => exists_directionHeight hPoly (by rw [← hW_range]; exact ⟨j, rfl⟩)
    let B : Module.Basis (Fin (affineDim K)) ℝ (vectorSpan ℝ K) :=
      Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ K) rfl
    have hkne : Nonempty (Fin (affineDim K) → Fin k) := by
      obtain ⟨τ, _⟩ := exists_heightCoordMatrix_det_ne_zero hPoly hd W hW_range.symm.subset h hh B
      exact ⟨τ⟩
    obtain ⟨σ, _, hσ_max⟩ := Finset.exists_max_image Finset.univ
      (fun τ : Fin (affineDim K) → Fin k => |(heightCoordMatrix K B h τ).det|)
      Finset.univ_nonempty
    obtain ⟨Ψ, hΨ_mem, hΨ_right⟩ :=
      exists_coordInverse_of_maxDet hPoly hd W hW_range.symm.subset h hh B σ
        (fun τ => hσ_max τ (Finset.mem_univ _))
    have hextra_ne : (Finset.univ.filter (fun j : Fin k => j ∉ Set.range σ)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hBox
      obtain ⟨hdet_ne, hσ_inj, _, _⟩ :=
        maxDet_minor_bounds hPoly hd W hW_range.symm.subset h hh B σ
          (fun τ => hσ_max τ (Finset.mem_univ _)) Ψ hΨ_mem hΨ_right
      have hΨ_inj : Function.Injective Ψ := fun y₁ y₂ hEq => by
        ext i; rw [← hΨ_right y₁ i, ← hΨ_right y₂ i, hEq]
      refine ⟨Ψ, hΨ_inj, ?_⟩
      have hK_slabs := polytope_eq_inter_directionHeights hPoly hd W hW_range.symm.subset h hh
      ext x
      constructor
      · rintro ⟨y, hyCube, rfl⟩
        rw [Set.ext_iff.mp hK_slabs (Ψ y)]
        refine ⟨hΨ_mem y, fun j => ?_⟩
        have hmem : j ∈ Set.range σ := by
          by_contra hnot
          have : j ∈ Finset.univ.filter (fun j : Fin k => j ∉ Set.range σ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
          rw [hempty] at this
          exact Finset.notMem_empty j this
        rcases hmem with ⟨i, rfl⟩
        rw [hΨ_right y i]
        exact hyCube i
      · intro hxK
        have hx_span : x ∈ affineSpan ℝ K := subset_affineSpan ℝ K hxK
        let y : Fin (affineDim K) → ℝ := fun i => h (σ i) x
        have hΨy : Ψ y = x := by
          have hdiff_span : Ψ y - x ∈ vectorSpan ℝ K :=
            sub_mem_vectorSpan_of_mem_affineSpan (hΨ_mem y) hx_span
          let A := heightCoordMatrix K B h σ
          let u : Fin (affineDim K) → ℝ := fun c => B.repr ⟨Ψ y - x, hdiff_span⟩ c
          have hAu : A.mulVec u = 0 := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            have hsum : Ψ y - x = ∑ c : Fin (affineDim K), u c • (B c : E) := by
              have hrepr := congrArg Subtype.val (B.sum_repr ⟨Ψ y - x, hdiff_span⟩).symm
              rw [Submodule.coe_sum] at hrepr
              exact hrepr
            have h0 : (h (σ i)).linear (Ψ y - x) = 0 := by
              have h1 := (h (σ i)).map_vadd x (Ψ y - x)
              simp only [vadd_eq_add, sub_add_cancel, hΨ_right] at h1
              dsimp only [y] at h1
              linarith
            rw [hsum, map_sum] at h0
            simpa [A, heightCoordMatrix, map_smul, smul_eq_mul, mul_comm] using h0
          have hu0 : u = 0 := by
            have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_ne
            have hmul := congrArg A⁻¹.mulVec hAu
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec,
              Matrix.mulVec_zero] at hmul
            exact hmul
          have hw0 : (⟨Ψ y - x, hdiff_span⟩ : vectorSpan ℝ K) = 0 := by
            apply B.repr.injective; ext c; simpa [u] using congrFun hu0 c
          exact sub_eq_zero.mp (congrArg Subtype.val hw0)
        have hxS := (Set.ext_iff.mp hK_slabs x).mp hxK
        refine ⟨y, fun i => hxS.2 (σ i), hΨy⟩
    let pairs := (Finset.univ : Finset (Fin (affineDim K) → Bool)) ×ˢ
      (Finset.univ.filter (fun j : Fin k => j ∉ Set.range σ))
    have hpairs_ne : pairs.Nonempty := Finset.Nonempty.product Finset.univ_nonempty hextra_ne
    obtain ⟨⟨v₀, j₀⟩, hvj_mem, hvj_max⟩ := Finset.exists_max_image pairs
      (fun p => unitIntervalExcess (h p.2 (Ψ (cornerVec p.1)))) hpairs_ne
    have hj₀ : j₀ ∉ Set.range σ := (Finset.mem_filter.mp (Finset.mem_product.mp hvj_mem).2).2
    have hv₀_max : ∀ (v : Fin (affineDim K) → Bool) (j : Fin k), j ∉ Set.range σ →
        unitIntervalExcess (h j (Ψ (cornerVec v))) ≤
          unitIntervalExcess (h j₀ (Ψ (cornerVec v₀))) := fun v j hj =>
      hvj_max (v, j) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩)
    obtain ⟨w, _, _, _, hwill⟩ :=
      theorem_1_1_stronger_proof K hPoly hd hBox hk W hW_inj hW_range h hh B σ
        (fun τ => hσ_max τ (Finset.mem_univ _)) Ψ hΨ_mem hΨ_right v₀ j₀ hj₀ hv₀_max
    have hbody : IsConvexBody K := hPoly.isConvexBody (nonempty_of_one_le_affineDim hd)
    have hV : (Finset.univ.image w : Set E) = Set.range w := by
      ext z; simp
    have hle : illuminationNumber K ≤ (Finset.univ.image w).card :=
      illuminationNumber_le_of_illuminates (hbody.intrinsicFrontier_nonempty hd) (hV.symm ▸ hwill)
    have hcard_lt : (Finset.univ.image w).card < 2 ^ (affineDim K) := by
      have hcard_sub : Fintype.card {v : Fin (affineDim K) → Bool // v ≠ v₀} =
          2 ^ (affineDim K) - 1 := by
        have hsum := Fintype.card_subtype_compl (p := fun v : Fin (affineDim K) → Bool => v = v₀)
        have huniq : Fintype.card {v : Fin (affineDim K) → Bool // v = v₀} = 1 :=
          Fintype.card_unique
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, huniq] at hsum
        exact hsum
      calc (Finset.univ.image w).card
          ≤ Fintype.card {v : Fin (affineDim K) → Bool // v ≠ v₀} := Finset.card_image_le
        _ = 2 ^ (affineDim K) - 1 := hcard_sub
        _ < 2 ^ (affineDim K) := by
            have hpow : 1 ≤ 2 ^ (affineDim K) := Nat.one_le_two_pow
            omega
    have hlt : illuminationNumber K < 2 ^ (affineDim K) := lt_of_le_of_lt hle hcard_lt
    exact ⟨le_of_lt hlt, ⟨fun hEq => absurd hEq (ne_of_lt hlt), fun h => absurd h hBox⟩⟩

end Theorem11

end SlabsIllumination
