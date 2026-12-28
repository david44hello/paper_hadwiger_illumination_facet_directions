-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.Basic

/-!
# Cube Sections and Finite Cartesian Products

Provides:
- Relative span, relative interior, and inward sign test for affine cube sections meeting `(0, 1)^m`
  (`affineSpan_cubeSection`, `intrinsicInterior_cubeSection`, `illuminatesBy_cubeSection`),
- Relative interior, illumination upper bound, and antipodal exact multiplicativity for finite
  Cartesian products (`intrinsicInterior_univ_pi`, `illuminationNumber_univ_pi_le`,
  `illuminationNumber_univ_pi_eq_of_antipodal`).
-/

@[expose] public section

namespace SlabsIllumination

section CubeSections

/-- If an affine subspace `A ⊆ ℝ^m` meets the open unit cube `(0, 1)^m`, then the section
`K = [0, 1]^m ∩ A` has `affineSpan ℝ K = A`. -/
theorem affineSpan_cubeSection {m : ℕ} (A : AffineSubspace ℝ (Fin m → ℝ))
    (hopen : ∃ x₀ ∈ A, ∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1) :
    affineSpan ℝ (unitCube m ∩ (A : Set (Fin m → ℝ))) = A := by
  obtain ⟨x₀, hx₀A, hx₀_open⟩ := hopen
  let K := unitCube m ∩ (A : Set (Fin m → ℝ))
  refine le_antisymm (affineSpan_le.mpr Set.inter_subset_right) ?_
  intro y hyA
  have hx₀K : x₀ ∈ K := ⟨fun i => Set.Ioo_subset_Icc_self (hx₀_open i), hx₀A⟩
  have hx₀_span : x₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K hx₀K
  by_cases hyx : y = x₀
  · exact hyx ▸ hx₀_span
  · have hδ : ∃ ε : ℝ, 0 < ε ∧ x₀ + ε • (y - x₀) ∈ unitCube m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
      · have hdist : ∀ i : Fin m, 0 < min (x₀ i) (1 - x₀ i) := fun i =>
          lt_min (hx₀_open i).1 (sub_pos.mpr (hx₀_open i).2)
        let r := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i : Fin m => min (x₀ i) (1 - x₀ i))
        have hr : 0 < r := (Finset.lt_inf'_iff _).mpr fun i _ => hdist i
        have hnorm : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
        refine ⟨r / (2 * ‖y - x₀‖), by positivity, fun i => ?_⟩
        have hri : r ≤ min (x₀ i) (1 - x₀ i) := Finset.inf'_le _ (Finset.mem_univ i)
        have hcomp : |y i - x₀ i| ≤ ‖y - x₀‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - x₀) i
        have hmul : |(r / (2 * ‖y - x₀‖)) * (y i - x₀ i)| ≤ r / 2 := by
          rw [abs_mul, abs_of_pos (show 0 < r / (2 * ‖y - x₀‖) by positivity)]
          calc (r / (2 * ‖y - x₀‖)) * |y i - x₀ i|
              ≤ (r / (2 * ‖y - x₀‖)) * ‖y - x₀‖ := by gcongr
            _ = r / 2 := by field_simp
        have hbounds := abs_le.mp hmul
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Set.mem_Icc]
        constructor <;> linarith [min_le_left (x₀ i) (1 - x₀ i), min_le_right (x₀ i) (1 - x₀ i)]
    obtain ⟨ε, hεpos, hεcube⟩ := hδ
    have hεA : x₀ + ε • (y - x₀) ∈ A := by
      have hv : y - x₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hyA hx₀A
      simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem ε hv) hx₀A
    have hεspan : x₀ + ε • (y - x₀) ∈ affineSpan ℝ K :=
      subset_affineSpan ℝ K ⟨hεcube, hεA⟩
    have hv_span : ε • (y - x₀) ∈ vectorSpan ℝ K := by
      simpa using sub_mem_vectorSpan_of_mem_affineSpan hεspan hx₀_span
    have hyv : y - x₀ ∈ vectorSpan ℝ K := by
      have := (vectorSpan ℝ K).smul_mem ε⁻¹ hv_span
      rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hεpos), one_smul] at this
    simpa using add_mem_affineSpan_of_mem_vectorSpan hx₀_span hyv

theorem intrinsicInterior_cubeSection {m : ℕ} (A : AffineSubspace ℝ (Fin m → ℝ))
    (hopen : ∃ x₀ ∈ A, ∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1) :
    intrinsicInterior ℝ (unitCube m ∩ (A : Set (Fin m → ℝ))) =
      {x : Fin m → ℝ | x ∈ A ∧ ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
  let K := unitCube m ∩ (A : Set (Fin m → ℝ))
  have hspan : affineSpan ℝ K = A := affineSpan_cubeSection A hopen
  ext x
  constructor
  · intro hx
    have hxK : x ∈ K := intrinsicInterior_subset hx
    refine ⟨hxK.2, fun i => ?_⟩
    have hIcc := hxK.1 i
    obtain ⟨x₀, hx₀A, hx₀_open⟩ := hopen
    have hv_mem : x - x₀ ∈ vectorSpan ℝ K := by
      rw [← direction_affineSpan, hspan]
      exact AffineSubspace.vsub_mem_direction hxK.2 hx₀A
    obtain ⟨δ, hδpos, hball⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hx hv_mem
    have hmem : x + (δ / 2) • (x - x₀) ∈ K :=
      intrinsicInterior_subset (hball (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith))
    have hci := hmem.1 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Set.mem_Icc] at hci
    have h0lt : 0 < x i := by
      rcases eq_or_lt_of_le hIcc.1 with h0eq | hlt
      · exfalso
        rw [← h0eq] at hci
        have : 0 < (δ / 2) * x₀ i := mul_pos (half_pos hδpos) (hx₀_open i).1
        linarith
      · exact hlt
    have hlt1 : x i < 1 := by
      rcases eq_or_lt_of_le hIcc.2 with h1eq | hlt
      · exfalso
        rw [h1eq] at hci
        have : 0 < (δ / 2) * (1 - x₀ i) := mul_pos (half_pos hδpos) (sub_pos.mpr (hx₀_open i).2)
        linarith
      · exact hlt
    exact ⟨h0lt, hlt1⟩
  · rintro ⟨hxA, hx_open⟩
    have hx_span : x ∈ affineSpan ℝ K := hspan.symm ▸ hxA
    refine mem_intrinsicInterior.mpr ⟨⟨x, hx_span⟩, ?_, rfl⟩
    let U : Set (affineSpan ℝ K) := {y | ∀ i, (y : Fin m → ℝ) i ∈ Set.Ioo (0 : ℝ) 1}
    have hUopen : IsOpen U := by
      have hEq : U = ((↑) : affineSpan ℝ K → (Fin m → ℝ)) ⁻¹'
          Set.pi Set.univ (fun _ : Fin m => Set.Ioo (0 : ℝ) 1) := by
        ext y; simp [U]
      rw [hEq]
      exact (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage continuous_subtypeVal
    have hUsub : U ⊆ ((↑) ⁻¹' K : Set (affineSpan ℝ K)) := fun y hy =>
      ⟨fun i => Set.Ioo_subset_Icc_self (hy i), hspan ▸ y.2⟩
    exact mem_interior.mpr ⟨U, hUsub, hUopen, hx_open⟩

/-- Inward sign test (Paper §2, first paragraph): for a cube section `K = [0, 1]^m ∩ A` meeting
`(0, 1)^m`, a direction `v ∈ A.direction` illuminates `x ∈ K` whenever `v i > 0` for all `i`
with `x i = 0` and `v i < 0` for all `i` with `x i = 1`. -/
theorem illuminatesBy_cubeSection {m : ℕ} (A : AffineSubspace ℝ (Fin m → ℝ))
    (hopen : ∃ x₀ ∈ A, ∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1)
    {x v : Fin m → ℝ} (hx : x ∈ unitCube m ∩ (A : Set (Fin m → ℝ)))
    (hvA : v ∈ A.direction)
    (hlow : ∀ i, x i = 0 → 0 < v i) (hhigh : ∀ i, x i = 1 → v i < 0) :
    IlluminatesBy (unitCube m ∩ (A : Set (Fin m → ℝ))) v x := by
  let b : Fin m → ℝ := fun i =>
    if x i = 0 then 1 / v i
    else if x i = 1 then -1 / v i
    else if v i > 0 then (1 - x i) / v i
    else if v i < 0 then x i / (-v i)
    else 1
  have hb_pos : ∀ i, 0 < b i := by
    intro i
    simp only [b]
    split_ifs with h0 h1 hvp hvn
    · exact div_pos zero_lt_one (hlow i h0)
    · exact div_pos_of_neg_of_neg (by norm_num) (hhigh i h1)
    · exact div_pos (sub_pos.mpr (lt_of_le_of_ne (hx.1 i).2 h1)) hvp
    · exact div_pos (lt_of_le_of_ne (hx.1 i).1 (Ne.symm h0)) (neg_pos.mpr hvn)
    · exact zero_lt_one
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [intrinsicInterior_cubeSection A hopen]
    refine ⟨?_, fun i => Fin.elim0 i⟩
    simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hvA hx.2
  · let s := (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) b) / 2
    have hs_pos : 0 < s := half_pos ((Finset.lt_inf'_iff _).mpr fun i _ => hb_pos i)
    refine ⟨s, hs_pos, ?_⟩
    rw [intrinsicInterior_cubeSection A hopen]
    refine ⟨?_, fun i => ?_⟩
    · simpa [vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction (A.direction.smul_mem s hvA) hx.2
    · have hs_lt : s < b i := by
        have hle : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) b ≤ b i :=
          Finset.inf'_le _ (Finset.mem_univ i)
        have hpos_inf : 0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) b :=
          (Finset.lt_inf'_iff _).mpr fun j _ => hb_pos j
        dsimp only [s]
        linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Ioo]
      simp only [b] at hs_lt
      split_ifs at hs_lt with h0 h1 hvp hvn
      · have hv := hlow i h0
        rw [h0, zero_add]
        exact ⟨mul_pos hs_pos hv, by rw [lt_div_iff₀ hv] at hs_lt; linarith⟩
      · have hv := hhigh i h1
        rw [h1]
        have hmul : s * v i > -1 := by
          have : s * (-v i) < 1 := by
            have h1' : s < 1 / (-v i) := by convert hs_lt using 1; ring
            exact (lt_div_iff₀ (neg_pos.mpr hv)).mp h1'
          linarith
        exact ⟨by linarith, by nlinarith⟩
      · have hx0 : 0 < x i := lt_of_le_of_ne (hx.1 i).1 (Ne.symm h0)
        rw [lt_div_iff₀ hvp] at hs_lt
        exact ⟨by nlinarith, by linarith⟩
      · have hx1 : x i < 1 := lt_of_le_of_ne (hx.1 i).2 h1
        rw [lt_div_iff₀ (neg_pos.mpr hvn)] at hs_lt
        exact ⟨by linarith, by nlinarith⟩
      · have hv0 : v i = 0 := by linarith
        have hx0 : 0 < x i := lt_of_le_of_ne (hx.1 i).1 (Ne.symm h0)
        have hx1 : x i < 1 := lt_of_le_of_ne (hx.1 i).2 h1
        rw [hv0, mul_zero, add_zero]
        exact ⟨hx0, hx1⟩

end CubeSections

section Products

variable {r : ℕ} {m : Fin r → ℕ}

theorem affineSpan_univ_pi {F : ∀ j : Fin r, Set (Fin (m j) → ℝ)}
    (hne : ∀ j, (F j).Nonempty) :
    (affineSpan ℝ (Set.pi Set.univ F) : Set (∀ j, Fin (m j) → ℝ)) =
      Set.pi Set.univ (fun j => (affineSpan ℝ (F j) : Set (Fin (m j) → ℝ))) := by
  ext x
  constructor
  · intro hx j _
    let proj : ((k : Fin r) → Fin (m k) → ℝ) →ᵃ[ℝ] (Fin (m j) → ℝ) :=
      (LinearMap.proj j).toAffineMap
    have hmem : proj x ∈ (affineSpan ℝ (Set.pi Set.univ F)).map proj := ⟨x, hx, rfl⟩
    rw [AffineSubspace.map_span] at hmem
    refine affineSpan_mono ℝ ?_ hmem
    rintro _ ⟨y, hy, rfl⟩
    exact hy j (Set.mem_univ j)
  · intro hx
    choose p hp using hne
    have hp_mem : p ∈ Set.pi Set.univ F := fun j _ => hp j
    have hp_span : p ∈ affineSpan ℝ (Set.pi Set.univ F) := subset_affineSpan _ _ hp_mem
    have hvec : x - p ∈ vectorSpan ℝ (Set.pi Set.univ F) := by
      have hdecomp : x - p = ∑ j : Fin r, Pi.single j (x j - p j) := by
        ext k i
        simp only [Pi.sub_apply, Finset.sum_apply]
        rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne' hjk])
          (fun h => absurd (Finset.mem_univ k) h), Pi.single_eq_same, Pi.sub_apply]
      rw [hdecomp]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hxj : x j - p j ∈ vectorSpan ℝ (F j) :=
        sub_mem_vectorSpan_of_mem_affineSpan (hx j (Set.mem_univ j))
          (subset_affineSpan ℝ (F j) (hp j))
      let emb : (Fin (m j) → ℝ) →ᵃ[ℝ] ((k : Fin r) → Fin (m k) → ℝ) :=
        { toFun := fun u => Function.update p j u
          linear := LinearMap.single ℝ (fun k => Fin (m k) → ℝ) j
          map_vadd' := fun u v => by
            ext k i
            by_cases hkj : k = j
            · subst hkj; simp [vadd_eq_add, add_comm]
            · simp [vadd_eq_add, Function.update_of_ne hkj, Pi.single_eq_of_ne hkj] }
      have hemb_sub : emb '' F j ⊆ Set.pi Set.univ F := by
        rintro _ ⟨u, hu, rfl⟩ k _
        by_cases hkj : k = j
        · subst hkj; simp [emb, hu]
        · simp [emb, Function.update_of_ne hkj, hp k]
      have hmem_map : emb.linear (x j - p j) ∈ vectorSpan ℝ (emb '' F j) := by
        rw [← AffineMap.map_vectorSpan]
        exact Submodule.mem_map_of_mem hxj
      exact vectorSpan_mono ℝ hemb_sub hmem_map
    simpa using add_mem_affineSpan_of_mem_vectorSpan hp_span hvec

theorem intrinsicInterior_univ_pi {F : ∀ j : Fin r, Set (Fin (m j) → ℝ)}
    (hbody : ∀ j, IsConvexBody (F j)) :
    intrinsicInterior ℝ (Set.pi Set.univ F) =
      Set.pi Set.univ (fun j => intrinsicInterior ℝ (F j)) := by
  have hne : ∀ j, (F j).Nonempty := fun j => (hbody j).2.2
  have hspan := affineSpan_univ_pi hne
  let e : affineSpan ℝ (Set.pi Set.univ F) ≃ₜ (∀ j : Fin r, affineSpan ℝ (F j)) :=
    { toFun := fun x j => ⟨x.1 j, by
        have := Set.ext_iff.mp hspan x.1
        exact (this.mp x.2) j (Set.mem_univ j)⟩
      invFun := fun y => ⟨fun j => (y j : Fin (m j) → ℝ), by
        have := Set.ext_iff.mp hspan (fun j => (y j : Fin (m j) → ℝ))
        exact this.mpr fun j _ => (y j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_pi fun j =>
        Continuous.subtype_mk ((continuous_apply j).comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_pi fun j => continuous_subtypeVal.comp (continuous_apply j))
        (fun y => (Set.ext_iff.mp hspan (fun j => (y j : Fin (m j) → ℝ))).mpr fun j _ => (y j).2) }
  have hpre : e '' ((↑) ⁻¹' Set.pi Set.univ F : Set (affineSpan ℝ (Set.pi Set.univ F))) =
      Set.pi Set.univ (fun j : Fin r => ((↑) ⁻¹' F j : Set (affineSpan ℝ (F j)))) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ j _
      exact hx j (Set.mem_univ j)
    · intro hy
      refine ⟨e.symm y, fun j _ => hy j (Set.mem_univ j), e.apply_symm_apply y⟩
  ext x
  constructor
  · intro hx
    rcases mem_intrinsicInterior.mp hx with ⟨x', hx', rfl⟩
    have he_mem : e x' ∈ interior (Set.pi Set.univ
        (fun j : Fin r => ((↑) ⁻¹' F j : Set (affineSpan ℝ (F j))))) := by
      rw [← hpre, ← e.image_interior]
      exact ⟨x', hx', rfl⟩
    rw [interior_pi_set Set.finite_univ] at he_mem
    intro j _
    exact mem_intrinsicInterior.mpr ⟨e x' j, he_mem j (Set.mem_univ j), rfl⟩
  · intro hx
    have hx_span : x ∈ affineSpan ℝ (Set.pi Set.univ F) := by
      have := Set.ext_iff.mp hspan x
      exact this.mpr fun j _ =>
        subset_affineSpan ℝ (F j) (intrinsicInterior_subset (hx j (Set.mem_univ j)))
    refine mem_intrinsicInterior.mpr ⟨⟨x, hx_span⟩, ?_, rfl⟩
    have he_mem : e ⟨x, hx_span⟩ ∈ interior (Set.pi Set.univ
        (fun j : Fin r => ((↑) ⁻¹' F j : Set (affineSpan ℝ (F j))))) := by
      rw [interior_pi_set Set.finite_univ]
      intro j _
      rcases mem_intrinsicInterior.mp (hx j (Set.mem_univ j)) with ⟨y, hy, hyx⟩
      have hy_eq : e ⟨x, hx_span⟩ j = y := Subtype.ext hyx.symm
      rw [hy_eq]
      exact hy
    rw [← hpre, ← e.image_interior] at he_mem
    rcases he_mem with ⟨z, hz, hze⟩
    have hzx : z = ⟨x, hx_span⟩ := e.injective hze
    exact hzx ▸ hz

/-- Illumination upper bound for finite Cartesian products of convex bodies. -/
theorem illuminationNumber_univ_pi_le {F : ∀ j : Fin r, Set (Fin (m j) → ℝ)}
    (hbody : ∀ j, IsConvexBody (F j)) :
    illuminationNumber (Set.pi Set.univ F) ≤ ∏ j : Fin r, illuminationNumber (F j) := by
  classical
  have hprod_body : IsConvexBody (Set.pi Set.univ F) :=
    ⟨convex_pi fun j _ => (hbody j).1, isCompact_univ_pi fun j => (hbody j).2.1,
      ⟨fun j => (hbody j).2.2.some, fun j _ => (hbody j).2.2.some_mem⟩⟩
  have hfactor : ∀ j : Fin r, ∃ V : Finset (Fin (m j) → ℝ),
      V.card = illuminationNumber (F j) ∧
      (∀ x ∈ F j, ∃ v ∈ V, IlluminatesBy (F j) v x) := by
    intro j
    by_cases hfr : (intrinsicFrontier ℝ (F j)).Nonempty
    · have hdim : 1 ≤ affineDim (F j) := by
        by_contra h0
        push Not at h0
        have hdim0 : affineDim (F j) = 0 := by omega
        have hbot : vectorSpan ℝ (F j) = ⊥ := Submodule.finrank_eq_zero.mp hdim0
        obtain ⟨p, hp⟩ := (hbody j).2.2
        have hsing : F j = {p} := by
          ext y
          refine ⟨fun hy => ?_, fun hy => hy ▸ hp⟩
          have : y - p ∈ vectorSpan ℝ (F j) := vsub_mem_vectorSpan ℝ hy hp
          rw [hbot, Submodule.mem_bot] at this
          exact sub_eq_zero.mp this
        rw [hsing, intrinsicFrontier_singleton] at hfr
        exact Set.not_nonempty_empty hfr
      obtain ⟨V, hVcard, hVill⟩ := exists_finset_illuminates_of_illuminationNumber (hbody j) hdim
      refine ⟨V, hVcard, fun x hx => ?_⟩
      by_cases hint : x ∈ intrinsicInterior ℝ (F j)
      · obtain ⟨y, hy⟩ := hfr
        obtain ⟨v, hvV, hs, hsp, hv_int⟩ := hVill y hy
        have hv_span : v ∈ vectorSpan ℝ (F j) := by
          have hy_span : y ∈ affineSpan ℝ (F j) :=
            subset_affineSpan ℝ (F j) ((intrinsicFrontier_eq_sdiff (hbody j).isClosed ▸ hy).1)
          have hys_span : y + hs • v ∈ affineSpan ℝ (F j) :=
            subset_affineSpan ℝ (F j) (intrinsicInterior_subset hv_int)
          have h1 : hs • v ∈ vectorSpan ℝ (F j) := by
            simpa using sub_mem_vectorSpan_of_mem_affineSpan hys_span hy_span
          have h2 := (vectorSpan ℝ (F j)).smul_mem hs⁻¹ h1
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hsp), one_smul] at h2
        obtain ⟨δ, hδpos, hball⟩ := exists_pos_forall_add_smul_mem_intrinsicInterior hint hv_span
        exact ⟨v, Finset.mem_coe.mp hvV, δ / 2, half_pos hδpos,
          hball (δ / 2) (by rw [abs_of_pos (half_pos hδpos)]; linarith)⟩
      · exact hVill x (by rw [intrinsicFrontier_eq_sdiff (hbody j).isClosed]; exact ⟨hx, hint⟩)
    · refine ⟨{0}, by simp [illuminationNumber, if_neg hfr], fun x hx => ?_⟩
      refine ⟨0, Finset.mem_singleton_self 0, 1, zero_lt_one, ?_⟩
      simp only [smul_zero, add_zero]
      by_contra hnot
      exact hfr ⟨x, by rw [intrinsicFrontier_eq_sdiff (hbody j).isClosed]; exact ⟨hx, hnot⟩⟩
  choose V hVcard hVill using hfactor
  let Vprod : Finset (∀ j : Fin r, Fin (m j) → ℝ) := Fintype.piFinset V
  have hVprod_card : Vprod.card = ∏ j : Fin r, illuminationNumber (F j) := by
    simp [Vprod, Fintype.card_piFinset, hVcard]
  have hVprod_ne : Vprod.Nonempty := by
    rw [← Finset.card_pos, hVprod_card]
    refine Finset.prod_pos fun j _ => ?_
    rw [← hVcard j]
    obtain ⟨p, hp⟩ := (hbody j).2.2
    obtain ⟨v, hv, _⟩ := hVill j p hp
    exact Finset.card_pos.mpr ⟨v, hv⟩
  rw [← hVprod_card]
  refine illuminationNumber_le_of_illuminates_body ?_ hVprod_ne
  intro x hx
  have hxK : x ∈ Set.pi Set.univ F := (intrinsicFrontier_eq_sdiff hprod_body.isClosed ▸ hx).1
  choose v hvV s hspos hsint using fun j => hVill j (x j) (hxK j (Set.mem_univ j))
  refine ⟨v, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr hvV), ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [intrinsicInterior_univ_pi hbody]
    intro j; exact Fin.elim0 j
  · let smin := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩) s
    have hsmin_pos : 0 < smin := (Finset.lt_inf'_iff _).mpr fun j _ => hspos j
    refine ⟨smin, hsmin_pos, ?_⟩
    rw [intrinsicInterior_univ_pi hbody]
    intro j _
    exact illuminatesBy_mono (hbody j).1 (hxK j (Set.mem_univ j)) (hspos j) (hsint j)
      hsmin_pos (Finset.inf'_le _ (Finset.mem_univ j))

/-- Cartesian product of pairwise antipodal sets is pairwise antipodal. -/
theorem areAntipodal_univ_pi {F : ∀ j : Fin r, Set (Fin (m j) → ℝ)}
    {x y : ∀ j : Fin r, Fin (m j) → ℝ}
    (hx : x ∈ Set.pi Set.univ F) (hy : y ∈ Set.pi Set.univ F)
    (hdiff : ∃ j : Fin r, AreAntipodal (F j) (x j) (y j)) :
    AreAntipodal (Set.pi Set.univ F) x y := by
  obtain ⟨j, _, _, ℓ, hℓ, hlt⟩ := hdiff
  refine ⟨hx, hy, ℓ.comp (LinearMap.proj j), ?_, hlt⟩
  intro z hz
  exact hℓ (z j) (hz j (Set.mem_univ j))

/-- Exact multiplicativity of illumination numbers in finite products whenever each factor
has an antipodal set matching its illumination number. -/
theorem illuminationNumber_univ_pi_eq_of_antipodal {F : ∀ j : Fin r, Set (Fin (m j) → ℝ)}
    (hbody : ∀ j, IsConvexBody (F j))
    (hant : ∀ j, ∃ A : Finset (Fin (m j) → ℝ),
      A.card = illuminationNumber (F j) ∧
      (∀ x ∈ A, x ∈ F j) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal (F j) x y)) :
    illuminationNumber (Set.pi Set.univ F) = ∏ j : Fin r, illuminationNumber (F j) := by
  classical
  have hupper := illuminationNumber_univ_pi_le hbody
  have hprod_body : IsConvexBody (Set.pi Set.univ F) :=
    ⟨convex_pi fun j _ => (hbody j).1, isCompact_univ_pi fun j => (hbody j).2.1,
      ⟨fun j => (hbody j).2.2.some, fun j _ => (hbody j).2.2.some_mem⟩⟩
  by_cases hdim : 1 ≤ affineDim (Set.pi Set.univ F)
  · choose A hAcard hAmem hAant using hant
    let Aprod : Finset (∀ j : Fin r, Fin (m j) → ℝ) := Fintype.piFinset A
    have hAprod_card : Aprod.card = ∏ j : Fin r, illuminationNumber (F j) := by
      simp [Aprod, Fintype.card_piFinset, hAcard]
    have hlower : ∏ j : Fin r, illuminationNumber (F j) ≤ illuminationNumber (Set.pi Set.univ F) := by
      rw [← hAprod_card]
      refine card_le_illuminationNumber_of_pairwise_antipodal hprod_body hdim Aprod ?_
      intro x hx y hy hxy
      have hxF : x ∈ Set.pi Set.univ F :=
        fun j _ => hAmem j (x j) (Fintype.mem_piFinset.mp hx j)
      have hyF : y ∈ Set.pi Set.univ F :=
        fun j _ => hAmem j (y j) (Fintype.mem_piFinset.mp hy j)
      have hex : ∃ j, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact areAntipodal_univ_pi hxF hyF ⟨j, hAant j (x j) (Fintype.mem_piFinset.mp hx j)
        (y j) (Fintype.mem_piFinset.mp hy j) hj⟩
    exact le_antisymm hupper hlower
  · have hdim0 : affineDim (Set.pi Set.univ F) = 0 := by omega
    have hbot : vectorSpan ℝ (Set.pi Set.univ F) = ⊥ := Submodule.finrank_eq_zero.mp hdim0
    have hsing : ∀ j, illuminationNumber (F j) = 1 := by
      intro j
      have hsub : ∀ x ∈ F j, ∀ y ∈ F j, x = y := by
        intro x hx y hy
        obtain ⟨p, hp⟩ := hprod_body.2.2
        have h1 : Function.update p j x ∈ Set.pi Set.univ F := by
          intro k _; by_cases hkj : k = j
          · subst hkj; simpa using hx
          · simpa [Function.update_of_ne hkj] using hp k (Set.mem_univ k)
        have h2 : Function.update p j y ∈ Set.pi Set.univ F := by
          intro k _; by_cases hkj : k = j
          · subst hkj; simpa using hy
          · simpa [Function.update_of_ne hkj] using hp k (Set.mem_univ k)
        have hv : Function.update p j x - Function.update p j y ∈
            vectorSpan ℝ (Set.pi Set.univ F) :=
          vsub_mem_vectorSpan ℝ h1 h2
        rw [hbot, Submodule.mem_bot] at hv
        have heq := sub_eq_zero.mp hv
        simpa using congrFun heq j
      obtain ⟨p, hp⟩ := (hbody j).2.2
      have hEq : F j = {p} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun y hy => hsub y hy p hp⟩
      rw [hEq, illuminationNumber, intrinsicFrontier_singleton]
      simp
    have hprod_eq : illuminationNumber (Set.pi Set.univ F) = 1 := by
      obtain ⟨p, hp⟩ := hprod_body.2.2
      have hEq : Set.pi Set.univ F = {p} := by
        refine Set.eq_singleton_iff_unique_mem.mpr ⟨hp, fun y hy => ?_⟩
        have hv : y - p ∈ vectorSpan ℝ (Set.pi Set.univ F) := vsub_mem_vectorSpan ℝ hy hp
        rw [hbot, Submodule.mem_bot] at hv
        exact sub_eq_zero.mp hv
      rw [hEq, illuminationNumber, intrinsicFrontier_singleton]
      simp
    simp [hprod_eq, hsing]

end Products

end SlabsIllumination
