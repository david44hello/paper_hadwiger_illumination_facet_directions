-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.CarriersCore
import Mathlib.Tactic

/-!
# Family U (`§§8, 11`): Equality Characterization for Theorem 1.6 and Simultaneous Omissions (`Theorem 1.10`)

Proves:
- `theorem_1_6_equality` (`\label{thm:omit}` equality, §8): `I(K) = 2^d ↔ IsAxisParallelBox K`,
  and when `c = 0 ∨ Y ⊆ A(C)`, `I(K) = 2^d ↔ K = centeredCube d`.
- `theorem_1_10_proof` (`\label{thm:many}`, §11): simultaneous multi-face omissions without doubling
  and pairwise nonadjacent missing-corner saving `≥ ⌈|Z|/2⌉`.
-/

@[expose] public section

noncomputable section
open scoped Classical
open Filter Topology

namespace SlabsIllumination

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

private lemma ce_corner_mem {d : ℕ} (v : Fin d → Bool) :
    centeredCorner v ∈ centeredCube d := by
  intro i
  cases h : v i <;> norm_num [centeredCorner, h]

private lemma ce_corner_injective {d : ℕ} :
    Function.Injective (@centeredCorner d) := by
  intro u v h
  funext i
  have hi := congrFun h i
  cases hu : u i <;> cases hv : v i <;>
    first | rfl | norm_num [centeredCorner, hu, hv] at hi

private lemma ce_cube_compact (d : ℕ) : IsCompact (centeredCube d) := by
  have heq : centeredCube d =
      Set.Icc (fun _ : Fin d => -(1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    · intro hx i
      exact ⟨hx.1 i, hx.2 i⟩
  rw [heq]
  exact isCompact_Icc

private lemma ce_cube_convex (d : ℕ) : Convex ℝ (centeredCube d) := by
  intro x hx y hy a b ha hb hab i
  change a * x i + b * y i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  exact (convex_Icc (-(1 / 2 : ℝ)) (1 / 2)) (hx i) (hy i) ha hb hab

private lemma ce_carrier_compact {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {Y : Set (Fin r → ℝ)} (hY : IsCompact Y) :
    IsCompact (carrierBody A Y) := by
  exact (ce_cube_compact d).inter_right
    (hY.isClosed.preimage A.continuous_of_finiteDimensional)

private lemma ce_carrier_convex {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {Y : Set (Fin r → ℝ)} (hY : Convex ℝ Y) :
    Convex ℝ (carrierBody A Y) := by
  intro x hx y hy a b ha hb hab
  refine ⟨ce_cube_convex d hx.1 hy.1 ha hb hab, ?_⟩
  change A (a • x + b • y) ∈ Y
  rw [map_add, map_smul, map_smul]
  exact hY hx.2 hy.2 ha hb hab

private lemma ce_face_closed {d : ℕ} (fix : Fin d → Option Bool) :
    IsClosed (centeredCubeFace fix) := by
  have heq : centeredCubeFace fix = centeredCube d ∩
      ⋂ i : Fin d, ⋂ b : Bool, ⋂ _ : fix i = some b,
        {x : Fin d → ℝ | x i = if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)} := by
    ext x
    simp [centeredCubeFace]
  rw [heq]
  apply (ce_cube_compact d).isClosed.inter
  refine isClosed_iInter fun i => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply i) continuous_const

private lemma ce_positive_eventually {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∃ t : ℝ, 0 < t ∧ P t := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t :=
    h.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  exact (hpos.and h').exists

private lemma ce_interior_bounds {d : ℕ} {K : Set (Fin d → ℝ)}
    {a b x : Fin d → ℝ}
    (hK : ∀ y ∈ K, ∀ i, y i ∈ Set.Icc (a i) (b i))
    (hx : x ∈ interior K) (i : Fin d) :
    a i < x i ∧ x i < b i := by
  let f : ℝ → Fin d → ℝ := fun t j => x j + t
  let g : ℝ → Fin d → ℝ := fun t j => x j - t
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hf0 : f 0 = x := by funext j; simp [f]
  have hg0 : g 0 = x := by funext j; simp [g]
  have hef : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ K := by
    apply hf.continuousAt.preimage_mem_nhds
    rw [hf0]
    exact mem_interior_iff_mem_nhds.mp hx
  have heg : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ K := by
    apply hg.continuousAt.preimage_mem_nhds
    rw [hg0]
    exact mem_interior_iff_mem_nhds.mp hx
  obtain ⟨t, ht, hft, hgt⟩ := ce_positive_eventually (hef.and heg)
  have h₁ := (hK _ hgt i).1
  have h₂ := (hK _ hft i).2
  change a i ≤ x i - t at h₁
  change x i + t ≤ b i at h₂
  constructor <;> linarith

private lemma ce_cube_interior_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ interior (centeredCube d) ↔
      ∀ i, -(1 / 2 : ℝ) < x i ∧ x i < 1 / 2 := by
  constructor
  · intro hx i
    exact ce_interior_bounds
      (a := fun _ => -(1 / 2 : ℝ)) (b := fun _ => (1 / 2 : ℝ))
      (fun _ hy => hy) hx i
  · intro hx
    let U : Set (Fin d → ℝ) :=
      ⋂ i : Fin d, (fun y : Fin d → ℝ => y i) ⁻¹' Set.Ioo (-(1 / 2 : ℝ)) (1 / 2)
    have hU : IsOpen U :=
      isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
    have hxU : x ∈ U := Set.mem_iInter.mpr fun i => hx i
    have hsub : U ⊆ centeredCube d := by
      intro y hy i
      have hi : y i ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) :=
        Set.mem_iInter.mp hy i
      exact ⟨hi.1.le, hi.2.le⟩
    exact interior_maximal hsub hU hxU

private lemma ce_interior_intrinsic {d : ℕ} {K : Set (Fin d → ℝ)}
    {x : Fin d → ℝ} (hx : x ∈ interior K) :
    x ∈ intrinsicInterior ℝ K := by
  let p : affineSpan ℝ K := ⟨x, subset_affineSpan ℝ K (interior_subset hx)⟩
  refine ⟨p, ?_, rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact continuous_subtype_val.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hx)

private lemma ce_combo_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Convex ℝ K) {x y : Fin d → ℝ}
    (hx : x ∈ K) (hy : y ∈ interior K)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1) :
    a • x + b • y ∈ interior K := by
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun z => b⁻¹ • (z - a • x)
  have hf : Continuous f := by unfold f; fun_prop
  have he : f (a • x + b • y) = y := by
    unfold f
    rw [add_comm, add_sub_cancel_right, inv_smul_smul₀ hb.ne']
  have hopen : IsOpen (f ⁻¹' interior K) := isOpen_interior.preimage hf
  have hsub : f ⁻¹' interior K ⊆ K := by
    intro z hz
    have hz' : f z ∈ K := interior_subset hz
    have hm := hK hx hz' ha hb.le hab
    have heq : a • x + b • f z = z := by
      unfold f
      rw [smul_inv_smul₀ hb.ne']
      abel
    rwa [heq] at hm
  apply interior_maximal hsub hopen
  change f (a • x + b • y) ∈ interior K
  rwa [he]

private lemma ce_cube_fill_aux {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Convex ℝ K) (s : Finset (Fin d)) (x : Fin d → ℝ)
    (hx : x ∈ centeredCube d)
    (hs : ∀ i ∉ s, x i = -(1 / 2 : ℝ) ∨ x i = 1 / 2)
    (hv : ∀ v : Fin d → Bool,
      (∀ i, (x i = -(1 / 2 : ℝ) ∨ x i = 1 / 2) →
        centeredCorner v i = x i) → centeredCorner v ∈ K) :
    x ∈ K := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    let v : Fin d → Bool := fun i => decide (x i = 1 / 2)
    have he : centeredCorner v = x := by
      funext i
      rcases hs i (Finset.notMem_empty _) with hi | hi
      · norm_num [centeredCorner, v, hi]
      · norm_num [centeredCorner, v, hi]
    have hm := hv v (fun i _ => congrFun he i)
    rwa [he] at hm
  | @insert i s hi ih =>
    by_cases hxi : x i = -(1 / 2 : ℝ) ∨ x i = 1 / 2
    · apply ih x hx _ hv
      intro j hj
      by_cases hji : j = i
      · subst j
        exact hxi
      · exact hs j (by simp [hji, hj])
    · let y := Function.update x i (-(1 / 2 : ℝ))
      let z := Function.update x i (1 / 2 : ℝ)
      have hy : y ∈ centeredCube d := by
        intro j
        by_cases hji : j = i
        · subst j
          norm_num [y]
        · simpa [y, hji] using hx j
      have hz : z ∈ centeredCube d := by
        intro j
        by_cases hji : j = i
        · subst j
          norm_num [z]
        · simpa [z, hji] using hx j
      have hyK : y ∈ K := by
        apply ih y hy
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp [y]
          · simpa [y, hji] using hs j (by simp [hji, hj])
        · intro v hv'
          apply hv v
          intro j hj
          have hji : j ≠ i := by
            rintro rfl
            exact hxi hj
          have hj' : y j = -(1 / 2 : ℝ) ∨ y j = 1 / 2 := by
            simpa [y, hji] using hj
          simpa [y, hji] using hv' j hj'
      have hzK : z ∈ K := by
        apply ih z hz
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp [z]
          · simpa [z, hji] using hs j (by simp [hji, hj])
        · intro v hv'
          apply hv v
          intro j hj
          have hji : j ≠ i := by
            rintro rfl
            exact hxi hj
          have hj' : z j = -(1 / 2 : ℝ) ∨ z j = 1 / 2 := by
            simpa [z, hji] using hj
          simpa [z, hji] using hv' j hj'
      have h₁ : 0 ≤ 1 / 2 - x i := sub_nonneg.mpr (hx i).2
      have h₂ : 0 ≤ x i + 1 / 2 := by linarith [(hx i).1]
      have hm := hK hyK hzK h₁ h₂ (by ring)
      have he : (1 / 2 - x i) • y + (x i + 1 / 2) • z = x := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [y, z]
          <;> ring
        · simp [y, z, hji]
          <;> ring
      rwa [he] at hm

private lemma ce_cube_fill {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Convex ℝ K)
    (hv : ∀ v : Fin d → Bool, centeredCorner v ∈ K) :
    centeredCube d ⊆ K := by
  intro x hx
  exact ce_cube_fill_aux hK Finset.univ x hx
    (by intro i hi; simp at hi) (fun v _ => hv v)

private lemma ce_singleton_face {d : ℕ} (v : Fin d → Bool) :
    centeredCubeFace (fun i => some (v i)) = {centeredCorner v} := by
  ext x
  constructor
  · intro hx
    apply Set.mem_singleton_iff.mpr
    funext i
    exact hx.2 i (v i) rfl
  · intro hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨ce_corner_mem v, ?_⟩
    intro i b hb
    have he : v i = b := Option.some.inj hb
    simp [centeredCorner, he]

private lemma ce_missing_corner {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : Convex ℝ K) (hsub : K ⊆ centeredCube d)
    (hne : K ≠ centeredCube d) :
    ∃ v : Fin d → Bool, centeredCorner v ∉ K := by
  by_contra! h
  exact hne (Set.Subset.antisymm hsub (ce_cube_fill hK h))

private def ce_diag {d : ℕ} (l : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := l i * x i
  map_add' x y := by
    funext i
    simp [mul_add]
  map_smul' a x := by
    funext i
    simp
    <;> ring

private def ce_affine {d : ℕ} (p l : Fin d → ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) where
  toFun x := p + ce_diag l x
  linear := ce_diag l
  map_vadd' x y := by
    simp [vadd_eq_add, add_assoc, add_comm, add_left_comm]

private lemma ce_affine_apply {d : ℕ} (p l x : Fin d → ℝ) (i : Fin d) :
    ce_affine p l x i = p i + l i * x i := rfl

private lemma ce_affine_injective {d : ℕ} (p l : Fin d → ℝ)
    (hl : ∀ i, l i ≠ 0) :
    Function.Injective (ce_affine p l) := by
  intro x y he
  funext i
  have hi := congrFun he i
  rw [ce_affine_apply, ce_affine_apply] at hi
  exact mul_left_cancel₀ (hl i) (add_left_cancel hi)

private lemma ce_box_number {d : ℕ} {K : Set (Fin d → ℝ)}
    (hint : (interior K).Nonempty) (hbox : IsAxisParallelBox K) :
    illuminationNumber K = 2 ^ d := by
  obtain ⟨a, b, hK⟩ := hbox
  obtain ⟨x, hx⟩ := hint
  have hb : ∀ i, a i < b i := by
    intro i
    have hi := ce_interior_bounds
      (a := a) (b := b) (K := K)
      (by rw [hK]; exact fun _ hy => hy) hx i
    exact hi.1.trans hi.2
  let l : Fin d → ℝ := fun i => b i - a i
  have hl : ∀ i, 0 < l i := fun i => sub_pos.mpr (hb i)
  let e := ce_affine a l
  have hinj : Function.Injective e :=
    ce_affine_injective a l (fun i => (hl i).ne')
  have him : e '' unitCube d = K := by
    rw [hK]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩ i
      change a i + l i * u i ∈ Set.Icc (a i) (b i)
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (hl i).le (hu i).1)
      · have ht := mul_le_mul_of_nonneg_left (hu i).2 (hl i).le
        dsimp [l] at ht ⊢
        linarith
    · intro hy
      let u : Fin d → ℝ := fun i => (y i - a i) / l i
      refine ⟨u, ?_, ?_⟩
      · intro i
        constructor
        · exact div_nonneg (sub_nonneg.mpr (hy i).1) (hl i).le
        · apply (div_le_iff₀ (hl i)).mpr
          dsimp [l]
          linarith [(hy i).2]
      · funext i
        change a i + l i * ((y i - a i) / l i) = y i
        rw [mul_div_cancel₀ _ (hl i).ne']
        ring
  calc
    illuminationNumber K = illuminationNumber (e '' unitCube d) :=
      congrArg illuminationNumber him.symm
    _ = illuminationNumber (unitCube d) :=
      illuminationNumber_image_of_injOn e hinj.injOn
    _ = 2 ^ d := illuminationNumber_unitCube d

private lemma ce_centered_number (d : ℕ) :
    illuminationNumber (centeredCube d) = 2 ^ d := by
  apply ce_box_number
  · refine ⟨0, ce_cube_interior_iff.mpr ?_⟩
    intro i
    norm_num
  · exact ⟨fun _ => -(1 / 2 : ℝ), fun _ => (1 / 2 : ℝ), rfl⟩

private lemma ce_special_equality {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (hcond : c = 0 ∨ Y ⊆ A '' centeredCube d) :
    illuminationNumber (carrierBody A Y) = 2 ^ d ↔
      carrierBody A Y = centeredCube d := by
  constructor
  · intro heq
    by_contra hne
    obtain ⟨v, hv⟩ := ce_missing_corner (ce_carrier_convex A hYconv)
      (fun _ hx => hx.1) hne
    let fix : Fin d → Option Bool := fun i => some (v i)
    have hd : Disjoint (carrierBody A Y) (centeredCubeFace fix) := by
      rw [show centeredCubeFace fix = {centeredCorner v} from ce_singleton_face v]
      exact Set.disjoint_singleton_right.mpr hv
    have hs : ∀ i, (fix i).isSome →
        c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d ∧
        c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d :=
      fun i _ => shift_cond_of_zero_or_subset hr hrd A hSurj Y c hbase hcond i
    have hle := (theorem_1_6_omit hr hrd A hSurj Y hYcomp hYconv hYint
      c hc hbase fix hd hs).2
    have hp : 0 < (2 : ℕ) ^ d := by positivity
    have hq : 0 < (2 : ℕ) ^ faceFreeDim fix := by positivity
    omega
  · intro he
    rw [he]
    exact ce_centered_number d

private def ce_supported {d : ℕ} (B : Finset (Fin d)) (x : Fin d → ℝ) : Prop :=
  ∀ i ∉ B, x i = 0

private def ce_indep {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d)) : Prop :=
  ∀ x, ce_supported B x → A x = 0 → x = 0

private lemma ce_expand {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (B : Finset (Fin d)) (x : Fin d → ℝ) (hx : ce_supported B x) :
    A x = ∑ i ∈ B, x i • linCol A i := by
  have he : x = ∑ i ∈ B, x i • Pi.single i (1 : ℝ) := by
    funext j
    rw [Finset.sum_apply]
    by_cases hj : j ∈ B
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · exact fun h => (h hj).elim
    · rw [hx j hj]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hji : j ≠ i := by
        rintro rfl
        exact hj hi
      simp [Pi.single_eq_of_ne hji]
  calc
    A x = A (∑ i ∈ B, x i • Pi.single i (1 : ℝ)) := congrArg A he
    _ = ∑ i ∈ B, x i • linCol A i := by simp [linCol, map_sum]

private def ce_embed {d : ℕ} (B : Finset (Fin d)) :
    (B → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun t i := if hi : i ∈ B then t ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ B <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ B <;> simp [hi]

private lemma ce_embed_apply {d : ℕ} (B : Finset (Fin d))
    (t : B → ℝ) (i : B) :
    ce_embed B t i.1 = t i := by
  simp [ce_embed, i.2]

private lemma ce_embed_supported {d : ℕ} (B : Finset (Fin d)) (t : B → ℝ) :
    ce_supported B (ce_embed B t) := by
  intro i hi
  simp [ce_embed, hi]

private lemma ce_embed_inj {d : ℕ} (B : Finset (Fin d)) :
    Function.Injective (ce_embed B) := by
  intro t u h
  funext i
  have hi := congrFun h i.1
  rwa [ce_embed_apply, ce_embed_apply] at hi

private lemma ce_embed_sum {d : ℕ} (B : Finset (Fin d)) (t : B → ℝ) :
    ce_embed B t = ∑ i : B, t i • Pi.single i.1 (1 : ℝ) := by
  funext j
  rw [Finset.sum_apply]
  by_cases hj : j ∈ B
  · let k : B := ⟨j, hj⟩
    rw [Finset.sum_eq_single k]
    · simp [ce_embed, hj, k]
    · intro i _ hik
      have hji : j ≠ i.1 := by
        intro he
        apply hik
        exact Subtype.ext he.symm
      simp [Pi.single_eq_of_ne hji]
    · simp
  · have hz : ce_embed B t j = 0 := ce_embed_supported B t j hj
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hji : j ≠ i.1 := by
      intro he
      exact hj (he.symm ▸ i.2)
    simp [Pi.single_eq_of_ne hji]

private lemma ce_basis_of_maximal {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A)
    (B : Finset (Fin d)) (hB : ce_indep A B)
    (hmax : ∀ i ∉ B, ¬ ce_indep A (insert i B)) :
    IsColumnBasis A B ∧
      Function.Bijective (A.comp (ce_embed B)) := by
  have hinj : Function.Injective (A.comp (ce_embed B)) := by
    intro x y h
    apply ce_embed_inj B
    apply sub_eq_zero.mp
    apply hB
    · intro i hi
      simp [ce_embed_supported B x i hi, ce_embed_supported B y i hi]
    · rw [map_sub]
      exact sub_eq_zero.mpr h
  have hcol : ∀ i : Fin d, ∃ x : Fin d → ℝ,
      ce_supported B x ∧ A x = linCol A i := by
    intro i
    by_cases hi : i ∈ B
    · refine ⟨Pi.single i 1, ?_, rfl⟩
      intro j hj
      have hji : j ≠ i := by
        rintro rfl
        exact hj hi
      exact Pi.single_eq_of_ne hji _
    · have hdep := hmax i hi
      unfold ce_indep at hdep
      push_neg at hdep
      obtain ⟨x, hx, hAx, hne⟩ := hdep
      have hxi : x i ≠ 0 := by
        intro hzero
        apply hne
        apply hB x _ hAx
        intro j hj
        by_cases hji : j = i
        · simpa [hji] using hzero
        · exact hx j (by simp [hji, hj])
      refine ⟨Pi.single i 1 - (x i)⁻¹ • x, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          simp [hxi]
        · have hz := hx j (by simp [hji, hj])
          simp [Pi.single_eq_of_ne hji, hz]
      · rw [map_sub, map_smul, hAx, smul_zero, sub_zero]
        rfl
  have hsur : Function.Surjective (A.comp (ce_embed B)) := by
    intro y
    obtain ⟨x, rfl⟩ := hSurj y
    choose u hu hAu using hcol
    let z : Fin d → ℝ := ∑ i : Fin d, x i • u i
    have hzs : ce_supported B z := by
      intro j hj
      unfold z
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro i _
      simp [hu i j hj]
    have hzA : A z = A x := by
      unfold z
      rw [map_sum, ce_expand A Finset.univ x
        (by intro i hi; simp at hi)]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hAu]
    let t : B → ℝ := fun i => z i.1
    have he : ce_embed B t = z := by
      funext i
      by_cases hi : i ∈ B
      · simp [ce_embed, t, hi]
      · simp [ce_embed, hi, hzs i hi]
    refine ⟨t, ?_⟩
    change A (ce_embed B t) = A x
    rwa [he]
  have hbij := And.intro hinj hsur
  let e := LinearEquiv.ofBijective (A.comp (ce_embed B)) hbij
  have hcard : B.card = r := by
    have h := e.finrank_eq
    simpa using h
  refine ⟨⟨hcard, ?_⟩, hbij⟩
  rw [Fintype.linearIndependent_iff]
  intro t ht i
  have he : (A.comp (ce_embed B)) t = 0 := by
    change A (ce_embed B t) = 0
    rw [ce_embed_sum, map_sum]
    simpa [linCol] using ht
  have ht0 : t = 0 := hinj (he.trans (map_zero _).symm)
  exact congrFun ht0 i

private lemma ce_extend_basis {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A)
    (U : Finset (Fin d)) (hU : ce_indep A U) :
    ∃ B : Finset (Fin d), U ⊆ B ∧ IsColumnBasis A B ∧
      Function.Bijective (A.comp (ce_embed B)) := by
  let T := Finset.univ.filter fun B : Finset (Fin d) => U ⊆ B ∧ ce_indep A B
  have hUT : U ∈ T := by simp [T, hU]
  obtain ⟨B, hBT, hmax⟩ := Finset.exists_max_image T Finset.card ⟨U, hUT⟩
  obtain ⟨hUB, hB⟩ := (Finset.mem_filter.mp hBT).2
  have hm : ∀ i ∉ B, ¬ ce_indep A (insert i B) := by
    intro i hi hind
    have hsub : U ⊆ insert i B := hUB.trans (Finset.subset_insert _ _)
    have ht : insert i B ∈ T := by simp [T, hsub, hind]
    have hle := hmax _ ht
    rw [Finset.card_insert_of_notMem hi] at hle
    omega
  exact ⟨B, hUB, ce_basis_of_maximal A hSurj B hB hm⟩

private lemma ce_exists_basis {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A) :
    ∃ B : Finset (Fin d), IsColumnBasis A B ∧
      Function.Bijective (A.comp (ce_embed B)) := by
  have h : ce_indep A ∅ := by
    intro x hx _
    funext i
    exact hx i (Finset.notMem_empty _)
  obtain ⟨B, _, hB⟩ := ce_extend_basis A hSurj ∅ h
  exact ⟨B, hB⟩

private lemma ce_center_interior {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hbase : BasisBoxContained A Y c) :
    c ∈ interior Y := by
  obtain ⟨B, hB, hbij⟩ := ce_exists_basis A hSurj
  let e := LinearEquiv.ofBijective (A.comp (ce_embed B)) hbij
  let f : (Fin r → ℝ) → Fin d → ℝ :=
    fun y => ce_embed B (e.symm (y - c))
  have hf : Continuous f := by
    have h₁ := (ce_embed B).continuous_of_finiteDimensional
    have h₂ := e.symm.toLinearMap.continuous_of_finiteDimensional
    exact h₁.comp (h₂.comp (continuous_id.sub continuous_const))
  have hfc : f c = 0 := by simp [f]
  have hzero : (0 : Fin d → ℝ) ∈ interior (centeredCube d) := by
    rw [ce_cube_interior_iff]
    intro i
    norm_num
  have hsub : f ⁻¹' interior (centeredCube d) ⊆ Y := by
    intro y hy
    have hfy : f y ∈ centeredCube d := interior_subset hy
    have hsup : ce_supported B (f y) := ce_embed_supported B _
    have hAy : A (f y) = y - c := e.apply_symm_apply (y - c)
    have hb : A (f y) ∈ basisBox A B := by
      refine ⟨f y, ?_, ce_expand A B _ hsup⟩
      intro i _
      exact abs_le.mpr (hfy i)
    have hm := hbase B hB _ hb
    rw [one_smul, hAy] at hm
    simpa [add_comm] using hm
  apply interior_maximal hsub (isOpen_interior.preimage hf)
  change f c ∈ interior (centeredCube d)
  rwa [hfc]

private lemma ce_carrier_interior {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hbase : BasisBoxContained A Y c)
    {z : Fin d → ℝ} (hz : z ∈ interior (centeredCube d)) (hAz : A z = c) :
    z ∈ interior (carrierBody A Y) := by
  have hcy := ce_center_interior A hSurj hbase
  have hpre : z ∈ interior (A ⁻¹' Y) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply A.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
    rw [hAz]
    exact mem_interior_iff_mem_nhds.mp hcy
  rw [carrierBody, interior_inter]
  exact ⟨hz, hpre⟩

private lemma ce_diag_column {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (l : Fin d → ℝ) (i : Fin d) :
    linCol (A.comp (ce_diag l)) i = l i • linCol A i := by
  have he : ce_diag l (Pi.single i 1) = l i • Pi.single i (1 : ℝ) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [ce_diag]
    · simp [ce_diag, Pi.single_eq_of_ne hji]
  unfold linCol
  rw [LinearMap.comp_apply, he, map_smul]

private lemma ce_diag_basis {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (l : Fin d → ℝ)
    (hl : ∀ i, l i ≠ 0) {B : Finset (Fin d)}
    (hB : IsColumnBasis (A.comp (ce_diag l)) B) :
    IsColumnBasis A B := by
  refine ⟨hB.1, ?_⟩
  have hli := hB.2
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro t ht i
  have hz : ∑ j : B, (t j / l j.1) • linCol (A.comp (ce_diag l)) j.1 = 0 := by
    calc
      _ = ∑ j : B, t j • linCol A j.1 := by
        apply Finset.sum_congr rfl
        intro j _
        rw [ce_diag_column, smul_smul, div_mul_cancel₀ _ (hl j.1)]
      _ = 0 := ht
  have hi := hli (fun j => t j / l j.1) hz i
  exact (div_eq_zero_iff.mp hi).resolve_right (hl i.1)

private lemma ce_diag_base {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hbase : BasisBoxContained A Y c)
    (p l : Fin d → ℝ) (hl : ∀ i, l i ≠ 0) (hle : ∀ i, |l i| ≤ 1) :
    BasisBoxContained (A.comp (ce_diag l))
      ((fun y => y + A p) ⁻¹' Y) (c - A p) := by
  intro B hB z hz
  obtain ⟨t, ht, rfl⟩ := hz
  have hb := ce_diag_basis A l hl hB
  have hm : (∑ i ∈ B, t i • linCol (A.comp (ce_diag l)) i) ∈ basisBox A B := by
    refine ⟨fun i => t i * l i, ?_, ?_⟩
    · intro i hi
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hle i) (abs_nonneg _)).trans
        (by simpa using ht i hi)
    · apply Finset.sum_congr rfl
      intro i _
      rw [ce_diag_column, smul_smul]
  have h := hbase B hb _ hm
  change c - A p + (1 : ℝ) •
    (∑ i ∈ B, t i • linCol (A.comp (ce_diag l)) i) + A p ∈ Y
  convert h using 1
  abel

private lemma ce_face_depart_count {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (fix : Fin d → Option Bool)
    (hfix : ∀ i b, fix i = some b →
      ∀ δ : ℝ, 0 < δ → ∃ z ∈ interior (centeredCube d),
        A z = c ∧ (if b then z i else -z i) > -δ)
    (v : Fin d → Bool) (hv : cornerOnFace fix v)
    (D : (Fin d → Bool) → Fin d → ℝ)
    (hD : ∀ x ∈ carrierBody A Y ∩ centeredCubeFace fix,
      ∃ u : Fin d → Bool, cornerOnFace fix u ∧ u ≠ v ∧
        ∃ s : ℝ, 0 < s ∧ x + s • D u ∈ interior (carrierBody A Y)) :
    illuminationNumber (carrierBody A Y) < 2 ^ d := by
  let K := carrierBody A Y
  let U : Set (Fin d → ℝ) :=
    ⋃ u : Fin d → Bool, ⋃ _ : cornerOnFace fix u, ⋃ _ : u ≠ v,
      ⋃ s : ℝ, ⋃ _ : 0 < s,
        (fun x => x + s • D u) ⁻¹' interior K
  have hU : IsOpen U := by
    refine isOpen_iUnion fun u => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_iUnion fun s => isOpen_iUnion fun _ => ?_
    exact isOpen_interior.preimage (continuous_id.add continuous_const)
  let X := K \ U
  have hXcomp : IsCompact X :=
    (ce_carrier_compact A hYcomp).inter_right hU.isClosed_compl
  have hXsub : X ⊆ K := fun _ hx => hx.1
  have hXd : Disjoint X (centeredCubeFace fix) := by
    rw [Set.disjoint_left]
    intro x hx hf
    obtain ⟨u, hu, huv, s, hs, hm⟩ := hD x ⟨hx.1, hf⟩
    apply hx.2
    exact Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨hu,
      Set.mem_iUnion.mpr ⟨huv, Set.mem_iUnion.mpr ⟨s,
        Set.mem_iUnion.mpr ⟨hs, hm⟩⟩⟩⟩⟩
  obtain ⟨w, _, hw⟩ := lemma_7_1_depart hr hrd A hSurj Y hYcomp hYconv hYint
    c hc hbase fix hfix X hXcomp hXsub hXd
  let W : (Fin d → Bool) → Fin d → ℝ :=
    fun u => if h : cornerOnFace fix u then D u else w ⟨u, h⟩
  let T := (Finset.univ : Finset (Fin d → Bool)).erase v
  let V := T.image W
  have hill : Illuminates K (V : Set (Fin d → ℝ)) := by
    intro x hx
    have hxK : x ∈ K := by
      rw [intrinsicFrontier_eq_sdiff (ce_carrier_compact A hYcomp).isClosed] at hx
      exact hx.1
    by_cases hxU : x ∈ U
    · simp only [U, Set.mem_iUnion, Set.mem_preimage] at hxU
      obtain ⟨u, hu, huv, s, hs, hm⟩ := hxU
      refine ⟨W u, Finset.mem_image.mpr ⟨u, ?_, rfl⟩, s, hs, ?_⟩
      · simp [T, huv]
      · rw [show W u = D u by simp [W, hu]]
        exact ce_interior_intrinsic hm
    · obtain ⟨u, hu⟩ := hw x ⟨⟨hxK, hxU⟩, hx⟩
      have huv : u.1 ≠ v := by
        intro he
        exact u.2 (he.symm ▸ hv)
      refine ⟨W u.1, Finset.mem_image.mpr ⟨u.1, ?_, rfl⟩, ?_⟩
      · simp [T, huv]
      · simpa [W, u.2] using hu
  have hcard : T.card = 2 ^ d - 1 := by
    rw [show T = Finset.univ.erase v from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp [Fintype.card_fun]
  have hd : 1 ≤ d := hr.trans hrd
  have hpow : 1 < (2 : ℕ) ^ d := one_lt_pow₀ (by decide) (by omega)
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  have hV : V.Nonempty := hT.image W
  have hle := illuminationNumber_le_of_illuminates_body hill hV
  have him : V.card ≤ T.card := Finset.card_image_le
  change illuminationNumber K < 2 ^ d
  omega

private def ce_low (d : ℕ) : Fin d → ℝ := fun _ => -(1 / 2 : ℝ)

private def ce_word {d : ℕ} (T : Finset (Fin d)) : Fin d → Bool :=
  fun i => decide (i ∈ T)

private def ce_cut {d : ℕ} (T : Finset (Fin d)) : Fin d → Option Bool :=
  fun i => if i ∈ T then none else some false

private lemma ce_cut_fixed {d : ℕ} (T : Finset (Fin d)) :
    ∀ i b, ce_cut T i = some b → b = false := by
  intro i b h
  unfold ce_cut at h
  split at h
  · contradiction
  · exact (Option.some.inj h).symm

private lemma ce_cut_word {d : ℕ} {T U : Finset (Fin d)}
    (h : U ⊆ T) : cornerOnFace (ce_cut T) (ce_word U) := by
  intro i b hb
  have hi : i ∉ T := by
    intro hi
    simp [ce_cut, hi] at hb
  have hiU : i ∉ U := fun hu => hi (h hu)
  rw [ce_cut_fixed T i b hb]
  simp [ce_word, hiU]

private lemma ce_cut_out {d : ℕ} {T : Finset (Fin d)}
    {x : Fin d → ℝ} (hx : x ∈ centeredCubeFace (ce_cut T)) :
    ∀ i ∉ T, x i = -(1 / 2 : ℝ) := by
  intro i hi
  exact hx.2 i false (by simp [ce_cut, hi])

private lemma ce_word_support {d : ℕ} (v : Fin d → Bool) :
    ce_word (Finset.univ.filter fun i : Fin d => v i = true) = v := by
  funext i
  cases hi : v i <;> simp [ce_word, hi]

private lemma ce_ray_mix {d : ℕ} (b D y : Fin d → ℝ)
    (t k : ℝ) (hp : 0 < 1 + t * k) :
    (1 / (1 + t * k)) • (b + t • D) + (t * k / (1 + t * k)) • y =
      b + (t / (1 + t * k)) • (D + k • (y - b)) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  <;> ring

private lemma ce_positive_ray {d : ℕ} {K : Set (Fin d → ℝ)}
    (hconv : Convex ℝ K) (hb : ce_low d ∈ K)
    (hint : (interior K).Nonempty)
    (haxes : ∀ i : Fin d, ∃ y ∈ K ∩ centeredCubeFace (ce_cut {i}),
      -(1 / 2 : ℝ) < y i)
    (D : Fin d → ℝ) (hD : ∀ i, 0 < D i) :
    ∃ s : ℝ, 0 < s ∧ ce_low d + s • D ∈ interior K := by
  obtain ⟨q, hq⟩ := hint
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i : Fin d,
      0 < D i - ε * (q i - ce_low d i) := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun ε : ℝ => D i - ε * (q i - ce_low d i)) := by
      fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hD i))
  obtain ⟨ε, hε, hsmall⟩ := ce_positive_eventually hev
  let E := D - ε • (q - ce_low d)
  have hE : ∀ i, 0 < E i := hsmall
  have haux : ∀ T : Finset (Fin d), ∃ t : ℝ, 0 < t ∧
      ce_low d + t • (fun j => if j ∈ T then E j else 0) ∈ K := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, zero_lt_one, ?_⟩
      have he : (fun j : Fin d => if j ∈ (∅ : Finset (Fin d)) then E j else 0) =
          (0 : Fin d → ℝ) := by
        funext j
        simp
      rw [he, smul_zero, add_zero]
      exact hb
    | @insert i T hi ih =>
      obtain ⟨t, ht, htK⟩ := ih
      obtain ⟨y, hy, hyi⟩ := haxes i
      let F : Fin d → ℝ := fun j => if j ∈ T then E j else 0
      let k := E i / (y i - ce_low d i)
      have hden : 0 < y i - ce_low d i := sub_pos.mpr hyi
      have hk : 0 < k := div_pos (hE i) hden
      have hp : 0 < 1 + t * k := by positivity
      have hm := hconv htK hy.1
        (show 0 ≤ 1 / (1 + t * k) by positivity)
        (show 0 ≤ t * k / (1 + t * k) by positivity)
        (by field_simp <;> ring)
      have he : F + k • (y - ce_low d) =
          (fun j => if j ∈ insert i T then E j else 0) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
            F, if_neg hi, zero_add, Finset.mem_insert_self, ↓reduceIte]
          exact div_mul_cancel₀ _ hden.ne'
        · have hyj : y j = ce_low d j :=
            ce_cut_out hy.2 j (by simp [hji])
          simp [F, hji, hyj]
      rw [ce_ray_mix (ce_low d) F y t k hp, he] at hm
      exact ⟨t / (1 + t * k), by positivity, hm⟩
  obtain ⟨t, ht, htK⟩ := haux Finset.univ
  have htK' : ce_low d + t • E ∈ K := by simpa using htK
  have hp : 0 < 1 + t * ε := by positivity
  have hm := ce_combo_interior hconv htK' hq
    (show 0 ≤ 1 / (1 + t * ε) by positivity)
    (show 0 < t * ε / (1 + t * ε) by positivity)
    (by field_simp <;> ring)
  have he : E + ε • (q - ce_low d) = D := sub_add_cancel _ _
  rw [ce_ray_mix (ce_low d) E q t ε hp, he] at hm
  exact ⟨t / (1 + t * ε), by positivity, hm⟩

private lemma ce_edge_light {d : ℕ} {K : Set (Fin d → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsub : K ⊆ centeredCube d)
    (hb : ce_low d ∈ K)
    (haxes : ∀ i : Fin d, ∃ y ∈ K ∩ centeredCubeFace (ce_cut {i}),
      -(1 / 2 : ℝ) < y i)
    (hend : ∀ i : Fin d, (∃ x ∈ K, x i = -(1 / 2 : ℝ)) ∧
      (∃ x ∈ K, x i = 1 / 2))
    (i : Fin d) (hmiss : centeredCorner (ce_word {i}) ∉ K) :
    ∃ D : Fin d → ℝ, ∀ x ∈ K ∩ centeredCubeFace (ce_cut {i}),
      ∃ s : ℝ, 0 < s ∧ x + s • D ∈ interior K := by
  let H := K ∩ centeredCubeFace (ce_cut {i})
  have hH : IsCompact H := hcomp.inter_right (ce_face_closed _)
  obtain ⟨w, hw, hwi⟩ := haxes i
  obtain ⟨y, hy, hmax⟩ :=
    hH.exists_isMaxOn ⟨w, hw⟩ (continuous_apply i).continuousOn
  have hylo : -(1 / 2 : ℝ) < y i := hwi.trans_le (hmax hw)
  have hyhi : y i < 1 / 2 := by
    apply lt_of_le_of_ne (hsub hy.1 i).2
    intro he
    have heq : y = centeredCorner (ce_word {i}) := by
      funext j
      by_cases hji : j = i
      · subst j
        simpa [centeredCorner, ce_word] using he
      · have hj := ce_cut_out hy.2 j (by simp [hji])
        simpa [centeredCorner, ce_word, hji] using hj
    exact hmiss (heq ▸ hy.1)
  obtain ⟨m, hm, hmi⟩ := (hend i).2
  obtain ⟨z, hz⟩ := hint
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), y i < (1 - t) * m i + t * z i := by
    have hc : Continuous (fun t : ℝ => (1 - t) * m i + t * z i) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa [hmi] using hyhi))
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := gt_mem_nhds zero_lt_one
  obtain ⟨t, ht, ht', hgt⟩ := ce_positive_eventually (hsmall.and hev)
  let q := (1 - t) • m + t • z
  have hq : q ∈ interior K :=
    ce_combo_interior hconv hm hz (sub_nonneg.mpr ht'.le) ht (by ring)
  have hqi : y i < q i := hgt
  let D := q - y
  have hD : ∀ j, 0 < D j := by
    intro j
    change 0 < q j - y j
    apply sub_pos.mpr
    by_cases hji : j = i
    · subst j
      exact hqi
    · rw [ce_cut_out hy.2 j (by simp [hji])]
      exact (ce_interior_bounds
        (a := fun _ => -(1 / 2 : ℝ)) (b := fun _ => (1 / 2 : ℝ))
        (fun _ hx => hsub hx) hq j).1
  refine ⟨D, ?_⟩
  intro x hx
  by_cases hxb : x = ce_low d
  · rw [hxb]
    exact ce_positive_ray hconv hb ⟨z, hz⟩ haxes D hD
  have hxi : -(1 / 2 : ℝ) < x i := by
    apply lt_of_le_of_ne (hsub hx.1 i).1
    intro he
    apply hxb
    funext j
    by_cases hji : j = i
    · subst j
      exact he.symm
    · exact ce_cut_out hx.2 j (by simp [hji])
  let s := (x i + 1 / 2) / (y i + 1 / 2)
  have hden : 0 < y i + 1 / 2 := by linarith
  have hs : 0 < s := div_pos (by linarith) hden
  have hs' : s ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    have hxy : x i ≤ y i := hmax hx
    linarith
  have hsi : s * (y i + 1 / 2) = x i + 1 / 2 :=
    div_mul_cancel₀ _ hden.ne'
  have hm' := ce_combo_interior hconv hb hq
    (sub_nonneg.mpr hs') hs (by ring)
  have he : x + s • D = (1 - s) • ce_low d + s • q := by
    funext j
    change x j + s * (q j - y j) = (1 - s) * (-(1 / 2 : ℝ)) + s * q j
    by_cases hji : j = i
    · subst j
      linarith
    · rw [ce_cut_out hx.2 j (by simp [hji]),
        ce_cut_out hy.2 j (by simp [hji])]
      ring
  exact ⟨s, hs, he.symm ▸ hm'⟩

private lemma ce_cap_lights {d : ℕ} {K : Set (Fin d → ℝ)}
    (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsub : K ⊆ centeredCube d)
    (hb : ce_low d ∈ K)
    (T : Finset (Fin d))
    (hmiss : centeredCorner (ce_word T) ∉ K)
    (htwo : ∀ i ∈ T, ∃ j ∈ T, j ≠ i)
    (hfull : ∀ y ∈ centeredCube d, (∀ i ∉ T, y i = -(1 / 2 : ℝ)) →
      ∀ j ∈ T, y j = -(1 / 2 : ℝ) → y ∈ K) :
    ∃ D : (Fin d → Bool) → Fin d → ℝ,
      ∀ x ∈ K ∩ centeredCubeFace (ce_cut T),
        ∃ u : Fin d → Bool, cornerOnFace (ce_cut T) u ∧ u ≠ ce_word T ∧
          ∃ s : ℝ, 0 < s ∧ x + s • D u ∈ interior K := by
  obtain ⟨q, hq⟩ := hint
  let a := centeredCorner (ce_word T)
  have hc : Continuous (fun x : Fin d → ℝ => ‖x - a‖) :=
    (continuous_id.sub continuous_const).norm
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hcomp.exists_isMinOn ⟨ce_low d, hb⟩ hc.continuousOn
  have hpos : 0 < ‖x₀ - a‖ := by
    apply norm_pos_iff.mpr
    intro he
    have heq : x₀ = a := sub_eq_zero.mp he
    have haK : a ∈ K := heq ▸ hx₀
    exact hmiss haK
  let δ := min (1 / 4 : ℝ) (‖x₀ - a‖ / 4)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1 / 4 := min_le_left _ _
  have hgap : 2 * δ < ‖x₀ - a‖ := by
    have hle : δ ≤ ‖x₀ - a‖ / 4 := min_le_right _ _
    linarith
  let F : (Fin d → Bool) → Fin d → ℝ := fun u i =>
    if i ∈ T then (if u i then -1 else δ) else 0
  let o : Fin d → Bool := fun _ => false
  let D : (Fin d → Bool) → Fin d → ℝ := fun u =>
    if u = o then q - ce_low d else F u + δ • (q - ce_low d)
  refine ⟨D, ?_⟩
  intro x hx
  have hxc := hsub hx.1
  have hout := ce_cut_out hx.2
  have hex : ∃ i ∈ T, x i + 2 * δ < 1 / 2 := by
    by_contra! h
    have hn : ‖x - a‖ ≤ 2 * δ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * δ)).mpr
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply]
      by_cases hi : i ∈ T
      · have hai : a i = 1 / 2 := by simp [a, centeredCorner, ce_word, hi]
        rw [hai, abs_le]
        constructor <;> linarith [h i hi, (hxc i).2]
      · have hai : a i = -(1 / 2 : ℝ) := by
          simp [a, centeredCorner, ce_word, hi]
        rw [hai, hout i hi, sub_self, abs_zero]
        positivity
    have hlow : ‖x₀ - a‖ ≤ ‖x - a‖ := hmin hx.1
    linarith
  obtain ⟨i, hi, hix⟩ := hex
  by_cases hbottom : x = ce_low d
  · have ho : cornerOnFace (ce_cut T) o := by
      intro j b hj
      exact (ce_cut_fixed T j b hj).symm
    have hone : o ≠ ce_word T := by
      intro he
      have he' := congrFun he i
      simp [o, ce_word, hi] at he'
    refine ⟨o, ho, hone, 1, zero_lt_one, ?_⟩
    rw [hbottom]
    simpa [D] using hq
  have hpair : ∃ l ∈ T, x l + 2 * δ < 1 / 2 ∧
      ∃ j ∈ T, j ≠ l ∧ -(1 / 2 : ℝ) < x j := by
    by_cases h : ∃ j ∈ T, j ≠ i ∧ -(1 / 2 : ℝ) < x j
    · exact ⟨i, hi, hix, h⟩
    · push_neg at h
      obtain ⟨k, hk, hki⟩ := htwo i hi
      have hxi : -(1 / 2 : ℝ) < x i := by
        apply lt_of_le_of_ne (hxc i).1
        intro he
        apply hbottom
        funext j
        by_cases hji : j = i
        · subst j
          exact he.symm
        · by_cases hj : j ∈ T
          · exact le_antisymm (h j hj hji) (hxc j).1
          · exact hout j hj
      exact ⟨k, hk, by linarith [h k hk hki], i, hi, Ne.symm hki, hxi⟩
  obtain ⟨l, hl, hxl, k, hk, hkl, hxk⟩ := hpair
  let U := T.filter fun j => j ≠ l ∧ -(1 / 2 : ℝ) < x j
  have hkU : k ∈ U := Finset.mem_filter.mpr ⟨hk, hkl, hxk⟩
  have hlU : l ∉ U := by simp [U]
  have hUT : U ⊆ T := Finset.filter_subset _ _
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image U (fun i => x i) ⟨k, hkU⟩
  have hjT := hUT hj
  have hxj := (Finset.mem_filter.mp hj).2.2
  let u := ce_word U
  have huo : u ≠ o := by
    intro he
    have he' := congrFun he j
    simp [u, o, ce_word, hj] at he'
  have huv : u ≠ ce_word T := by
    intro he
    have he' := congrFun he l
    simp [u, ce_word, hlU, hl] at he'
  let s := x j + 1 / 2
  have hs : 0 < s := by
    unfold s
    linarith
  have hs' : s ≤ 1 := by
    unfold s
    linarith [(hxc j).2]
  have hsd : 0 < s * δ := mul_pos hs hδ
  have hsd' : s * δ ≤ δ := by
    simpa using mul_le_mul_of_nonneg_right hs' hδ.le
  have hden : 0 < 1 - s * δ := by linarith
  let r : Fin d → ℝ := fun i =>
    -(1 / 2 : ℝ) + (x i + 1 / 2 + s * F u i) / (1 - s * δ)
  have hro : ∀ i ∉ T, r i = -(1 / 2 : ℝ) := by
    intro i hi
    have hf : F u i = 0 := by simp [F, hi]
    have hz : x i + 1 / 2 + s * F u i = 0 := by
      rw [hout i hi, hf]
      ring
    simp only [r, hz, zero_div, add_zero]
  have hrj : r j = -(1 / 2 : ℝ) := by
    have hf : F u j = -1 := by simp [F, u, ce_word, hjT, hj]
    have hz : x j + 1 / 2 + s * F u j = 0 := by
      rw [hf]
      unfold s
      ring
    simp only [r, hz, zero_div, add_zero]
  have hrc : r ∈ centeredCube d := by
    intro i
    by_cases hi : i ∈ T
    · have hnum : 0 ≤ x i + 1 / 2 + s * F u i ∧
          x i + 1 / 2 + s * F u i ≤ 1 - s * δ := by
        by_cases hiU : i ∈ U
        · have hf : F u i = -1 := by simp [F, u, ce_word, hi, hiU]
          rw [hf]
          have hmin' : s ≤ x i + 1 / 2 := by
            unfold s
            linarith [hjmin i hiU]
          have hsdle : s * δ ≤ s := by
            have hδle : δ ≤ 1 := by linarith
            simpa using mul_le_mul_of_nonneg_left hδle hs.le
          constructor <;> linarith [(hxc i).2]
        · have hf : F u i = δ := by simp [F, u, ce_word, hi, hiU]
          rw [hf]
          have hbound : x i + 2 * δ ≤ 1 / 2 := by
            by_cases hil : i = l
            · subst i
              exact hxl.le
            · have hxlo : x i ≤ -(1 / 2 : ℝ) := by
                by_contra! h
                exact hiU (Finset.mem_filter.mpr ⟨hi, hil, h⟩)
              linarith
          constructor <;> linarith [(hxc i).1]
      have hlo := div_nonneg hnum.1 hden.le
      have hhi : (x i + 1 / 2 + s * F u i) / (1 - s * δ) ≤ 1 := by
        apply (div_le_iff₀ hden).mpr
        simpa using hnum.2
      change -(1 / 2 : ℝ) ≤ r i ∧ r i ≤ 1 / 2
      unfold r
      constructor <;> linarith
    · rw [hro i hi]
      norm_num
  have hrK := hfull r hrc hro j hjT hrj
  have hm := ce_combo_interior hconv hrK hq hden.le hsd (by ring)
  have he : (1 - s * δ) • r + (s * δ) • q =
      x + s • (F u + δ • (q - ce_low d)) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, r, ce_low]
    field_simp
    <;> ring
  rw [he] at hm
  refine ⟨u, ce_cut_word hUT, huv, s, hs, ?_⟩
  rw [show D u = F u + δ • (q - ce_low d) by simp [D, huo]]
  exact hm

private lemma ce_minimal_cut_full {d : ℕ} {K : Set (Fin d → ℝ)}
    (hconv : Convex ℝ K) (T : Finset (Fin d))
    (hmin : ∀ U : Finset (Fin d), U.card < T.card →
      centeredCorner (ce_word U) ∈ K)
    (y : Fin d → ℝ) (hy : y ∈ centeredCube d)
    (hout : ∀ i ∉ T, y i = -(1 / 2 : ℝ))
    (j : Fin d) (hj : j ∈ T) (hyj : y j = -(1 / 2 : ℝ)) :
    y ∈ K := by
  apply ce_cube_fill_aux hconv Finset.univ y hy
    (by intro i hi; simp at hi)
  intro v hv
  let U := Finset.univ.filter fun i : Fin d => v i = true
  have hneg : ∀ i, y i = -(1 / 2 : ℝ) → i ∉ U := by
    intro i hi hiU
    have hvi := (Finset.mem_filter.mp hiU).2
    have he := hv i (Or.inl hi)
    norm_num [centeredCorner, hvi, hi] at he
  have hUT : U ⊆ T := by
    intro i hi
    by_contra h
    exact hneg i (hout i h) hi
  have hlt : U.card < T.card := by
    apply Finset.card_lt_card
    exact ⟨hUT, fun h => hneg j hyj (h hj)⟩
  have hm := hmin U hlt
  have he : ce_word U = v := ce_word_support v
  rwa [he] at hm

private lemma ce_normalized_face_saving {d : ℕ} (hd : 1 ≤ d)
    (K : Set (Fin d → ℝ)) (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty) (hsub : K ⊆ centeredCube d)
    (hend : ∀ i : Fin d, (∃ x ∈ K, x i = -(1 / 2 : ℝ)) ∧
      (∃ x ∈ K, x i = 1 / 2))
    (hne : K ≠ centeredCube d) :
    ∃ (fix : Fin d → Option Bool) (v : Fin d → Bool)
      (D : (Fin d → Bool) → Fin d → ℝ),
      (∀ i b, fix i = some b → b = false) ∧
      cornerOnFace fix v ∧
      ∀ x ∈ K ∩ centeredCubeFace fix,
        ∃ u : Fin d → Bool, cornerOnFace fix u ∧ u ≠ v ∧
          ∃ s : ℝ, 0 < s ∧ x + s • D u ∈ interior K := by
  let o : Fin d → Bool := fun _ => false
  have ho : centeredCorner o = ce_low d := by
    funext i
    simp [o, centeredCorner, ce_low]
  by_cases hb : ce_low d ∈ K
  · by_cases hs : ∃ i : Fin d, ∃ D : Fin d → ℝ,
        ∀ x ∈ K ∩ centeredCubeFace (ce_cut {i}),
          ∃ s : ℝ, 0 < s ∧ x + s • D ∈ interior K
    · obtain ⟨i, D, hD⟩ := hs
      refine ⟨ce_cut {i}, ce_word {i}, fun _ => D,
        ce_cut_fixed _, ce_cut_word (Finset.Subset.refl _), ?_⟩
      intro x hx
      have hco : cornerOnFace (ce_cut {i}) o := by
        intro j b hj
        exact (ce_cut_fixed {i} j b hj).symm
      have hne' : o ≠ ce_word {i} := by
        intro he
        have hi := congrFun he i
        simp [o, ce_word] at hi
      exact ⟨o, hco, hne', hD x hx⟩
    · have haxes : ∀ i : Fin d, ∃ y ∈ K ∩ centeredCubeFace (ce_cut {i}),
          -(1 / 2 : ℝ) < y i := by
        intro i
        by_contra! h
        obtain ⟨q, hq⟩ := hint
        apply hs
        refine ⟨i, q - ce_low d, ?_⟩
        intro x hx
        have he : x = ce_low d := by
          funext j
          by_cases hji : j = i
          · subst j
            exact le_antisymm (h x hx) (hsub hx.1 i).1
          · exact ce_cut_out hx.2 j (by simp [hji])
        refine ⟨1, zero_lt_one, ?_⟩
        rw [he, one_smul, add_sub_cancel]
        exact hq
      have hsingle : ∀ i : Fin d, centeredCorner (ce_word {i}) ∈ K := by
        intro i
        by_contra h
        exact hs ⟨i, ce_edge_light hcomp hconv hint hsub hb haxes hend i h⟩
      obtain ⟨v, hv⟩ := ce_missing_corner hconv hsub hne
      let M := Finset.univ.filter fun U : Finset (Fin d) =>
        centeredCorner (ce_word U) ∉ K
      have hM : M.Nonempty := by
        refine ⟨Finset.univ.filter fun i : Fin d => v i = true, ?_⟩
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by rwa [ce_word_support]⟩
      obtain ⟨T, hT, hminimal⟩ := Finset.exists_min_image M Finset.card hM
      have hmiss := (Finset.mem_filter.mp hT).2
      have hmin : ∀ U : Finset (Fin d), U.card < T.card →
          centeredCorner (ce_word U) ∈ K := by
        intro U hlt
        by_contra h
        have hU : U ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact (not_le_of_gt hlt) (hminimal U hU)
      have htwo : ∀ i ∈ T, ∃ j ∈ T, j ≠ i := by
        intro i hi
        by_contra! h
        have he : T = {i} := by
          ext j
          constructor
          · intro hj
            exact Finset.mem_singleton.mpr (h j hj)
          · intro hj
            rw [Finset.mem_singleton.mp hj]
            exact hi
        rw [he] at hmiss
        exact hmiss (hsingle i)
      obtain ⟨D, hD⟩ := ce_cap_lights hcomp hconv hint hsub hb T hmiss htwo
        (ce_minimal_cut_full hconv T hmin)
      exact ⟨ce_cut T, ce_word T, D, ce_cut_fixed T,
        ce_cut_word (Finset.Subset.refl _), hD⟩
  · refine ⟨fun i => some (o i), o, fun _ => 0, ?_, ?_, ?_⟩
    · intro i b h
      exact (Option.some.inj h).symm
    · intro i b h
      exact Option.some.inj h
    · intro x hx
      have hf := hx.2
      rw [ce_singleton_face o, Set.mem_singleton_iff, ho] at hf
      exact (hb (hf ▸ hx.1)).elim

private lemma ce_normalized_strict {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hbase : BasisBoxContained A Y c)
    (z : Fin d → ℝ) (hz : z ∈ interior (centeredCube d)) (hAz : A z = c)
    (hzsign : ∀ i, z i ≤ 0)
    (hend : ∀ i : Fin d,
      (∃ x ∈ carrierBody A Y, x i = -(1 / 2 : ℝ)) ∧
      (∃ x ∈ carrierBody A Y, x i = 1 / 2))
    (hne : carrierBody A Y ≠ centeredCube d) :
    illuminationNumber (carrierBody A Y) < 2 ^ d := by
  have hc : c ∈ A '' interior (centeredCube d) := ⟨z, hz, hAz⟩
  have hint : (interior (carrierBody A Y)).Nonempty :=
    ⟨z, ce_carrier_interior A hSurj hbase hz hAz⟩
  obtain ⟨fix, v, D, hf, hv, hD⟩ :=
    ce_normalized_face_saving (hr.trans hrd) (carrierBody A Y)
      (ce_carrier_compact A hYcomp) (ce_carrier_convex A hYconv)
      hint (fun _ hx => hx.1) hend hne
  apply ce_face_depart_count hr hrd A hSurj Y hYcomp hYconv hYint
    c hc hbase fix _ v hv D hD
  intro i b hb δ hδ
  refine ⟨z, hz, hAz, ?_⟩
  rw [hf i b hb]
  simp only [Bool.false_eq_true, ↓reduceIte]
  linarith [hzsign i]

private lemma ce_interval_scale {a b t : ℝ} (hab : a < b) :
    (a + b) / 2 + (b - a) * t ∈ Set.Icc a b ↔
      t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  have hp : 0 < b - a := sub_pos.mpr hab
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · by_contra! h
      linarith [mul_lt_mul_of_pos_left h hp]
    · by_contra! h
      linarith [mul_lt_mul_of_pos_left h hp]
  · rintro ⟨hl, hu⟩
    constructor
    · linarith [mul_le_mul_of_nonneg_left hl hp.le]
    · linarith [mul_le_mul_of_nonneg_left hu hp.le]

private lemma ce_bounding_normalization {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (c : Fin r → ℝ) (hbase : BasisBoxContained A Y c)
    (z : Fin d → ℝ) (hz : z ∈ interior (centeredCube d)) (hAz : A z = c) :
    ∃ (p l u : Fin d → ℝ),
      (∀ i, l i ≠ 0) ∧ (∀ i, |l i| ≤ 1) ∧
      u ∈ interior (centeredCube d) ∧ (∀ i, u i ≤ 0) ∧
      ce_affine p l u = z ∧
      let K' := carrierBody (A.comp (ce_diag l)) ((fun y => y + A p) ⁻¹' Y)
      ce_affine p l '' K' = carrierBody A Y ∧
      (∀ i : Fin d,
        (∃ x ∈ K', x i = -(1 / 2 : ℝ)) ∧ (∃ x ∈ K', x i = 1 / 2)) ∧
      (K' = centeredCube d → IsAxisParallelBox (carrierBody A Y)) := by
  let K := carrierBody A Y
  have hcomp : IsCompact K := ce_carrier_compact A hYcomp
  have hzK : z ∈ interior K := ce_carrier_interior A hSurj hbase hz hAz
  have hne : K.Nonempty := ⟨z, interior_subset hzK⟩
  have hmin : ∀ i : Fin d, ∃ x ∈ K, ∀ y ∈ K, x i ≤ y i := by
    intro i
    obtain ⟨x, hx, hm⟩ :=
      hcomp.exists_isMinOn hne (continuous_apply i).continuousOn
    exact ⟨x, hx, fun y hy => hm hy⟩
  have hmax : ∀ i : Fin d, ∃ x ∈ K, ∀ y ∈ K, y i ≤ x i := by
    intro i
    obtain ⟨x, hx, hm⟩ :=
      hcomp.exists_isMaxOn hne (continuous_apply i).continuousOn
    exact ⟨x, hx, fun y hy => hm hy⟩
  choose m hm hml using hmin
  choose M hM hMu using hmax
  let a : Fin d → ℝ := fun i => m i i
  let b : Fin d → ℝ := fun i => M i i
  have hbounds : ∀ y ∈ K, ∀ i, y i ∈ Set.Icc (a i) (b i) :=
    fun y hy i => ⟨hml i y hy, hMu i y hy⟩
  have hab : ∀ i, a i < b i := by
    intro i
    have h := ce_interior_bounds hbounds hzK i
    exact h.1.trans h.2
  have ha : ∀ i, -(1 / 2 : ℝ) ≤ a i := fun i => ((hm i).1 i).1
  have hb : ∀ i, b i ≤ 1 / 2 := fun i => ((hM i).1 i).2
  let p : Fin d → ℝ := fun i => (a i + b i) / 2
  let l : Fin d → ℝ := fun i =>
    if z i ≤ p i then b i - a i else a i - b i
  have hl : ∀ i, l i ≠ 0 := by
    intro i
    unfold l
    split <;> linarith [hab i]
  have hle : ∀ i, |l i| ≤ 1 := by
    intro i
    rw [abs_le]
    unfold l
    split <;> constructor <;> linarith [hab i, ha i, hb i]
  let e := ce_affine p l
  let g : (Fin d → ℝ) → Fin d → ℝ := fun y i => (y i - p i) / l i
  have he : ∀ y, e (g y) = y := by
    intro y
    funext i
    change p i + l i * ((y i - p i) / l i) = y i
    rw [mul_div_cancel₀ _ (hl i)]
    ring
  have hrange : ∀ i (t : ℝ),
      p i + l i * t ∈ Set.Icc (a i) (b i) ↔
        t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i t
    by_cases h : z i ≤ p i
    · rw [show l i = b i - a i by simp [l, h]]
      exact ce_interval_scale (hab i)
    · rw [show l i = a i - b i by simp [l, h]]
      have heq : p i + (a i - b i) * t =
          (a i + b i) / 2 + (b i - a i) * (-t) := by
        unfold p
        ring
      rw [heq, ce_interval_scale (hab i)]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hpre : ∀ x, e x ∈ K → x ∈ centeredCube d := by
    intro x hx i
    exact (hrange i (x i)).mp (hbounds _ hx i)
  have hcont : Continuous e := by
    exact continuous_const.add (ce_diag l).continuous_of_finiteDimensional
  have hu : g z ∈ interior (centeredCube d) := by
    have hsub : e ⁻¹' interior K ⊆ centeredCube d :=
      fun x hx => hpre x (interior_subset hx)
    apply interior_maximal hsub (isOpen_interior.preimage hcont)
    change e (g z) ∈ interior K
    rwa [he]
  have husign : ∀ i, g z i ≤ 0 := by
    intro i
    have hi := congrFun (he z) i
    change p i + l i * g z i = z i at hi
    by_contra! hpos
    by_cases h : z i ≤ p i
    · have hlpos : 0 < l i := by
        simp only [l, if_pos h]
        exact sub_pos.mpr (hab i)
      linarith [mul_pos hlpos hpos]
    · have hlneg : l i < 0 := by
        simp only [l, if_neg h]
        exact sub_neg.mpr (hab i)
      linarith [mul_neg_of_neg_of_pos hlneg hpos]
  let K' := carrierBody (A.comp (ce_diag l)) ((fun y => y + A p) ⁻¹' Y)
  have hiff : ∀ x, x ∈ K' ↔ e x ∈ K := by
    intro x
    have hAx : A (e x) = (A.comp (ce_diag l)) x + A p := by
      change A (p + ce_diag l x) = A (ce_diag l x) + A p
      rw [map_add, add_comm]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · intro i
        have hxi : e x i ∈ Set.Icc (a i) (b i) :=
          (hrange i (x i)).mpr (hx.1 i)
        exact ⟨(ha i).trans hxi.1, hxi.2.trans (hb i)⟩
      · change A (e x) ∈ Y
        rw [hAx]
        exact hx.2
    · intro hx
      refine ⟨hpre x hx, ?_⟩
      change (A.comp (ce_diag l)) x + A p ∈ Y
      rw [← hAx]
      exact hx.2
  have him : e '' K' = K := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hiff x).mp hx
    · intro hy
      exact ⟨g y, (hiff _).mpr (by rwa [he]), he y⟩
  refine ⟨p, l, g z, hl, hle, hu, husign, he z, him, ?_, ?_⟩
  · intro i
    have hex : ∀ t : ℝ, p i + l i * t = a i ∨ p i + l i * t = b i →
        ∃ x ∈ K', x i = t := by
      intro t ht
      have hy : ∃ y ∈ K, y i = p i + l i * t := by
        rcases ht with h | h
        · exact ⟨m i, hm i, h.symm⟩
        · exact ⟨M i, hM i, h.symm⟩
      obtain ⟨y, hyK, hyi⟩ := hy
      refine ⟨g y, (hiff _).mpr (by rwa [he]), ?_⟩
      have hgi := congrFun (he y) i
      change p i + l i * g y i = y i at hgi
      rw [hyi] at hgi
      exact mul_left_cancel₀ (hl i) (add_left_cancel hgi)
    constructor
    · apply hex
      by_cases h : z i ≤ p i
      · left
        rw [show l i = b i - a i by simp [l, h]]
        unfold p
        ring
      · right
        rw [show l i = a i - b i by simp [l, h]]
        unfold p
        ring
    · apply hex
      by_cases h : z i ≤ p i
      · right
        rw [show l i = b i - a i by simp [l, h]]
        unfold p
        ring
      · left
        rw [show l i = a i - b i by simp [l, h]]
        unfold p
        ring
  · intro hall
    refine ⟨a, b, ?_⟩
    change K = {y | ∀ i, y i ∈ Set.Icc (a i) (b i)}
    ext y
    constructor
    · exact hbounds y
    · intro hy
      have hg : g y ∈ centeredCube d := by
        intro i
        apply (hrange i (g y i)).mp
        change e (g y) i ∈ Set.Icc (a i) (b i)
        rw [he]
        exact hy i
      have hg' : g y ∈ K' := by
        change K' = centeredCube d at hall
        rw [hall]
        exact hg
      have hmem := (hiff _).mp hg'
      rwa [he] at hmem

private lemma ce_equality_implies_box {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (heq : illuminationNumber (carrierBody A Y) = 2 ^ d) :
    IsAxisParallelBox (carrierBody A Y) := by
  obtain ⟨z, hz, hAz⟩ := hc
  obtain ⟨p, l, u, hl, hle, hu, husign, heu, him, hend, hbox⟩ :=
    ce_bounding_normalization A hSurj Y hYcomp hYconv c hbase z hz hAz
  let A' := A.comp (ce_diag l)
  let Y' := (fun y => y + A p) ⁻¹' Y
  let c' := c - A p
  have hsur' : Function.Surjective A' := by
    intro y
    obtain ⟨x, hx⟩ := hSurj y
    let t : Fin d → ℝ := fun i => x i / l i
    have ht : ce_diag l t = x := by
      funext i
      change l i * (x i / l i) = x i
      exact mul_div_cancel₀ _ (hl i)
    refine ⟨t, ?_⟩
    change A (ce_diag l t) = y
    rwa [ht]
  have hcomp' : IsCompact Y' := by
    have he : Y' = (fun y => y - A p) '' Y := by
      ext y
      constructor
      · intro hy
        exact ⟨y + A p, hy, add_sub_cancel_right _ _⟩
      · rintro ⟨w, hw, rfl⟩
        change w - A p + A p ∈ Y
        rwa [sub_add_cancel]
    rw [he]
    exact hYcomp.image (continuous_id.sub continuous_const)
  have hconv' : Convex ℝ Y' := by
    intro x hx y hy a b ha hb hab
    change x + A p ∈ Y at hx
    change y + A p ∈ Y at hy
    change a • x + b • y + A p ∈ Y
    have hm := hYconv hx hy ha hb hab
    have he : a • (x + A p) + b • (y + A p) = a • x + b • y + A p := by
      rw [smul_add, smul_add]
      calc
        _ = a • x + b • y + (a + b) • A p := by rw [add_smul]; abel
        _ = _ := by rw [hab, one_smul]
    rwa [he] at hm
  have hbase' : BasisBoxContained A' Y' c' := ce_diag_base A hbase p l hl hle
  have hint' : (interior Y').Nonempty :=
    ⟨c', ce_center_interior A' hsur' hbase'⟩
  have hAu : A' u = c' := by
    have h := congrArg A heu
    change A (p + ce_diag l u) = A z at h
    rw [map_add, hAz] at h
    change A (ce_diag l u) = c - A p
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  have heq' : illuminationNumber (carrierBody A' Y') = 2 ^ d := by
    calc
      _ = illuminationNumber (ce_affine p l '' carrierBody A' Y') :=
        (illuminationNumber_image_of_injOn (ce_affine p l)
          (ce_affine_injective p l hl).injOn).symm
      _ = illuminationNumber (carrierBody A Y) := congrArg illuminationNumber him
      _ = 2 ^ d := heq
  apply hbox
  by_contra hne
  have hlt := ce_normalized_strict hr hrd A' hsur' Y' hcomp' hconv' hint'
    c' hbase' u hu hAu husign hend hne
  exact (ne_of_lt hlt) heq'

/-- **Theorem 1.6 (equality characterization, §8):** Under `BasisBoxContained A Y c`,
`I(K) = 2^d ↔ IsAxisParallelBox K`; and if `c = 0 ∨ Y ⊆ A(C)`, `I(K) = 2^d ↔ K = centeredCube d`. -/
theorem theorem_1_6_equality {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    (illuminationNumber (carrierBody A Y) = 2 ^ d ↔ IsAxisParallelBox (carrierBody A Y)) ∧
    ((c = 0 ∨ Y ⊆ A '' centeredCube d) →
      (illuminationNumber (carrierBody A Y) = 2 ^ d ↔ carrierBody A Y = centeredCube d)) := by
  refine ⟨⟨ce_equality_implies_box hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase,
    ?_⟩, ce_special_equality hr hrd A hSurj Y hYcomp hYconv hYint c hc hbase⟩
  intro hbox
  obtain ⟨z, hz, hAz⟩ := hc
  exact ce_box_number ⟨z, ce_carrier_interior A hSurj hbase hz hAz⟩ hbox

private def ce_neighbors {d : ℕ} (S : Finset (Fin d → Bool)) (v : Fin d → Bool) :
    Finset (Fin d) :=
  Finset.univ.filter fun i => Function.update v i (!v i) ∈ S

private def ce_missing_face {d : ℕ} (S : Finset (Fin d → Bool)) (v : Fin d → Bool) :
    Fin d → Option Bool :=
  fun i => if i ∈ ce_neighbors S v then none else some (v i)

private def ce_extra {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ)
    (S : Finset (Fin d → Bool)) : Prop :=
  ∀ v ∈ S, ∀ B : Finset (Fin d), IsColumnBasis A B →
    ∀ j ∈ B \ ce_neighbors S v,
    ∀ u : Fin d → ℝ, (∀ i ∈ B ∩ ce_neighbors S v, |u i| ≤ (1 / 2 : ℝ)) →
      c + (2 * centeredCorner v j) • linCol A j +
        ∑ i ∈ B ∩ ce_neighbors S v, u i • linCol A i ∈ Y

private lemma ce_flip_ne {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    Function.update v i (!v i) ≠ v := by
  intro he
  have h := congrFun he i
  cases hv : v i <;> simp [hv] at h

private lemma ce_flip_dist {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    boolHammingDist v (Function.update v i (!v i)) = 1 := by
  have he : (Finset.univ.filter fun j : Fin d =>
      v j ≠ Function.update v i (!v i) j) = {i} := by
    ext j
    by_cases hji : j = i
    · subst j
      cases hv : v i <;> simp [hv]
    · simp [hji]
  unfold boolHammingDist
  rw [he]
  simp

private lemma ce_no_neighbors {d : ℕ} (S : Finset (Fin d → Bool))
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v)
    {v : Fin d → Bool} (hv : v ∈ S) :
    ce_neighbors S v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hf := (Finset.mem_filter.mp hi).2
  have h := hsep v hv _ hf (Ne.symm (ce_flip_ne v i))
  rw [ce_flip_dist] at h
  omega

private lemma ce_separated_disjoint {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ))
    (S : Finset (Fin d → Bool))
    (hmiss : ∀ v ∈ S, centeredCorner v ∉ carrierBody A Y)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) :
    ∀ v ∈ S, Disjoint (carrierBody A Y) (centeredCubeFace (ce_missing_face S v)) := by
  intro v hv
  have he : ce_missing_face S v = fun i => some (v i) := by
    funext i
    simp [ce_missing_face, ce_no_neighbors S hsep hv]
  rw [he, ce_singleton_face]
  exact Set.disjoint_singleton_right.mpr (hmiss v hv)

private lemma ce_separated_extra {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ)
    (hshift : ∀ i : Fin d, c + linCol A i ∈ Y ∧ c - linCol A i ∈ Y)
    (S : Finset (Fin d → Bool))
    (hsep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) :
    ce_extra A Y c S := by
  intro v hv B _ j _ u _
  rw [ce_no_neighbors S hsep hv]
  cases hj : v j
  · simpa [centeredCorner, hj, sub_eq_add_neg] using (hshift j).2
  · simpa [centeredCorner, hj] using (hshift j).1

private def ce_weight {d : ℕ} (v : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if v i then 1 else 0

private lemma ce_flip_parity {d : ℕ} (v : Fin d → Bool) (i : Fin d) :
    ce_weight (Function.update v i (!v i)) % 2 ≠ ce_weight v % 2 := by
  let f : Fin d → ℕ := fun j => if v j then 1 else 0
  let g : Fin d → ℕ := fun j => if Function.update v i (!v i) j then 1 else 0
  have he : ∑ j ∈ Finset.univ.erase i, g j =
      ∑ j ∈ Finset.univ.erase i, f j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp [f, g, hji]
  have hf : ce_weight v = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hg : ce_weight (Function.update v i (!v i)) =
      g i + ∑ j ∈ Finset.univ.erase i, g j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [hf, hg, he]
  cases hi : v i <;> simp [f, g, hi] <;> omega

private lemma ce_dist_one_flip {d : ℕ} {u v : Fin d → Bool}
    (hne : u ≠ v) (hd : boolHammingDist u v < 2) :
    ∃ i : Fin d, v = Function.update u i (!u i) := by
  let T := Finset.univ.filter fun i : Fin d => u i ≠ v i
  have hT : T.Nonempty := by
    by_contra ht
    apply hne
    funext i
    by_contra hi
    exact ht ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hpos := Finset.card_pos.mpr hT
  change T.card < 2 at hd
  have hc : T.card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  have hui : u i ≠ v i := by
    have hm : i ∈ T := by rw [hi]; simp
    exact (Finset.mem_filter.mp hm).2
  refine ⟨i, ?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hui ⊢
  · have he : u j = v j := by
      by_contra h
      have hm : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hi, Finset.mem_singleton] at hm
      exact hji hm
    simp [hji, he]

private lemma ce_same_parity_separated {d : ℕ} {u v : Fin d → Bool}
    (hne : u ≠ v) (hp : ce_weight u % 2 = ce_weight v % 2) :
    2 ≤ boolHammingDist u v := by
  by_contra! h
  obtain ⟨i, rfl⟩ := ce_dist_one_flip hne h
  exact ce_flip_parity u i hp.symm

private lemma ce_large_separated {d : ℕ} (Z : Finset (Fin d → Bool)) :
    ∃ S : Finset (Fin d → Bool), S ⊆ Z ∧
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) ∧
      (Z.card + 1) / 2 ≤ S.card := by
  let E := Z.filter fun v => ce_weight v % 2 = 0
  let O := Z.filter fun v => ¬ ce_weight v % 2 = 0
  have hcard : E.card + O.card = Z.card :=
    Finset.card_filter_add_card_filter_not (fun v => ce_weight v % 2 = 0)
  by_cases h : O.card ≤ E.card
  · refine ⟨E, Finset.filter_subset _ _, ?_, by omega⟩
    intro u hu v hv huv
    apply ce_same_parity_separated huv
    exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  · refine ⟨O, Finset.filter_subset _ _, ?_, by omega⟩
    intro u hu v hv huv
    apply ce_same_parity_separated huv
    have h₁ := (Finset.mem_filter.mp hu).2
    have h₂ := (Finset.mem_filter.mp hv).2
    omega

private lemma ce_count_outside {d : ℕ} {K : Set (Fin d → ℝ)}
    (S : Finset (Fin d → Bool))
    (w : {v : Fin d → Bool // v ∉ S} → Fin d → ℝ)
    (hne : Nonempty {v : Fin d → Bool // v ∉ S})
    (hill : Illuminates K (Set.range w)) :
    illuminationNumber K + S.card ≤ 2 ^ d := by
  let T := (Finset.univ : Finset (Fin d → Bool)) \ S
  let f : (Fin d → Bool) → Fin d → ℝ :=
    fun v => if h : v ∉ S then w ⟨v, h⟩ else 0
  let V := T.image f
  have hV : Illuminates K (V : Set (Fin d → ℝ)) := by
    intro x hx
    obtain ⟨y, ⟨v, rfl⟩, hy⟩ := hill x hx
    refine ⟨w v, Finset.mem_image.mpr ⟨v.1, ?_, ?_⟩, hy⟩
    · simp [T, v.2]
    · simp [f, v.2]
  obtain ⟨v⟩ := hne
  have hT : T.Nonempty := ⟨v.1, by simp [T, v.2]⟩
  have hle := illuminationNumber_le_of_illuminates_body hV (hT.image f)
  have him : V.card ≤ T.card := Finset.card_image_le
  have hc : T.card + S.card = 2 ^ d := by
    unfold T
    rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
    simp [Fintype.card_fun]
  omega

private lemma ce_error_flip_scalar {a t : ℝ}
    (ha : a = -1 ∨ a = 1) (ht : 0 < t) (ht' : t ≤ 1 / 2) :
    |a / 2| ≤ (1 / 2 : ℝ) ∧
    0 ≤ 1 - 2 * t ∧ 0 ≤ 2 * t ∧
    (1 - 2 * t) * a + (2 * t) * (a / 2) = -a * t + a := by
  rcases ha with rfl | rfl <;>
    refine ⟨by norm_num, by linarith, by linarith, by ring⟩

private lemma ce_error_flip_mem {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {Z : Set (Fin r → ℝ)} (hZ : Convex ℝ Z)
    (c : Fin r → ℝ) (hbase : BasisBoxContained A Z c)
    (S : Finset (Fin d → Bool)) (hextra : ce_extra A Z c S)
    (v : Fin d → Bool) (hv : v ∈ S)
    (B : Finset (Fin d)) (hB : IsColumnBasis A B)
    (j : Fin d) (hj : j ∈ B \ ce_neighbors S v)
    (e : Fin d → ℝ) (he : ∀ i ∈ B, |e i| ≤ (1 / 2 : ℝ))
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hej : e j = -(2 * centeredCorner v j) * t)
    (hmax : ∀ i ∈ B \ ce_neighbors S v, |e i| ≤ t) :
    c + (∑ i ∈ B, e i • linCol A i) +
      (2 * centeredCorner v j) • linCol A j ∈ Z := by
  let J := ce_neighbors S v
  let a := 2 * centeredCorner v j
  let u : Fin d → ℝ := fun i =>
    if i ∈ J then e i else if i = j then a / 2 else e i / (2 * t)
  have ha : a = -1 ∨ a = 1 := by
    cases h : v j <;> norm_num [a, centeredCorner, h]
  have hjB := (Finset.mem_sdiff.mp hj).1
  have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
  have hu : ∀ i ∈ B, |u i| ≤ (1 / 2 : ℝ) := by
    intro i hi
    by_cases hiJ : i ∈ J
    · simpa [u, hiJ] using he i hi
    · by_cases hij : i = j
      · subst i
        simpa [u, hjJ] using (ce_error_flip_scalar ha ht ht').1
      · have hi' : i ∈ B \ ce_neighbors S v := Finset.mem_sdiff.mpr ⟨hi, hiJ⟩
        have hpos : 0 < 2 * t := by linarith
        rw [show u i = e i / (2 * t) by simp [u, hiJ, hij], abs_div,
          abs_of_pos hpos]
        apply (div_le_iff₀ hpos).mpr
        linarith [hmax i hi']
  let R := ∑ i ∈ B ∩ J, e i • linCol A i
  let Q := ∑ i ∈ B, u i • linCol A i
  have h₁ : c + a • linCol A j + R ∈ Z := by
    apply hextra v hv B hB j hj e
    intro i hi
    exact he i (Finset.mem_inter.mp hi).1
  have h₂ : c + Q ∈ Z := by
    have hm := hbase B hB Q ⟨u, hu, rfl⟩
    simpa using hm
  have hmix := hZ h₁ h₂
    (show 0 ≤ 1 - 2 * t by linarith)
    (show 0 ≤ 2 * t by linarith) (by ring)
  have hR : R = ∑ i ∈ B, (if i ∈ J then e i else 0) • linCol A i := by
    have hf : B ∩ J = B.filter (fun i => i ∈ J) := by
      ext i
      simp
    unfold R
    rw [hf, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ J <;> simp [hi]
  have hsum :
      (1 - 2 * t) • R + (2 * t) • Q =
        (∑ i ∈ B, e i • linCol A i) + (2 * t * a) • linCol A j := by
    rw [hR]
    unfold Q
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    have hd :
        (2 * t * a) • linCol A j =
          ∑ i ∈ B, (if i = j then 2 * t * a else 0) • linCol A i := by
      symm
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · exact fun h => (h hjB).elim
    rw [hd, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    by_cases hiJ : i ∈ J
    · have hij : i ≠ j := by
        rintro rfl
        exact hjJ hiJ
      simp [u, hiJ, hij]
      <;> ring
    · by_cases hij : i = j
      · subst i
        change e j = -a * t at hej
        simp [u, hjJ, hej]
        <;> ring
      · have ht0 : 2 * t ≠ 0 := by positivity
        simp [u, hiJ, hij, ht0]
        <;> field_simp
        <;> ring
  have heq :
      (1 - 2 * t) • (c + a • linCol A j + R) + (2 * t) • (c + Q) =
        c + (∑ i ∈ B, e i • linCol A i) + a • linCol A j := by
    calc
      _ = ((1 - 2 * t) + 2 * t) • c +
          ((1 - 2 * t) • R + (2 * t) • Q) +
          ((1 - 2 * t) * a) • linCol A j := by
            simp only [smul_add, add_smul, smul_smul]
            abel
      _ = _ := by
        rw [hsum, show (1 - 2 * t) + 2 * t = 1 by ring, one_smul]
        rw [add_assoc c, add_assoc c, add_assoc]
        rw [← add_smul]
        congr 2
        ring
  rw [heq] at hmix
  exact hmix

private def ce_box_sum {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun t := ∑ i ∈ B, t i • linCol A i
  map_add' x y := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Finset.smul_sum, smul_smul]

private lemma ce_box_corners {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d))
    (q : Fin r → ℝ) {Z : Set (Fin r → ℝ)} (hZ : Convex ℝ Z)
    (hv : ∀ v : Fin d → Bool,
      q + (∑ i ∈ B, centeredCorner v i • linCol A i) ∈ Z)
    (t : Fin d → ℝ) (ht : ∀ i ∈ B, |t i| ≤ (1 / 2 : ℝ)) :
    q + (∑ i ∈ B, t i • linCol A i) ∈ Z := by
  let F := ce_box_sum A B
  let P : Set (Fin d → ℝ) := {x | q + F x ∈ Z}
  have hP : Convex ℝ P := by
    intro x hx y hy a b ha hb hab
    change q + F x ∈ Z at hx
    change q + F y ∈ Z at hy
    change q + F (a • x + b • y) ∈ Z
    have hm := hZ hx hy ha hb hab
    have he : a • (q + F x) + b • (q + F y) = q + F (a • x + b • y) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      calc
        _ = (a + b) • q + (a • F x + b • F y) := by rw [add_smul]; abel
        _ = _ := by rw [hab, one_smul]
    rwa [he] at hm
  let u : Fin d → ℝ := fun i => if i ∈ B then t i else 0
  have hu : u ∈ centeredCube d := by
    intro i
    by_cases hi : i ∈ B
    · simpa [u, hi] using abs_le.mp (ht i hi)
    · norm_num [u, hi]
  have hm : q + F u ∈ Z := ce_cube_fill hP hv hu
  have he : F u = ∑ i ∈ B, t i • linCol A i := by
    change (∑ i ∈ B, u i • linCol A i) = _
    apply Finset.sum_congr rfl
    intro i hi
    simp [u, hi]
  rwa [he] at hm

private lemma ce_enlarged_polytope {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYconv : Convex ℝ Y)
    (c : Fin r → ℝ) (hbase : BasisBoxContained A Y c)
    (S : Finset (Fin d → Bool)) (hextra : ce_extra A Y c S) :
    ∃ Z : Set (Fin r → ℝ), IsPolytope Z ∧ Z ⊆ Y ∧
      (interior Z).Nonempty ∧ BasisBoxContained A Z c ∧ ce_extra A Z c S := by
  let I := Finset (Fin d) × Option ((Fin d → Bool) × Fin d) × (Fin d → Bool)
  let q : Option ((Fin d → Bool) × Fin d) → Fin r → ℝ
    | none => c
    | some (v, j) => c + (2 * centeredCorner v j) • linCol A j
  let F : I → Fin r → ℝ := fun a =>
    q a.2.1 + ∑ i ∈ a.1, centeredCorner a.2.2 i • linCol A i
  let T := (Finset.univ.image F).filter fun y => y ∈ Y
  let Z := convexHull ℝ (T : Set (Fin r → ℝ))
  have hZ : Convex ℝ Z := convex_convexHull ℝ _
  have hZY : Z ⊆ Y := by
    apply convexHull_min
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · exact hYconv
  have hmem : ∀ B : Finset (Fin d),
      ∀ a : Option ((Fin d → Bool) × Fin d),
      ∀ v : Fin d → Bool,
      q a + (∑ i ∈ B, centeredCorner v i • linCol A i) ∈ Y →
      q a + (∑ i ∈ B, centeredCorner v i • linCol A i) ∈ Z := by
    intro B a v hy
    apply subset_convexHull ℝ (T : Set (Fin r → ℝ))
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_image.mpr ⟨(B, a, v), Finset.mem_univ _, rfl⟩, hy⟩
  have hbZ : BasisBoxContained A Z c := by
    intro B hB z hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [one_smul]
    apply ce_box_corners A B c hZ _ t ht
    intro v
    apply hmem B none v
    have hcorner : ∀ i ∈ B, |centeredCorner v i| ≤ (1 / 2 : ℝ) :=
      fun i _ => abs_le.mpr (ce_corner_mem v i)
    have hm := hbase B hB _ ⟨centeredCorner v, hcorner, rfl⟩
    simpa [q] using hm
  have heZ : ce_extra A Z c S := by
    intro v hv B hB j hj u hu
    apply ce_box_corners A (B ∩ ce_neighbors S v)
      (c + (2 * centeredCorner v j) • linCol A j) hZ _ u hu
    intro b
    apply hmem (B ∩ ce_neighbors S v) (some (v, j)) b
    exact hextra v hv B hB j hj (centeredCorner b)
      (fun i _ => abs_le.mpr (ce_corner_mem b i))
  exact ⟨Z, ⟨T, rfl⟩, hZY, ⟨c, ce_center_interior A hSurj hbZ⟩, hbZ, heZ⟩

private lemma ce_small_lifts {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 (0 : Fin r → ℝ),
      ∀ B : Finset (Fin d), Function.Bijective (A.comp (ce_embed B)) →
        ∃ β : Fin d → ℝ, ce_supported B β ∧ A β = w ∧ ∀ i, |β i| < δ := by
  rw [Filter.eventually_all]
  intro B
  by_cases h : Function.Bijective (A.comp (ce_embed B))
  · let e := LinearEquiv.ofBijective (A.comp (ce_embed B)) h
    let f : (Fin r → ℝ) → Fin d → ℝ := fun w => ce_embed B (e.symm w)
    have hf : Continuous f := by
      exact (ce_embed B).continuous_of_finiteDimensional.comp
        e.symm.toLinearMap.continuous_of_finiteDimensional
    have he : ∀ᶠ w in 𝓝 (0 : Fin r → ℝ), ∀ i, |f w i| < δ := by
      rw [Filter.eventually_all]
      intro i
      have hc : Continuous (fun w => |f w i|) :=
        ((continuous_apply i).comp hf).abs
      have h0 : |f 0 i| < δ := by simpa [f] using hδ
      exact hc.continuousAt.eventually (gt_mem_nhds h0)
    filter_upwards [he] with w hw
    intro _
    exact ⟨f w, ce_embed_supported B _, e.apply_symm_apply w, hw⟩
  · exact Filter.Eventually.of_forall fun _ hb => (h hb).elim

private lemma ce_rounding_fiber {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (hSurj : Function.Surjective A)
    (x : Fin d → ℝ) (hx : x ∈ centeredCube d) :
    ∃ (p : Fin d → ℝ) (B : Finset (Fin d)),
      p ∈ centeredCube d ∧ A p = A x ∧
      (∀ i, |x i| = 1 / 2 → p i = x i) ∧
      (∀ i ∉ B, |p i| = 1 / 2) ∧
      IsColumnBasis A B ∧ Function.Bijective (A.comp (ce_embed B)) := by
  let P : Set (Fin d → ℝ) :=
    {y | ∀ i, |x i| = 1 / 2 → y i = x i}
  have hPc : IsClosed P := by
    have he : P = ⋂ i : Fin d, ⋂ _ : |x i| = 1 / 2,
        {y : Fin d → ℝ | y i = x i} := by
      ext y
      simp [P]
    rw [he]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  let F : Set (Fin d → ℝ) :=
    centeredCube d ∩ ({y | A y = A x} ∩ P)
  have hFc : IsCompact F :=
    (ce_cube_compact d).inter_right
      ((isClosed_eq A.continuous_of_finiteDimensional continuous_const).inter hPc)
  have hxF : x ∈ F := ⟨hx, rfl, fun _ _ => rfl⟩
  let f : (Fin d → ℝ) → ℝ := fun y => ∑ i : Fin d, (y i) ^ 2
  have hf : Continuous f := by
    unfold f
    fun_prop
  obtain ⟨p, hpF, hmax⟩ := hFc.exists_isMaxOn ⟨x, hxF⟩ hf.continuousOn
  have hp : p ∈ centeredCube d := hpF.1
  have hAp : A p = A x := hpF.2.1
  have hpin : ∀ i, |x i| = 1 / 2 → p i = x i := hpF.2.2
  let U := Finset.univ.filter fun i : Fin d => |p i| < 1 / 2
  have hind : ce_indep A U := by
    intro v hv hAv
    have hzero : ∀ i, |p i| = 1 / 2 → v i = 0 := by
      intro i hi
      apply hv
      simp [U, hi]
    have hstep : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ F := by
      have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin d,
          p i + t * v i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        rw [Filter.eventually_all]
        intro i
        by_cases hi : |p i| < 1 / 2
        · have hc : Continuous (fun t : ℝ => |p i + t * v i|) := by fun_prop
          have ht : ∀ᶠ t in 𝓝 (0 : ℝ), |p i + t * v i| < 1 / 2 :=
            hc.continuousAt.eventually (gt_mem_nhds (by simpa using hi))
          filter_upwards [ht] with t ht'
          exact abs_le.mp ht'.le
        · have heq : |p i| = 1 / 2 :=
            le_antisymm (abs_le.mpr (hp i)) (le_of_not_gt hi)
          exact Filter.Eventually.of_forall fun t => by
            simpa [hzero i heq] using hp i
      filter_upwards [he] with t ht
      refine ⟨fun i => ht i, ?_, ?_⟩
      · change A (p + t • v) = A x
        rw [map_add, map_smul, hAv, smul_zero, add_zero, hAp]
      · intro i hi
        have hpi := hpin i hi
        have hvi := hzero i (by rwa [hpi])
        simp [hvi, hpi]
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℝ))
    have hstep' : ∀ᶠ t in 𝓝 (0 : ℝ), p + (-t) • v ∈ F :=
      hneg.eventually hstep
    obtain ⟨t, ht, hplus, hminus⟩ :=
      ce_positive_eventually (hstep.and hstep')
    by_contra hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    change v i ≠ 0 at hi
    have hstrict :
        f p + f p < f (p + t • v) + f (p + (-t) • v) := by
      unfold f
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_lt_sum
      · intro j _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith only [sq_nonneg (t * v j)]
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hpos : 0 < (t * v i) ^ 2 :=
          sq_pos_of_ne_zero (mul_ne_zero ht.ne' hi)
        nlinarith only [hpos]
    have hp₁ : f (p + t • v) ≤ f p := hmax hplus
    have hp₂ : f (p + (-t) • v) ≤ f p := hmax hminus
    linarith
  obtain ⟨B, hUB, hB, hbij⟩ := ce_extend_basis A hSurj U hind
  refine ⟨p, B, hp, hAp, hpin, ?_, hB, hbij⟩
  intro i hi
  apply le_antisymm (abs_le.mpr (hp i))
  by_contra! h
  exact hi (hUB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

private lemma ce_uniform_gap {d : ℕ}
    (K : Set (Fin d → ℝ)) (hK : IsCompact K) (hne : K.Nonempty)
    (hsub : K ⊆ centeredCube d)
    (S : Finset (Fin d → Bool))
    (hdisj : ∀ v ∈ S, Disjoint K (centeredCubeFace (ce_missing_face S v))) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      ∀ v ∈ S, ∀ p ∈ K, ∃ i ∉ ce_neighbors S v,
        2 * δ < |p i - centeredCorner v i| := by
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∀ v : Fin d → Bool, v ∈ S → ∀ p ∈ K,
        ∃ i ∉ ce_neighbors S v, 2 * δ < |p i - centeredCorner v i| := by
    rw [Filter.eventually_all]
    intro v
    by_cases hv : v ∈ S
    · let F : (Fin d → ℝ) → Fin d → ℝ := fun p i =>
        if i ∈ ce_neighbors S v then p i else centeredCorner v i
      have hF : Continuous F := by
        apply continuous_pi
        intro i
        by_cases hi : i ∈ ce_neighbors S v
        · simpa [F, hi] using
            (continuous_apply i : Continuous (fun p : Fin d → ℝ => p i))
        · simpa [F, hi] using
            (continuous_const : Continuous (fun _ : Fin d → ℝ => centeredCorner v i))
      let f : (Fin d → ℝ) → ℝ := fun p => ‖p - F p‖
      have hf : Continuous f := (continuous_id.sub hF).norm
      obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
      have hpos : 0 < f p₀ := by
        apply norm_pos_iff.mpr
        intro he
        have heq : p₀ = F p₀ := sub_eq_zero.mp he
        apply Set.disjoint_left.mp (hdisj v hv) hp₀
        refine ⟨hsub hp₀, ?_⟩
        intro i b hb
        by_cases hi : i ∈ ce_neighbors S v
        · simp [ce_missing_face, hi] at hb
        · have hbi : v i = b := by simpa [ce_missing_face, hi] using hb
          have hei := congrFun heq i
          simpa [F, hi, centeredCorner, hbi] using hei
      have he : ∀ᶠ δ in 𝓝 (0 : ℝ), 2 * δ < f p₀ := by
        have hc : Continuous (fun δ : ℝ => 2 * δ) := by fun_prop
        exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hpos))
      filter_upwards [he] with δ hδ
      intro _ p hp
      by_contra! h
      have hnorm : f p ≤ max (2 * δ) 0 := by
        apply (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr
        intro i
        by_cases hi : i ∈ ce_neighbors S v
        · simp [F, hi, le_max_right]
        · simpa [F, hi, Real.norm_eq_abs] using
            (h i hi).trans (le_max_left (2 * δ) 0)
      have hlow : f p₀ ≤ f p := hmin hp
      exact (not_le_of_gt (max_lt hδ hpos)) (hlow.trans hnorm)
    · exact Filter.Eventually.of_forall fun _ h => (hv h).elim
  have hsmall : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 / 4 :=
    gt_mem_nhds (by norm_num)
  obtain ⟨δ, hδ, hδ', h⟩ := ce_positive_eventually (hsmall.and hev)
  exact ⟨δ, hδ, hδ', h⟩

private lemma ce_rounding_choice {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (Z : Set (Fin r → ℝ)) (hZ : Convex ℝ Z)
    (c : Fin r → ℝ) (hbase : BasisBoxContained A Z c)
    (S : Finset (Fin d → Bool)) (hextra : ce_extra A Z c S)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 4)
    (p : Fin d → ℝ) (hp : p ∈ centeredCube d)
    (hgap : ∀ v ∈ S, ∃ i ∉ ce_neighbors S v,
      2 * δ < |p i - centeredCorner v i|)
    (B : Finset (Fin d)) (hB : IsColumnBasis A B)
    (hpin : ∀ i ∉ B, |p i| = 1 / 2)
    (β : Fin d → ℝ) (hβ : ce_supported B β) (hβ' : ∀ i, |β i| < δ) :
    ∃ b : Fin d → Bool, b ∉ S ∧
      (∀ i, |p i| = 1 / 2 → centeredCorner b i = p i) ∧
      c + A (p + β - centeredCorner b) ∈ Z := by
  let v : Fin d → Bool := fun i => decide (0 ≤ p i + β i)
  let e := p + β - centeredCorner v
  have heval : ∀ i, e i = p i + β i - centeredCorner v i := fun _ => rfl
  have hvpin : ∀ i, |p i| = 1 / 2 → centeredCorner v i = p i := by
    intro i hi
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hβ' i)
    simp only [centeredCorner, v, decide_eq_true_eq]
    rcases le_total 0 (p i) with h | h
    · rw [abs_of_nonneg h] at hi
      rw [if_pos (by linarith : 0 ≤ p i + β i)]
      exact hi.symm
    · rw [abs_of_nonpos h] at hi
      rw [if_neg (by linarith : ¬ 0 ≤ p i + β i)]
      linarith
  have he : ∀ i ∈ B, |e i| ≤ (1 / 2 : ℝ) := by
    intro i _
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hβ' i)
    obtain ⟨hpi, hpi'⟩ := hp i
    rw [heval, abs_le]
    simp only [centeredCorner, v, decide_eq_true_eq]
    split <;> constructor <;> linarith
  have hes : ce_supported B e := by
    intro i hi
    rw [heval, hβ i hi, hvpin i (hpin i hi)]
    ring
  have hAe := ce_expand A B e hes
  by_cases hv : v ∈ S
  · obtain ⟨i, hiJ, hdist⟩ := hgap v hv
    have hiB : i ∈ B := by
      by_contra hi
      rw [hvpin i (hpin i hi), sub_self, abs_zero] at hdist
      linarith
    have hei : δ < |e i| := by
      by_contra! h
      obtain ⟨hl, hu⟩ := abs_le.mp h
      obtain ⟨hbl, hbu⟩ := abs_lt.mp (hβ' i)
      rw [heval] at hl hu
      have hle : |p i - centeredCorner v i| ≤ 2 * δ := by
        rw [abs_le]
        constructor <;> linarith
      exact (not_le_of_gt hdist) hle
    have hi : i ∈ B \ ce_neighbors S v :=
      Finset.mem_sdiff.mpr ⟨hiB, hiJ⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
      (B \ ce_neighbors S v) (fun k => |e k|) ⟨i, hi⟩
    have hjB := (Finset.mem_sdiff.mp hj).1
    have hjJ := (Finset.mem_sdiff.mp hj).2
    have hlarge : δ < |e j| := hei.trans_le (hmax i hi)
    have hjfree : |p j| ≠ 1 / 2 := by
      intro h
      have heq : e j = β j := by
        rw [heval, hvpin j h]
        ring
      rw [heq] at hlarge
      exact (not_lt_of_ge hlarge.le) (hβ' j)
    have hsign : e j = -(2 * centeredCorner v j) * |e j| := by
      obtain ⟨hbl, hbu⟩ := abs_lt.mp (hβ' j)
      obtain ⟨hpl, hpu⟩ := hp j
      cases hjv : v j
      · have hh : -δ < e j := by
          rw [heval]
          simp only [centeredCorner, hjv, Bool.false_eq_true, ↓reduceIte]
          linarith
        have hn : 0 ≤ e j := by
          by_contra! h
          rw [abs_of_neg h] at hlarge
          linarith
        rw [abs_of_nonneg hn]
        norm_num [centeredCorner, hjv]
      · have hh : e j < δ := by
          rw [heval]
          simp only [centeredCorner, hjv, ↓reduceIte]
          linarith
        have hn : e j ≤ 0 := by
          by_contra! h
          rw [abs_of_pos h] at hlarge
          linarith
        rw [abs_of_nonpos hn]
        norm_num [centeredCorner, hjv]
    let b := Function.update v j (!v j)
    have hb : b ∉ S := by
      intro h
      exact hjJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hbp : ∀ k, |p k| = 1 / 2 → centeredCorner b k = p k := by
      intro k hk
      have hkj : k ≠ j := by
        rintro rfl
        exact hjfree hk
      simpa [b, centeredCorner, hkj] using hvpin k hk
    have hd : centeredCorner v - centeredCorner b =
        (2 * centeredCorner v j) • Pi.single j (1 : ℝ) := by
      funext k
      by_cases hkj : k = j
      · subst k
        cases hjv : v j <;> norm_num [b, centeredCorner, hjv]
      · simp [b, centeredCorner, hkj, Pi.single_eq_of_ne hkj]
    have hm := ce_error_flip_mem A hZ c hbase S hextra v hv B hB j hj
      e he |e j| (hδ.trans hlarge) (he j hjB) hsign hmax
    refine ⟨b, hb, hbp, ?_⟩
    have heq : p + β - centeredCorner b =
        e + (centeredCorner v - centeredCorner b) := by
      unfold e
      abel
    rw [heq, hd, map_add, map_smul, hAe, ← add_assoc]
    exact hm
  · refine ⟨v, hv, hvpin, ?_⟩
    have hm := hbase B hB (A e) ⟨e, he, hAe⟩
    rw [one_smul] at hm
    exact hm

private lemma ce_cube_step {d : ℕ}
    (x : Fin d → ℝ) (hx : x ∈ centeredCube d)
    (v : Fin d → Bool) (hpin : ∀ i, |x i| = 1 / 2 → centeredCorner v i = x i)
    (D : Fin d → ℝ) (hD : IsStrictlyInwardAtCorner v D) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x + t • D ∈ interior (centeredCube d) := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin d, 0 < t →
      -(1 / 2 : ℝ) < x i + t * D i ∧ x i + t * D i < 1 / 2 := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous (fun t : ℝ => x i + t * D i) := by fun_prop
    rcases eq_or_lt_of_le (hx i).1 with hl | hl
    · have hpin' := hpin i (by rw [← hl]; norm_num)
      have hs : 0 < D i := by
        have hi := hD i
        cases hvi : v i
        · simpa [hvi] using hi
        · norm_num [centeredCorner, hvi] at hpin'
          linarith
      have hupper : ∀ᶠ t in 𝓝 (0 : ℝ), x i + t * D i < 1 / 2 :=
        hc.continuousAt.eventually (gt_mem_nhds (by simp; linarith))
      filter_upwards [hupper] with t ht
      intro ht0
      exact ⟨by linarith [mul_pos ht0 hs], ht⟩
    · rcases eq_or_lt_of_le (hx i).2 with hu | hu
      · have hpin' := hpin i (by rw [hu]; norm_num)
        have hs : D i < 0 := by
          have hi := hD i
          cases hvi : v i
          · norm_num [centeredCorner, hvi] at hpin'
            linarith
          · simpa [hvi] using hi
        have hlower : ∀ᶠ t in 𝓝 (0 : ℝ), -(1 / 2 : ℝ) < x i + t * D i :=
          hc.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
        filter_upwards [hlower] with t ht
        intro ht0
        exact ⟨ht, by linarith [mul_neg_of_pos_of_neg ht0 hs]⟩
      · have hlower : ∀ᶠ t in 𝓝 (0 : ℝ), -(1 / 2 : ℝ) < x i + t * D i :=
          hc.continuousAt.eventually (lt_mem_nhds (by simpa using hl))
        have hupper : ∀ᶠ t in 𝓝 (0 : ℝ), x i + t * D i < 1 / 2 :=
          hc.continuousAt.eventually (gt_mem_nhds (by simpa using hu))
        filter_upwards [hlower, hupper] with t ht₁ ht₂
        exact fun _ => ⟨ht₁, ht₂⟩
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 := gt_mem_nhds zero_lt_one
  obtain ⟨t, ht, ht', h⟩ := ce_positive_eventually (hsmall.and hev)
  exact ⟨t, ht, ht', ce_cube_interior_iff.mpr (fun i => h i ht)⟩

private lemma ce_many_lights {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (S : Finset (Fin d → Bool))
    (hdisj : ∀ v ∈ S, Disjoint (carrierBody A Y) (centeredCubeFace (ce_missing_face S v)))
    (hextra : ce_extra A Y c S) :
    (∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      Illuminates (carrierBody A Y) (Set.range w)) ∧
    illuminationNumber (carrierBody A Y) + S.card ≤ 2 ^ d := by
  obtain ⟨z, hz, hAz⟩ := hc
  have hzK : z ∈ carrierBody A Y :=
    interior_subset (ce_carrier_interior A hSurj hbase hz hAz)
  obtain ⟨δ, hδ, hδ', hgap⟩ := ce_uniform_gap (carrierBody A Y)
    (ce_carrier_compact A hYcomp) ⟨z, hzK⟩ (fun _ hx => hx.1) S hdisj
  obtain ⟨Z, hZpoly, hZY, hZint, hbaseZ, hextraZ⟩ :=
    ce_enlarged_polytope A hSurj Y hYconv c hbase S hextra
  let L := Finset.univ.image (fun v : Fin d → Bool => c - A (centeredCorner v))
  obtain ⟨B₀, _, hbij₀⟩ := ce_exists_basis A hSurj
  let e₀ := LinearEquiv.ofBijective (A.comp (ce_embed B₀)) hbij₀
  let f : (Fin r → ℝ) → Fin d → ℝ := fun w => ce_embed B₀ (e₀.symm w)
  have hf : Continuous f := by
    exact (ce_embed B₀).continuous_of_finiteDimensional.comp
      e₀.symm.toLinearMap.continuous_of_finiteDimensional
  have hAf : ∀ w, A (f w) = w := fun w => e₀.apply_symm_apply w
  have hzsmall : ∀ᶠ w in 𝓝 (0 : Fin r → ℝ),
      z + f w ∈ interior (centeredCube d) := by
    have hcont : Continuous (fun w => z + f w) := continuous_const.add hf
    apply hcont.continuousAt.preimage_mem_nhds
    apply isOpen_interior.mem_nhds
    simpa [f] using hz
  have hev := hzsmall.and (ce_small_lifts A δ hδ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev
  obtain ⟨w, hw, hgeneric⟩ :=
    lemma_6_1_generic hYconv hYint hZpoly hZY hZint L ε hε
  have hwball : w ∈ Metric.ball (0 : Fin r → ℝ) ε := by
    simpa [Metric.mem_ball] using hw
  obtain ⟨hzw, hlifts⟩ := hball hwball
  let D : (Fin d → Bool) → Fin d → ℝ := fun v => z + f w - centeredCorner v
  have hD : ∀ v, IsStrictlyInwardAtCorner v (D v) := by
    intro v i
    have hi := ce_cube_interior_iff.mp hzw i
    change -(1 / 2 : ℝ) < z i + f w i ∧ z i + f w i < 1 / 2 at hi
    cases hvi : v i <;> simp [D, centeredCorner, hvi] <;> linarith
  have hall : ∀ x ∈ carrierBody A Y,
      ∃ v : Fin d → Bool, v ∉ S ∧ IlluminatesBy (carrierBody A Y) (D v) x := by
    intro x hx
    obtain ⟨p, B, hp, hAp, hxp, hpB, hB, hbij⟩ :=
      ce_rounding_fiber A hSurj x hx.1
    have hpK : p ∈ carrierBody A Y := by
      refine ⟨hp, ?_⟩
      change A p ∈ Y
      rw [hAp]
      exact hx.2
    obtain ⟨β, hβ, hAβ, hβ'⟩ := hlifts B hbij
    obtain ⟨v, hv, hpin, hZ⟩ := ce_rounding_choice A Z hZpoly.convex c hbaseZ
      S hextraZ δ hδ hδ' p hp (fun v hv => hgap v hv p hpK)
      B hB hpB β hβ hβ'
    have hpin' : ∀ i, |x i| = 1 / 2 → centeredCorner v i = x i := by
      intro i hi
      have he := hxp i hi
      have hi' : |p i| = 1 / 2 := by rwa [he]
      exact (hpin i hi').trans he
    obtain ⟨t, ht, ht', hcube⟩ := ce_cube_step x hx.1 v hpin' (D v) (hD v)
    have hL : c - A (centeredCorner v) ∈ L :=
      Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have htarget : A x + (c - A (centeredCorner v)) + w ∈ Z := by
      rw [map_sub, map_add, hAp, hAβ] at hZ
      convert hZ using 1
      abel
    have hy := hgeneric (A x) hx.2 _ hL htarget t ht ht'
    have hAD : A (D v) = c - A (centeredCorner v) + w := by
      unfold D
      rw [map_sub, map_add, hAz, hAf]
      abel
    have hpre : x + t • D v ∈ interior (A ⁻¹' Y) := by
      apply mem_interior_iff_mem_nhds.mpr
      apply A.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds
      rw [map_add, map_smul, hAD]
      exact mem_interior_iff_mem_nhds.mp hy
    refine ⟨v, hv, t, ht, ce_interior_intrinsic ?_⟩
    rw [carrierBody, interior_inter]
    exact ⟨hcube, hpre⟩
  let W : {v : Fin d → Bool // v ∉ S} → Fin d → ℝ := fun v => D v.1
  have hW : Illuminates (carrierBody A Y) (Set.range W) := by
    intro x hx
    rw [intrinsicFrontier_eq_sdiff (ce_carrier_compact A hYcomp).isClosed] at hx
    obtain ⟨v, hv, hill⟩ := hall x hx.1
    exact ⟨D v, ⟨⟨v, hv⟩, rfl⟩, hill⟩
  obtain ⟨v, hv, _⟩ := hall z hzK
  exact ⟨⟨W, fun v => hD v.1, hW⟩, ce_count_outside S W ⟨⟨v, hv⟩⟩ hW⟩

/-- **Theorem 1.10 (`\label{thm:many}`, §11):** Simultaneous omission of missing corners `S`
without doubling, plus specialization to pairwise nonadjacent missing corners when `c ± a_i ∈ Y`,
saving at least `⌈|Z|/2⌉` lights. -/
theorem theorem_1_10_proof {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    (∀ S : Finset (Fin d → Bool),
      (∀ v ∈ S, centeredCorner v ∉ carrierBody A Y) →
      let Jv (v : Fin d → Bool) : Finset (Fin d) :=
        Finset.univ.filter fun i => Function.update v i (!v i) ∈ S
      let faceV (v : Fin d → Bool) : Fin d → Option Bool :=
        fun i => if i ∈ Jv v then none else some (v i)
      (∀ v ∈ S, Disjoint (carrierBody A Y) (centeredCubeFace (faceV v))) →
      (∀ v ∈ S, ∀ B : Finset (Fin d), IsColumnBasis A B → ∀ j ∈ B \ Jv v,
        ∀ u : Fin d → ℝ, (∀ i ∈ B ∩ Jv v, |u i| ≤ (1 / 2 : ℝ)) →
          c + (2 * centeredCorner v j) • linCol A j +
            ∑ i ∈ B ∩ Jv v, u i • linCol A i ∈ Y) →
      (∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
        Illuminates (carrierBody A Y) (Set.range w)) ∧
      illuminationNumber (carrierBody A Y) + S.card ≤ 2 ^ d) ∧
    ((∀ i : Fin d, c + linCol A i ∈ Y ∧ c - linCol A i ∈ Y) →
      (∀ S : Finset (Fin d → Bool),
        (∀ v ∈ S, centeredCorner v ∉ carrierBody A Y) →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) →
        ∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates (carrierBody A Y) (Set.range w)) ∧
      illuminationNumber (carrierBody A Y) +
        ((Finset.univ.filter fun v : Fin d → Bool =>
          centeredCorner v ∉ carrierBody A Y).card + 1) / 2 ≤ 2 ^ d) := by
  constructor
  · intro S _
    dsimp only
    intro hdisj hextra
    exact ce_many_lights A hSurj Y hYcomp hYconv hYint c hc hbase S hdisj hextra
  · intro hshift
    have hsep_many : ∀ S : Finset (Fin d → Bool),
        (∀ v ∈ S, centeredCorner v ∉ carrierBody A Y) →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) →
        (∃ w : {v : Fin d → Bool // v ∉ S} → Fin d → ℝ,
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates (carrierBody A Y) (Set.range w)) ∧
        illuminationNumber (carrierBody A Y) + S.card ≤ 2 ^ d := by
      intro S hmiss hsep
      exact ce_many_lights A hSurj Y hYcomp hYconv hYint c hc hbase S
        (ce_separated_disjoint A Y S hmiss hsep)
        (ce_separated_extra A Y c hshift S hsep)
    refine ⟨fun S hm hs => (hsep_many S hm hs).1, ?_⟩
    let Z := Finset.univ.filter fun v : Fin d → Bool =>
      centeredCorner v ∉ carrierBody A Y
    obtain ⟨S, hSZ, hsep, hcard⟩ := ce_large_separated Z
    have hmiss : ∀ v ∈ S, centeredCorner v ∉ carrierBody A Y :=
      fun v hv => (Finset.mem_filter.mp (hSZ hv)).2
    have hle := (hsep_many S hmiss hsep).2
    change illuminationNumber (carrierBody A Y) + (Z.card + 1) / 2 ≤ 2 ^ d
    exact (Nat.add_le_add_left hcard _).trans hle

end SlabsIllumination
