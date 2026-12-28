-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.CubeSections
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.Compact

/-!
# Section 2 (Cube Model): Two Remaining Heights on the Unit Cube

Given `d ≥ 1` and two affine heights `f, g : (Fin d → ℝ) →ᵃ[ℝ] ℝ` whose linear coefficients
`a i, b i` satisfy the minor bounds `|a i| ≤ 1`, `|b i| ≤ 1`, `|a i * b j - a j * b i| ≤ 1`,
consider `K = {x ∈ [0, 1]^d | 0 ≤ f x ≤ 1 ∧ 0 ≤ g x ≤ 1}` attaining both `0` and `1` on every
coordinate and on `f` and `g`. If `K ≠ unitCube d`, omitting any corner `v₀` achieving maximal
excess (witnessed by `f`) leaves `2^d - 1` strictly inward orthant lights illuminating `K`,
with every neighbor of `v₀` having the prescribed inward sign for `f`.
-/

@[expose] public section

namespace SlabsIllumination

/-! ### Cube corners, reflections, and affine helpers -/

private def zeroCorner (d : ℕ) : Fin d → Bool :=
  fun _ => false

private def eVec {d : ℕ} (i : Fin d) : Fin d → Bool :=
  Function.update (zeroCorner d) i true

private def flipBool {d : ℕ} (v₀ v : Fin d → Bool) : Fin d → Bool :=
  fun i => if v₀ i then !v i else v i

private lemma flipBool_invol {d : ℕ} (v₀ v : Fin d → Bool) :
    flipBool v₀ (flipBool v₀ v) = v := by
  ext i
  simp only [flipBool]
  cases v₀ i <;> cases v i <;> rfl

private lemma flipBool_zeroCorner {d : ℕ} (v₀ : Fin d → Bool) :
    flipBool v₀ (zeroCorner d) = v₀ := by
  ext i
  simp only [flipBool, zeroCorner]
  cases v₀ i <;> rfl

private lemma flipBool_eVec {d : ℕ} (v₀ : Fin d → Bool) (i : Fin d) :
    flipBool v₀ (eVec i) = Function.update v₀ i (!v₀ i) := by
  ext j
  simp only [flipBool, eVec, zeroCorner, Function.update_apply]
  by_cases h : j = i
  · subst h
    cases v₀ j <;> simp
  · simp only [h, ↓reduceIte]
    cases v₀ j <;> simp

private lemma eVec_ne_zeroCorner {d : ℕ} (i : Fin d) : eVec i ≠ zeroCorner d := by
  intro h
  have := congrFun h i
  simp [eVec, zeroCorner] at this

private lemma cornerVec_zeroCorner (d : ℕ) : cornerVec (zeroCorner d) = 0 := by
  ext i
  simp [cornerVec, zeroCorner]

private lemma cornerVec_eVec {d : ℕ} (i : Fin d) :
    cornerVec (eVec i) = Pi.single i (1 : ℝ) := by
  ext j
  simp only [cornerVec, eVec, zeroCorner, Function.update_apply]
  by_cases h : j = i
  · subst h
    simp [Pi.single_apply]
  · simp [Pi.single_apply, h, Ne.symm h]

private def reflectAff {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : (Fin d → ℝ) →ᵃ[ℝ] ℝ where
  toFun x := 1 - h x
  linear := -h.linear
  map_vadd' p v := by
    have hv : h (v + p) = h.linear v + h p := by
      simpa [vadd_eq_add] using h.map_vadd p v
    simp only [LinearMap.neg_apply, vadd_eq_add]
    rw [hv]
    ring

private lemma reflectAff_apply {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    reflectAff h x = 1 - h x := rfl

private lemma reflectAff_linear {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (v : Fin d → ℝ) :
    (reflectAff h).linear v = -h.linear v := rfl

private lemma reflectAff_mem_Icc {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    reflectAff h x ∈ Set.Icc (0 : ℝ) 1 ↔ h x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [reflectAff_apply, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma reflectAff_image_Icc {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (K : Set (Fin d → ℝ))
    (hr : h '' K = Set.Icc (0 : ℝ) 1) :
    reflectAff h '' K = Set.Icc (0 : ℝ) 1 := by
  ext t
  simp only [Set.mem_image, reflectAff_apply, Set.mem_Icc]
  constructor
  · rintro ⟨x, hxK, rfl⟩
    have hmem : h x ∈ Set.Icc (0 : ℝ) 1 := hr ▸ ⟨x, hxK, rfl⟩
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · intro ⟨ht0, ht1⟩
    have h1t : 1 - t ∈ h '' K := by
      rw [hr]
      exact ⟨by linarith, by linarith⟩
    rcases h1t with ⟨x, hxK, hx⟩
    exact ⟨x, hxK, by linarith⟩

private lemma unitIntervalExcess_reflect (t : ℝ) :
    unitIntervalExcess (1 - t) = unitIntervalExcess t := by
  unfold unitIntervalExcess
  rw [max_comm]
  congr 1 <;> ring

private lemma unitIntervalExcess_le_zero_iff (t : ℝ) :
    unitIntervalExcess t ≤ 0 ↔ t ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [unitIntervalExcess, max_le_iff, Set.mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private def flipLin {d : ℕ} (v₀ : Fin d → Bool) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun w i := if v₀ i then -w i else w i
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    cases v₀ i <;> simp <;> ring
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases v₀ i <;> simp

private lemma flipLin_apply {d : ℕ} (v₀ : Fin d → Bool) (w : Fin d → ℝ) (i : Fin d) :
    flipLin v₀ w i = if v₀ i then -w i else w i := rfl

private lemma flipLin_single {d : ℕ} (v₀ : Fin d → Bool) (i : Fin d) :
    flipLin v₀ (Pi.single i (1 : ℝ)) = (if v₀ i then (-1 : ℝ) else 1) • Pi.single i (1 : ℝ) := by
  ext j
  simp only [flipLin_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : j = i
  · subst h
    cases v₀ j <;> simp [Pi.single_apply]
  · cases v₀ j <;> simp [Pi.single_apply, h, Ne.symm h]

private def flipCube {d : ℕ} (v₀ : Fin d → Bool) : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) where
  toFun x i := if v₀ i then 1 - x i else x i
  linear := flipLin v₀
  map_vadd' p v := by
    ext i
    simp only [vadd_eq_add, Pi.add_apply, flipLin_apply]
    cases v₀ i <;> simp <;> ring

private lemma flipCube_apply {d : ℕ} (v₀ : Fin d → Bool) (x : Fin d → ℝ) (i : Fin d) :
    flipCube v₀ x i = if v₀ i then 1 - x i else x i := rfl

private lemma flipCube_linear {d : ℕ} (v₀ : Fin d → Bool) :
    (flipCube v₀).linear = flipLin v₀ := rfl

private lemma flipCube_invol {d : ℕ} (v₀ : Fin d → Bool) (x : Fin d → ℝ) :
    flipCube v₀ (flipCube v₀ x) = x := by
  ext i
  simp only [flipCube_apply]
  cases v₀ i <;> simp

private lemma flipCube_injective {d : ℕ} (v₀ : Fin d → Bool) :
    Function.Injective (flipCube v₀) := by
  intro x y h
  have := congrArg (flipCube v₀) h
  simpa [flipCube_invol] using this

private lemma flipCube_mem_unitCube {d : ℕ} (v₀ : Fin d → Bool) (x : Fin d → ℝ) :
    flipCube v₀ x ∈ unitCube d ↔ x ∈ unitCube d := by
  simp only [unitCube, Set.mem_setOf_eq, flipCube_apply, Set.mem_Icc]
  refine forall_congr' fun i => ?_
  cases v₀ i <;> simp <;> constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma flipCube_cornerVec {d : ℕ} (v₀ v : Fin d → Bool) :
    flipCube v₀ (cornerVec v) = cornerVec (flipBool v₀ v) := by
  ext i
  rcases (by cases v₀ i <;> simp : v₀ i = false ∨ v₀ i = true) with hv₀ | hv₀ <;>
    rcases (by cases v i <;> simp : v i = false ∨ v i = true) with hv | hv <;>
    simp [flipCube_apply, cornerVec, flipBool, hv₀, hv]

private lemma isStrictlyInward_flipLin {d : ℕ} (v₀ u : Fin d → Bool) (w : Fin d → ℝ)
    (hw : IsStrictlyInwardAtCorner u w) :
    IsStrictlyInwardAtCorner (flipBool v₀ u) (flipLin v₀ w) := by
  intro i
  have hi := hw i
  rcases (by cases v₀ i <;> simp : v₀ i = false ∨ v₀ i = true) with hv₀ | hv₀ <;>
    rcases (by cases u i <;> simp : u i = false ∨ u i = true) with hu | hu <;>
    simp [flipBool, flipLin_apply, hv₀, hu] at hi ⊢ <;> linarith

private lemma affine_eq_zero_add_linear {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) :
    h x = h 0 + h.linear x := by
  have := h.map_vadd (0 : Fin d → ℝ) x
  simpa [vadd_eq_add, add_comm] using this

private lemma affine_sub {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin d → ℝ) :
    h x - h y = h.linear (x - y) := by
  rw [affine_eq_zero_add_linear h x, affine_eq_zero_add_linear h y, map_sub]
  ring

private lemma affine_add {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x v : Fin d → ℝ) :
    h (x + v) = h x + h.linear v := by
  have := h.map_vadd x v
  simpa [vadd_eq_add, add_comm] using this

private lemma linear_eq_sum {d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] ℝ) (w : Fin d → ℝ) :
    L w = ∑ i : Fin d, L (Pi.single i 1) * w i := by
  have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp [Pi.single_apply]
    · intro i _ hij
      simp [Pi.single_apply, hij, Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma affine_comb {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin d → ℝ) (t : ℝ) :
    h ((1 - t) • x + t • y) = (1 - t) * h x + t * h y := by
  rw [affine_eq_zero_add_linear h, affine_eq_zero_add_linear h x, affine_eq_zero_add_linear h y,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma affine_avg {d : ℕ} {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (q : ι → (Fin d → ℝ)) :
    h (((Fintype.card ι : ℝ)⁻¹) • ∑ k : ι, q k) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, h (q k) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hne).ne'
  rw [affine_eq_zero_add_linear h, map_smul, map_sum, smul_eq_mul]
  have hsum : ∑ k : ι, h (q k) = (Fintype.card ι : ℝ) * h 0 + ∑ k : ι, h.linear (q k) := by
    calc ∑ k : ι, h (q k)
        = ∑ k : ι, (h 0 + h.linear (q k)) :=
          Finset.sum_congr rfl fun k _ => affine_eq_zero_add_linear h (q k)
      _ = (∑ _ : ι, h 0) + ∑ k : ι, h.linear (q k) := Finset.sum_add_distrib
      _ = (Fintype.card ι : ℝ) * h 0 + ∑ k : ι, h.linear (q k) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hsum, mul_add, inv_mul_cancel_left₀ hc]

private lemma affine_continuous {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    Continuous h := by
  have heq :
      (h : (Fin d → ℝ) → ℝ) = fun x => h 0 + ∑ i : Fin d, h.linear (Pi.single i 1) * x i := by
    ext x
    rw [affine_eq_zero_add_linear, linear_eq_sum]
  rw [heq]
  have hsum : ∀ s : Finset (Fin d),
      Continuous (fun x : Fin d → ℝ => ∑ i ∈ s, h.linear (Pi.single i 1) * x i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have : (fun x : Fin d → ℝ => ∑ i ∈ insert a s, h.linear (Pi.single i 1) * x i) =
          fun x => h.linear (Pi.single a 1) * x a + ∑ i ∈ s, h.linear (Pi.single i 1) * x i := by
        ext x
        exact Finset.sum_insert ha
      rw [this]
      exact (continuous_const.mul (continuous_apply a)).add ih
  exact continuous_const.add (hsum Finset.univ)

/-! ### Cube faces, corner minimization, and strict interior -/

private def inFace {d : ℕ} (x : Fin d → ℝ) (v : Fin d → Bool) : Prop :=
  ∀ i : Fin d, (x i = 0 → v i = false) ∧ (x i = 1 → v i = true)

private lemma exists_corner_face_le {d : ℕ} (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ∃ v : Fin d → Bool, inFace x v ∧ h (cornerVec v) ≤ h x := by
  classical
  let v : Fin d → Bool :=
    fun i => if x i = 0 then false else if x i = 1 then true else
      if h.linear (Pi.single i 1) < 0 then true else false
  refine ⟨v, ?_, ?_⟩
  · intro i
    refine ⟨fun h0 => by simp [v, h0], fun h1 => ?_⟩
    have h0 : x i ≠ 0 := by linarith
    simp [v, h0, h1]
  · suffices hdiff : 0 ≤ h x - h (cornerVec v) by linarith
    rw [affine_sub, linear_eq_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Pi.sub_apply, cornerVec, v]
    have hxi := hx i
    by_cases h0 : x i = 0
    · simp [h0]
    · by_cases h1 : x i = 1
      · simp [h0, h1]
      · by_cases ha : h.linear (Pi.single i 1) < 0
        · simp only [h0, h1, ha, ↓reduceIte]
          exact mul_nonneg_of_nonpos_of_nonpos ha.le (by linarith [hxi.2])
        · simp only [h0, h1, ha, Bool.false_eq_true, ↓reduceIte, sub_zero]
          exact mul_nonneg (not_lt.mp ha) hxi.1

private lemma unitIntervalExcess_pos {d : ℕ}
    (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNotCube : {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1} ≠
      unitCube d)
    (v₀ : Fin d → Bool)
    (hv₀_f : ∀ v : Fin d → Bool,
      unitIntervalExcess (f (cornerVec v)) ≤ unitIntervalExcess (f (cornerVec v₀)))
    (hv₀_g : ∀ v : Fin d → Bool,
      unitIntervalExcess (g (cornerVec v)) ≤ unitIntervalExcess (f (cornerVec v₀))) :
    0 < unitIntervalExcess (f (cornerVec v₀)) := by
  by_contra hle
  push_neg at hle
  apply hNotCube
  ext x
  simp only [Set.mem_setOf_eq, and_iff_left_iff_imp]
  intro hx
  have hf_all : ∀ v : Fin d → Bool, f (cornerVec v) ∈ Set.Icc (0 : ℝ) 1 := fun v =>
    (unitIntervalExcess_le_zero_iff _).mp ((hv₀_f v).trans hle)
  have hg_all : ∀ v : Fin d → Bool, g (cornerVec v) ∈ Set.Icc (0 : ℝ) 1 := fun v =>
    (unitIntervalExcess_le_zero_iff _).mp ((hv₀_g v).trans hle)
  obtain ⟨vf0, _, hvf0⟩ := exists_corner_face_le f hx
  obtain ⟨vf1, _, hvf1⟩ := exists_corner_face_le (reflectAff f) hx
  obtain ⟨vg0, _, hvg0⟩ := exists_corner_face_le g hx
  obtain ⟨vg1, _, hvg1⟩ := exists_corner_face_le (reflectAff g) hx
  simp only [reflectAff_apply] at hvf1 hvg1
  exact ⟨⟨(hf_all vf0).1.trans hvf0, by linarith [(hf_all vf1).2]⟩,
         ⟨(hg_all vg0).1.trans hvg0, by linarith [(hg_all vg1).2]⟩⟩

private def openK {d : ℕ} (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Set (Fin d → ℝ) :=
  {x | (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
    f x ∈ Set.Ioo (0 : ℝ) 1 ∧ g x ∈ Set.Ioo (0 : ℝ) 1}

private lemma avg_mem_Ioo {ι : Type*} [Fintype ι] (hne : Nonempty ι)
    (φ : ι → ℝ) (hφ : ∀ k, φ k ∈ Set.Icc (0 : ℝ) 1)
    (k₀ k₁ : ι) (hk₀ : φ k₀ = 0) (hk₁ : φ k₁ = 1) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, φ k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hne)
  have hsum_pos : 0 < ∑ k : ι, φ k := by
    have h1 : φ k₁ ≤ ∑ k : ι, φ k :=
      Finset.single_le_sum (fun k _ => (hφ k).1) (Finset.mem_univ k₁)
    linarith
  have hsum_lt : ∑ k : ι, φ k < (Fintype.card ι : ℝ) := by
    have hlt : ∑ k : ι, φ k < ∑ _ : ι, (1 : ℝ) :=
      Finset.sum_lt_sum (fun k _ => (hφ k).2) ⟨k₀, Finset.mem_univ k₀, by linarith⟩
    simpa [Finset.sum_const, Finset.card_univ] using hlt
  refine ⟨mul_pos (inv_pos.mpr hc_pos) hsum_pos, ?_⟩
  calc (Fintype.card ι : ℝ)⁻¹ * ∑ k : ι, φ k
      < (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι : ℝ) :=
        mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hc_pos)
    _ = 1 := inv_mul_cancel₀ hc_pos.ne'

private lemma exists_mem_openK {d : ℕ}
    (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (K : Set (Fin d → ℝ))
    (hK_def : K = {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1})
    (hEnd : AttainsEndpoints K)
    (hf_range : f '' K = Set.Icc (0 : ℝ) 1)
    (hg_range : g '' K = Set.Icc (0 : ℝ) 1) :
    ∃ p₀ : Fin d → ℝ, p₀ ∈ openK f g := by
  classical
  choose x0 hx0K hx0 using fun i => (hEnd i).1
  choose x1 hx1K hx1 using fun i => (hEnd i).2
  have hf0_mem : (0 : ℝ) ∈ f '' K := hf_range ▸ Set.left_mem_Icc.mpr zero_le_one
  have hf1_mem : (1 : ℝ) ∈ f '' K := hf_range ▸ Set.right_mem_Icc.mpr zero_le_one
  have hg0_mem : (0 : ℝ) ∈ g '' K := hg_range ▸ Set.left_mem_Icc.mpr zero_le_one
  have hg1_mem : (1 : ℝ) ∈ g '' K := hg_range ▸ Set.right_mem_Icc.mpr zero_le_one
  obtain ⟨xf0, hxf0K, hxf0⟩ := hf0_mem
  obtain ⟨xf1, hxf1K, hxf1⟩ := hf1_mem
  obtain ⟨xg0, hxg0K, hxg0⟩ := hg0_mem
  obtain ⟨xg1, hxg1K, hxg1⟩ := hg1_mem
  let q : (Fin d ⊕ Fin d) ⊕ (Bool ⊕ Bool) → (Fin d → ℝ)
    | Sum.inl (Sum.inl i) => x0 i
    | Sum.inl (Sum.inr i) => x1 i
    | Sum.inr (Sum.inl false) => xf0
    | Sum.inr (Sum.inl true) => xf1
    | Sum.inr (Sum.inr false) => xg0
    | Sum.inr (Sum.inr true) => xg1
  have hqK : ∀ k, q k ∈ K := by
    rintro ((i | i) | (b | b))
    · exact hx0K i
    · exact hx1K i
    · cases b <;> assumption
    · cases b <;> assumption
  have hne : Nonempty ((Fin d ⊕ Fin d) ⊕ (Bool ⊕ Bool)) := ⟨Sum.inr (Sum.inl false)⟩
  let c : ℝ := (Fintype.card ((Fin d ⊕ Fin d) ⊕ (Bool ⊕ Bool)) : ℝ)
  let p₀ : Fin d → ℝ := c⁻¹ • ∑ k, q k
  refine ⟨p₀, ?_, ?_, ?_⟩
  · intro j
    have hpj : p₀ j = c⁻¹ * ∑ k, q k j := by
      simp only [p₀, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [hpj]
    exact avg_mem_Ioo hne (fun k => q k j)
      (fun k => (hK_def ▸ hqK k).1 j)
      (Sum.inl (Sum.inl j)) (Sum.inl (Sum.inr j)) (hx0 j) (hx1 j)
  · rw [affine_avg hne f q]
    exact avg_mem_Ioo hne (fun k => f (q k))
      (fun k => (hK_def ▸ hqK k).2.1)
      (Sum.inr (Sum.inl false)) (Sum.inr (Sum.inl true)) hxf0 hxf1
  · rw [affine_avg hne g q]
    exact avg_mem_Ioo hne (fun k => g (q k))
      (fun k => (hK_def ▸ hqK k).2.2)
      (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inr true)) hxg0 hxg1

private lemma exists_pos_add_mul_mem_Ioo {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (h0 : a = 0 → 0 < b) (h1 : a = 1 → b < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → a + t * b ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlow : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ t : ℝ, 0 < t → t < δ₁ → 0 < a + t * b := by
    by_cases ha0 : a = 0
    · refine ⟨1, one_pos, fun t ht _ => ?_⟩
      rw [ha0, zero_add]
      exact mul_pos ht (h0 ha0)
    · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      by_cases hb : 0 ≤ b
      · exact ⟨1, one_pos, fun t ht _ => by linarith [mul_nonneg ht.le hb]⟩
      · have hb_neg : b < 0 := not_le.mp hb
        refine ⟨a / (-b), div_pos ha_pos (neg_pos.mpr hb_neg), fun t _ ht => ?_⟩
        have hmul : t * (-b) < a := (lt_div_iff₀ (neg_pos.mpr hb_neg)).mp ht
        linarith
  have hhigh : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ t : ℝ, 0 < t → t < δ₂ → a + t * b < 1 := by
    by_cases ha1 : a = 1
    · refine ⟨1, one_pos, fun t ht _ => ?_⟩
      have htb : t * b < 0 := mul_neg_of_pos_of_neg ht (h1 ha1)
      linarith
    · have ha_lt : a < 1 := lt_of_le_of_ne ha.2 ha1
      by_cases hb : b ≤ 0
      · exact ⟨1, one_pos, fun t ht _ => by linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hb]⟩
      · have hb_pos : 0 < b := not_le.mp hb
        refine ⟨(1 - a) / b, div_pos (by linarith) hb_pos, fun t _ ht => ?_⟩
        have hmul : t * b < 1 - a := (lt_div_iff₀ hb_pos).mp ht
        linarith
  obtain ⟨δ₁, hδ₁, h1'⟩ := hlow
  obtain ⟨δ₂, hδ₂, h2'⟩ := hhigh
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hlt =>
    ⟨h1' t ht (lt_of_lt_of_le hlt (min_le_left _ _)),
     h2' t ht (lt_of_lt_of_le hlt (min_le_right _ _))⟩⟩

private lemma exists_pos_le_finset {α : Type*} (s : Finset α) (δ : α → ℝ)
    (h : ∀ i ∈ s, 0 < δ i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ δ i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ hi => by simp at hi⟩
  | @insert a s _ ih =>
    obtain ⟨ε, hε, hle⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min (δ a) ε, lt_min (h a (Finset.mem_insert_self a s)) hε, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hle i hi')

private lemma exists_pos_add_smul_mem_openK {d : ℕ}
    (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {x w : Fin d → ℝ}
    (hx : x ∈ {y ∈ unitCube d | f y ∈ Set.Icc (0 : ℝ) 1 ∧ g y ∈ Set.Icc (0 : ℝ) 1})
    (hcoord0 : ∀ i, x i = 0 → 0 < w i)
    (hcoord1 : ∀ i, x i = 1 → w i < 0)
    (hf0 : f x = 0 → 0 < f.linear w)
    (hf1 : f x = 1 → f.linear w < 0)
    (hg0 : g x = 0 → 0 < g.linear w)
    (hg1 : g x = 1 → g.linear w < 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • w ∈ openK f g := by
  classical
  have hcoord : ∀ i : Fin d, ∃ δ > 0, ∀ t, 0 < t → t < δ →
      x i + t * w i ∈ Set.Ioo (0 : ℝ) 1 := fun i =>
    exists_pos_add_mul_mem_Ioo (hx.1 i) (hcoord0 i) (hcoord1 i)
  choose δc hδc_pos hδc using hcoord
  obtain ⟨δf, hδf_pos, hδf⟩ := exists_pos_add_mul_mem_Ioo hx.2.1 hf0 hf1
  obtain ⟨δg, hδg_pos, hδg⟩ := exists_pos_add_mul_mem_Ioo hx.2.2 hg0 hg1
  obtain ⟨ε, hε_pos, hε_le⟩ :=
    exists_pos_le_finset (Finset.univ : Finset (Fin d)) δc (fun i _ => hδc_pos i)
  let δ := min ε (min δf δg)
  have hδ_pos : 0 < δ := lt_min hε_pos (lt_min hδf_pos hδg_pos)
  have hδ_lt : δ / 2 < δ := by linarith
  have hδ_le_ε : δ ≤ ε := min_le_left ε (min δf δg)
  have hδ_le_f : δ ≤ δf := (min_le_right ε (min δf δg)).trans (min_le_left δf δg)
  have hδ_le_g : δ ≤ δg := (min_le_right ε (min δf δg)).trans (min_le_right δf δg)
  refine ⟨δ / 2, by linarith, ?_, ?_, ?_⟩
  · intro i
    have ht_lt : δ / 2 < δc i := lt_of_lt_of_le hδ_lt (hδ_le_ε.trans (hε_le i (Finset.mem_univ i)))
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hδc i (δ / 2) (by linarith) ht_lt
  · have ht_lt : δ / 2 < δf := lt_of_lt_of_le hδ_lt hδ_le_f
    rw [affine_add, map_smul, smul_eq_mul]
    exact hδf (δ / 2) (by linarith) ht_lt
  · have ht_lt : δ / 2 < δg := lt_of_lt_of_le hδ_lt hδ_le_g
    rw [affine_add, map_smul, smul_eq_mul]
    exact hδg (δ / 2) (by linarith) ht_lt

private lemma openK_isOpen {d : ℕ} (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    IsOpen (openK f g) := by
  have heq : openK f g =
      (⋂ i : Fin d, (fun x : Fin d → ℝ => x i) ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
      (f ⁻¹' Set.Ioo (0 : ℝ) 1 ∩ g ⁻¹' Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [openK]
  rw [heq]
  exact (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)).inter
    ((isOpen_Ioo.preimage (affine_continuous f)).inter (isOpen_Ioo.preimage (affine_continuous g)))

private lemma K_isClosed {d : ℕ} (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    IsClosed {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1} =
      unitCube d ∩ (f ⁻¹' Set.Icc (0 : ℝ) 1 ∩ g ⁻¹' Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
  rw [heq]
  exact (isConvexBody_unitCube d).isClosed.inter
    ((isClosed_Icc.preimage (affine_continuous f)).inter
      (isClosed_Icc.preimage (affine_continuous g)))

private lemma openK_subset_intrinsicInterior {d : ℕ}
    (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {p₀ : Fin d → ℝ} (hp₀ : p₀ ∈ openK f g) :
    openK f g ⊆
      intrinsicInterior ℝ
        {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1} := by
  set K := {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1}
  have hsub : openK f g ⊆ K := fun x hx =>
    ⟨fun i => Set.Ioo_subset_Icc_self (hx.1 i),
     Set.Ioo_subset_Icc_self hx.2.1, Set.Ioo_subset_Icc_self hx.2.2⟩
  have hsub_int : openK f g ⊆ interior K := interior_maximal hsub (openK_isOpen f g)
  have hp₀_span : p₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K (hsub hp₀)
  have hvspan_top : vectorSpan ℝ K = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨t, ht_pos, ht_mem⟩ := exists_pos_add_smul_mem_openK f g (w := v) (hsub hp₀)
      (fun i h0 => by linarith [(hp₀.1 i).1])
      (fun i h1 => by linarith [(hp₀.1 i).2])
      (fun h0 => by linarith [hp₀.2.1.1])
      (fun h1 => by linarith [hp₀.2.1.2])
      (fun h0 => by linarith [hp₀.2.2.1])
      (fun h1 => by linarith [hp₀.2.2.2])
    have hpt_span : p₀ + t • v ∈ affineSpan ℝ K := subset_affineSpan ℝ K (hsub ht_mem)
    have htv : t • v ∈ vectorSpan ℝ K := by
      have := sub_mem_vectorSpan_of_mem_affineSpan hpt_span hp₀_span
      simpa using this
    have hv : t⁻¹ • (t • v) ∈ vectorSpan ℝ K := Submodule.smul_mem _ t⁻¹ htv
    simpa [inv_smul_smul₀ ht_pos.ne'] using hv
  have hspan_top : affineSpan ℝ K = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hdiff : y - p₀ ∈ vectorSpan ℝ K := by
      rw [hvspan_top]
      trivial
    have := add_mem_affineSpan_of_mem_vectorSpan hp₀_span hdiff
    simpa using this
  rw [intrinsicInterior_eq_interior_of_top hspan_top]
  exact hsub_int

/-! ### Unit-column alignment and vector feasibility -/

private lemma abs_eq_one_of_abs_le_one_mul_pm_one {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x * y = 1 ∨ x * y = -1) :
    (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hsq1 : 0 ≤ 1 - x * x := by
    have h := mul_nonneg (show 0 ≤ 1 - x by linarith [hx'.2]) (show 0 ≤ 1 + x by linarith [hx'.1])
    linarith [show (1 - x) * (1 + x) = 1 - x * x by ring]
  have hsq2 : 0 ≤ 1 - y * y := by
    have h := mul_nonneg (show 0 ≤ 1 - y by linarith [hy'.2]) (show 0 ≤ 1 + y by linarith [hy'.1])
    linarith [show (1 - y) * (1 + y) = 1 - y * y by ring]
  have hprod : x * x * (y * y) = 1 := by
    rcases hxy with h | h
    · calc x * x * (y * y) = (x * y) * (x * y) := by ring
        _ = 1 * 1 := by rw [h]
        _ = 1 := by ring
    · calc x * x * (y * y) = (x * y) * (x * y) := by ring
        _ = (-1) * (-1) := by rw [h]
        _ = 1 := by ring
  have h1 : 0 ≤ x * x * (1 - y * y) := mul_nonneg (mul_self_nonneg x) hsq2
  have h2 : 0 ≤ y * y * (1 - x * x) := mul_nonneg (mul_self_nonneg y) hsq1
  have hid1 : (1 - x * x) + x * x * (1 - y * y) = 1 - x * x * (y * y) := by ring
  have hid2 : (1 - y * y) + y * y * (1 - x * x) = 1 - x * x * (y * y) := by ring
  have hxsq : x * x = 1 := by linarith
  have hysq : y * y = 1 := by linarith
  have hxfac : (x - 1) * (x + 1) = 0 := by linarith [show (x - 1) * (x + 1) = x * x - 1 by ring]
  have hyfac : (y - 1) * (y + 1) = 0 := by linarith [show (y - 1) * (y + 1) = y * y - 1 by ring]
  exact ⟨(mul_eq_zero.mp hxfac).imp (fun h => by linarith) (fun h => by linarith),
         (mul_eq_zero.mp hyfac).imp (fun h => by linarith) (fun h => by linarith)⟩

private lemma not_both_unit_col_signs {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : |a₁| ≤ 1) (hb₁ : |b₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (hb₂ : |b₂| ≤ 1)
    (hdet : |a₁ * b₂ - a₂ * b₁| ≤ 1)
    (hneg : a₁ * b₁ = -1) (hpos : a₂ * b₂ = 1) : False := by
  have h1 := (abs_eq_one_of_abs_le_one_mul_pm_one ha₁ hb₁ (Or.inr hneg)).1
  have h2 := (abs_eq_one_of_abs_le_one_mul_pm_one ha₂ hb₂ (Or.inl hpos)).1
  have hdet' := abs_le.mp hdet
  rcases h1 with ha1 | ha1 <;> rcases h2 with ha2 | ha2
  · have hb1 : b₁ = -1 := by linarith [show 1 * b₁ = -1 by simpa [ha1] using hneg]
    have hb2 : b₂ = 1 := by linarith [show 1 * b₂ = 1 by simpa [ha2] using hpos]
    rw [ha1, ha2, hb1, hb2] at hdet'
    linarith
  · have hb1 : b₁ = -1 := by linarith [show 1 * b₁ = -1 by simpa [ha1] using hneg]
    have hb2 : b₂ = -1 := by linarith [show (-1) * b₂ = 1 by simpa [ha2] using hpos]
    rw [ha1, ha2, hb1, hb2] at hdet'
    linarith
  · have hb1 : b₁ = 1 := by linarith [show (-1) * b₁ = -1 by simpa [ha1] using hneg]
    have hb2 : b₂ = 1 := by linarith [show 1 * b₂ = 1 by simpa [ha2] using hpos]
    rw [ha1, ha2, hb1, hb2] at hdet'
    linarith
  · have hb1 : b₁ = 1 := by linarith [show (-1) * b₁ = -1 by simpa [ha1] using hneg]
    have hb2 : b₂ = -1 := by linarith [show (-1) * b₂ = 1 by simpa [ha2] using hpos]
    rw [ha1, ha2, hb1, hb2] at hdet'
    linarith

private lemma exists_vec_caseA {d : ℕ}
    (K : Set (Fin d → ℝ)) (hK_sub : K ⊆ unitCube d)
    (h₁ h₂ : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hh₁ : h₁ '' K = Set.Icc (0 : ℝ) 1)
    (hh₂ : h₂ '' K = Set.Icc (0 : ℝ) 1)
    {p₀ : Fin d → ℝ}
    (hp₀_cube : ∀ i, p₀ i ∈ Set.Ioo (0 : ℝ) 1)
    (hp₀_1 : h₁ p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hp₀_2 : h₂ p₀ ∈ Set.Ioo (0 : ℝ) 1)
    (v : Fin d → Bool)
    (hv₁ : h₁ (cornerVec v) ≤ 0)
    (hv₂ : h₂ (cornerVec v) < 1) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner v w ∧ 0 < h₁.linear w ∧ 0 < h₂.linear w := by
  have h1_mem : (1 : ℝ) ∈ h₂ '' K := hh₂ ▸ Set.right_mem_Icc.mpr zero_le_one
  obtain ⟨q, hqK, hq₂⟩ := h1_mem
  have hq₁_mem : h₁ q ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hh₁]
    exact ⟨q, hqK, rfl⟩
  have hq₁ : 0 ≤ h₁ q := hq₁_mem.1
  have hq_cube : q ∈ unitCube d := hK_sub hqK
  have hd_pos : 0 < 1 - h₂ p₀ := by linarith [hp₀_2.2]
  have hn_pos : 0 < 1 - h₂ (cornerVec v) := by linarith
  let ε : ℝ := min (1 / 2) ((1 - h₂ (cornerVec v)) / (2 * (1 - h₂ p₀)))
  have hε_pos : 0 < ε :=
    lt_min (by linarith) (div_pos hn_pos (by linarith))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_bound : ε * (1 - h₂ p₀) < 1 - h₂ (cornerVec v) := by
    have hle : ε ≤ (1 - h₂ (cornerVec v)) / (2 * (1 - h₂ p₀)) := min_le_right _ _
    have hmul : ε * (2 * (1 - h₂ p₀)) ≤ 1 - h₂ (cornerVec v) :=
      (le_div_iff₀ (show 0 < 2 * (1 - h₂ p₀) by linarith)).mp hle
    have hpos : 0 < ε * (1 - h₂ p₀) := mul_pos hε_pos hd_pos
    linarith
  let qε : Fin d → ℝ := (1 - ε) • q + ε • p₀
  let w : Fin d → ℝ := qε - cornerVec v
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    have hqi := hq_cube i
    have hpi := hp₀_cube i
    have hqε_pos : 0 < qε i := by
      simp only [qε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : 0 ≤ (1 - ε) * q i := mul_nonneg (by linarith) hqi.1
      have h2 : 0 < ε * p₀ i := mul_pos hε_pos hpi.1
      linarith
    have hqε_lt1 : qε i < 1 := by
      simp only [qε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : (1 - ε) * q i ≤ (1 - ε) * 1 := mul_le_mul_of_nonneg_left hqi.2 (by linarith)
      have h2 : ε * p₀ i < ε * 1 := mul_lt_mul_of_pos_left hpi.2 hε_pos
      linarith
    simp only [w, Pi.sub_apply, cornerVec]
    cases v i
    · simp; linarith
    · simp; linarith
  · rw [← affine_sub, affine_comb]
    have h1 : 0 ≤ (1 - ε) * h₁ q := mul_nonneg (by linarith) hq₁
    have h2 : 0 < ε * h₁ p₀ := mul_pos hε_pos hp₀_1.1
    linarith
  · rw [← affine_sub, affine_comb, hq₂]
    linarith

private lemma exists_vec_caseB_neighbor {d : ℕ}
    (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (K : Set (Fin d → ℝ))
    (hK_def : K = {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1})
    (hEnd : AttainsEndpoints K)
    (hf0 : f 0 < 0)
    (i : Fin d) :
    ∃ w : Fin d → ℝ,
      IsStrictlyInwardAtCorner (eVec i) w ∧
      0 < f.linear w ∧
      (g 0 < 0 → 0 < g.linear w) := by
  classical
  obtain ⟨u, huK, hui⟩ := (hEnd i).1
  have hu : u ∈ unitCube d ∧ f u ∈ Set.Icc (0 : ℝ) 1 ∧ g u ∈ Set.Icc (0 : ℝ) 1 := by
    rwa [hK_def] at huK
  have hfu_pos : 0 < f.linear u := by
    have := affine_eq_zero_add_linear f u
    linarith [hu.2.1.1]
  let dir : Fin d → ℝ := fun j => if j = i then -1 else 1
  let εf : ℝ := f.linear u / (2 * (|f.linear dir| + 1))
  have hεf_pos : 0 < εf := div_pos hfu_pos (by linarith [abs_nonneg (f.linear dir)])
  have hεf_mul : εf * |f.linear dir| < f.linear u := by
    have hd : (0 : ℝ) < |f.linear dir| + 1 := by linarith [abs_nonneg (f.linear dir)]
    have h1 : εf * (|f.linear dir| + 1) = f.linear u / 2 := by
      dsimp [εf]
      have hne : 2 * (|f.linear dir| + 1) ≠ 0 := by linarith
      calc f.linear u / (2 * (|f.linear dir| + 1)) * (|f.linear dir| + 1)
          = (f.linear u / (2 * (|f.linear dir| + 1)) * (2 * (|f.linear dir| + 1))) / 2 := by ring
        _ = f.linear u / 2 := by rw [div_mul_cancel₀ _ hne]
    have h2 : εf * |f.linear dir| < εf * (|f.linear dir| + 1) :=
      mul_lt_mul_of_pos_left (by linarith) hεf_pos
    linarith
  let ε : ℝ := if hg0 : g 0 < 0 then
    min εf (g.linear u / (2 * (|g.linear dir| + 1))) else εf
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with hg0
    · have hgu_pos : 0 < g.linear u := by
        have := affine_eq_zero_add_linear g u
        linarith [hu.2.2.1]
      exact lt_min hεf_pos (div_pos hgu_pos (by linarith [abs_nonneg (g.linear dir)]))
    · exact hεf_pos
  have hε_le_f : ε ≤ εf := by
    dsimp [ε]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  let w : Fin d → ℝ := u + ε • dir
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    simp only [eVec, zeroCorner, Function.update_apply, w, dir, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hji : j = i
    · subst hji
      simp [hui]
      linarith
    · simp only [hji, Bool.false_eq_true, ↓reduceIte, mul_one]
      linarith [(hu.1 j).1]
  · rw [show w = u + ε • dir from rfl, map_add, map_smul, smul_eq_mul]
    have h1 : -(ε * |f.linear dir|) ≤ ε * f.linear dir := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (f.linear dir)) hε_pos.le
      linarith
    have h2 : ε * |f.linear dir| ≤ εf * |f.linear dir| :=
      mul_le_mul_of_nonneg_right hε_le_f (abs_nonneg _)
    linarith
  · intro hg0
    have hgu_pos : 0 < g.linear u := by
      have := affine_eq_zero_add_linear g u
      linarith [hu.2.2.1]
    let εg : ℝ := g.linear u / (2 * (|g.linear dir| + 1))
    have hεg_pos : 0 < εg := div_pos hgu_pos (by linarith [abs_nonneg (g.linear dir)])
    have hεg_mul : εg * |g.linear dir| < g.linear u := by
      have hne : 2 * (|g.linear dir| + 1) ≠ 0 := by linarith [abs_nonneg (g.linear dir)]
      have h1 : εg * (|g.linear dir| + 1) = g.linear u / 2 := by
        dsimp [εg]
        calc g.linear u / (2 * (|g.linear dir| + 1)) * (|g.linear dir| + 1)
            = (g.linear u / (2 * (|g.linear dir| + 1)) * (2 * (|g.linear dir| + 1))) / 2 := by ring
          _ = g.linear u / 2 := by rw [div_mul_cancel₀ _ hne]
      have h2 : εg * |g.linear dir| < εg * (|g.linear dir| + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hεg_pos
      linarith
    have hε_le_g : ε ≤ εg := by
      dsimp [ε, εg]
      simp only [hg0, ↓reduceDIte]
      exact min_le_right _ _
    rw [show w = u + ε • dir from rfl, map_add, map_smul, smul_eq_mul]
    have h1 : -(ε * |g.linear dir|) ≤ ε * g.linear dir := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (g.linear dir)) hε_pos.le
      linarith
    have h2 : ε * |g.linear dir| ≤ εg * |g.linear dir| :=
      mul_le_mul_of_nonneg_right hε_le_g (abs_nonneg _)
    linarith

/-! ### Extreme-edge lemma for two active heights -/

private lemma exists_edge_point_of_no_corner {d : ℕ}
    (Y Z : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) (hYx : Y x = 0) (hZx : Z x = 0)
    (hno : ∀ v : Fin d → Bool, inFace x v → ¬ (Y (cornerVec v) ≤ 0 ∧ Z (cornerVec v) ≤ 0)) :
    ∃ (k : Fin d) (A B : Fin d → Bool) (t σ : ℝ),
      inFace x A ∧ inFace x B ∧
      0 < t ∧ t < 1 ∧
      (σ = 1 ∨ σ = -1) ∧
      cornerVec B - cornerVec A = σ • Pi.single k (1 : ℝ) ∧
      (A = zeroCorner d → B = eVec k) ∧
      Y (cornerVec A) ≤ 0 ∧ 0 < Z (cornerVec A) ∧
      0 < Y (cornerVec B) ∧ Z (cornerVec B) ≤ 0 ∧
      (1 - t) * Y (cornerVec A) + t * Y (cornerVec B) ≤ 0 ∧
      (1 - t) * Z (cornerVec A) + t * Z (cornerVec B) ≤ 0 := by
  classical
  let P : Set (Fin d → ℝ) :=
    {y | y ∈ unitCube d ∧ (∀ i, (x i = 0 → y i = 0) ∧ (x i = 1 → y i = 1)) ∧ Z y ≤ 0}
  have hP_closed : IsClosed P := by
    have heq : P = unitCube d ∩
        ((⋂ i : Fin d, {y : Fin d → ℝ | x i = 0 → y i = 0} ∩
          {y : Fin d → ℝ | x i = 1 → y i = 1}) ∩
          Z ⁻¹' Set.Iic (0 : ℝ)) := by
      ext y
      simp only [P, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_Iic]
    rw [heq]
    refine (isConvexBody_unitCube d).isClosed.inter ((isClosed_iInter fun i => ?_).inter
      (isClosed_Iic.preimage (affine_continuous Z)))
    refine IsClosed.inter ?_ ?_
    · by_cases h0 : x i = 0
      · have : {y : Fin d → ℝ | x i = 0 → y i = 0} = (fun y => y i) ⁻¹' {0} := by
          ext y; simp [h0]
        rw [this]
        exact isClosed_singleton.preimage (continuous_apply i)
      · have : {y : Fin d → ℝ | x i = 0 → y i = 0} = Set.univ := by
          ext y; simp [h0]
        rw [this]
        exact isClosed_univ
    · by_cases h1 : x i = 1
      · have : {y : Fin d → ℝ | x i = 1 → y i = 1} = (fun y => y i) ⁻¹' {1} := by
          ext y; simp [h1]
        rw [this]
        exact isClosed_singleton.preimage (continuous_apply i)
      · have : {y : Fin d → ℝ | x i = 1 → y i = 1} = Set.univ := by
          ext y; simp [h1]
        rw [this]
        exact isClosed_univ
  have hP_compact : IsCompact P :=
    (isConvexBody_unitCube d).2.1.of_isClosed_subset hP_closed (fun _ hy => hy.1)
  have hxP : x ∈ P := ⟨hx, fun i => ⟨fun h => h, fun h => h⟩, le_of_eq hZx⟩
  obtain ⟨y₀, hy₀P, hy₀min⟩ :=
    hP_compact.exists_isMinOn ⟨x, hxP⟩ (affine_continuous Y).continuousOn
  have hy₀Y : Y y₀ ≤ 0 := (hy₀min hxP).trans (le_of_eq hYx)
  let M : Set (Fin d → ℝ) := {y ∈ P | Y y ≤ Y y₀}
  let intCount (y : Fin d → ℝ) : ℕ :=
    (Finset.univ.filter (fun i : Fin d => y i = 0 ∨ y i = 1)).card
  have hcount_le : ∀ y, intCount y ≤ d := fun y =>
    (Finset.card_filter_le _ _).trans (by simp)
  let S : Finset ℕ := (Finset.range (d + 1)).filter (fun n => ∃ y ∈ M, intCount y = n)
  have hS_ne : S.Nonempty :=
    ⟨intCount y₀, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcount_le y₀)), ⟨y₀, ⟨hy₀P, le_rfl⟩, rfl⟩⟩⟩
  let nmax := S.max' hS_ne
  obtain ⟨ystar, hystarM, hystar_cnt⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hystar_max : ∀ y ∈ M, intCount y ≤ intCount ystar := by
    intro y hyM
    rw [hystar_cnt]
    exact Finset.le_max' S (intCount y) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hcount_le y)), ⟨y, hyM, rfl⟩⟩)
  have hystar_Y : Y ystar ≤ 0 := hystarM.2.trans hy₀Y
  have hystar_Z : Z ystar ≤ 0 := hystarM.1.2.2
  have hatmost_one : ∀ i j : Fin d,
      0 < ystar i → ystar i < 1 → 0 < ystar j → ystar j < 1 → i = j := by
    intro i j hi0 hi1 hj0 hj1
    by_contra hij
    let zi : ℝ := Z.linear (Pi.single i 1)
    let zj : ℝ := Z.linear (Pi.single j 1)
    let u₀ : Fin d → ℝ :=
      if zi = 0 ∧ zj = 0 then Pi.single i 1 else zj • Pi.single i 1 - zi • Pi.single j 1
    have hu₀_Z : Z.linear u₀ = 0 := by
      dsimp [u₀]
      split_ifs with h
      · exact h.1
      · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        dsimp [zi, zj]
        ring
    have hu₀_supp : ∀ m, m ≠ i → m ≠ j → u₀ m = 0 := by
      intro m hmi hmj
      dsimp [u₀]
      split_ifs
      · simp [Pi.single_apply, hmi, hmi.symm]
      · simp [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, hmi, hmi.symm, hmj, hmj.symm]
    have hu₀_nz : u₀ i ≠ 0 ∨ u₀ j ≠ 0 := by
      dsimp [u₀]
      split_ifs with h
      · left
        simp [Pi.single_apply]
      · by_contra hboth
        push_neg at hboth
        have h1 : zj = 0 := by
          have := hboth.1
          simp [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, hij, Ne.symm hij] at this
          exact this
        have h2 : zi = 0 := by
          have := hboth.2
          simp [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, hij, Ne.symm hij] at this
          linarith
        exact h ⟨h2, h1⟩
    let u : Fin d → ℝ := if Y.linear u₀ ≤ 0 then u₀ else -u₀
    have hu_Z : Z.linear u = 0 := by
      dsimp [u]
      split_ifs <;> simp [hu₀_Z]
    have hu_Y : Y.linear u ≤ 0 := by
      dsimp [u]
      split_ifs with h
      · exact h
      · rw [map_neg]
        linarith
    have hu_supp : ∀ m, m ≠ i → m ≠ j → u m = 0 := by
      intro m hmi hmj
      dsimp [u]
      split_ifs
      · exact hu₀_supp m hmi hmj
      · simp [hu₀_supp m hmi hmj]
    have hu_nz : u i ≠ 0 ∨ u j ≠ 0 := by
      dsimp [u]
      split_ifs
      · exact hu₀_nz
      · exact hu₀_nz.imp (by simp) (by simp)
    let hitTime (m : Fin d) : ℝ := if 0 < u m then (1 - ystar m) / u m else (-ystar m) / u m
    have hhit_pos : ∀ m, 0 < ystar m → ystar m < 1 → u m ≠ 0 → 0 < hitTime m := by
      intro m hm0 hm1 hum
      dsimp [hitTime]
      split_ifs with hpos
      · exact div_pos (by linarith) hpos
      · have hneg : u m < 0 := lt_of_le_of_ne (not_lt.mp hpos) hum
        exact div_pos_of_neg_of_neg (by linarith) hneg
    have hhit_in : ∀ m, 0 < ystar m → ystar m < 1 → u m ≠ 0 →
        ∀ s, 0 ≤ s → s ≤ hitTime m → ystar m + s * u m ∈ Set.Icc (0 : ℝ) 1 := by
      intro m hm0 hm1 hum s hs0 hsle
      dsimp [hitTime] at hsle
      split_ifs at hsle with hpos
      · refine ⟨by linarith [mul_nonneg hs0 hpos.le], ?_⟩
        have hmul : s * u m ≤ 1 - ystar m := (le_div_iff₀ hpos).mp hsle
        linarith
      · have hneg : u m < 0 := lt_of_le_of_ne (not_lt.mp hpos) hum
        refine ⟨?_, by linarith [mul_nonpos_of_nonneg_of_nonpos hs0 hneg.le]⟩
        have hdiv : (-ystar m) / u m = ystar m / (-u m) := by
          rw [neg_div, div_neg]
        rw [hdiv] at hsle
        have hmul : s * (-u m) ≤ ystar m := (le_div_iff₀ (neg_pos.mpr hneg)).mp hsle
        linarith
    have hhit_end : ∀ m, u m ≠ 0 →
        ystar m + hitTime m * u m = 0 ∨ ystar m + hitTime m * u m = 1 := by
      intro m hum
      dsimp [hitTime]
      split_ifs
      · right
        rw [div_mul_cancel₀ _ hum]
        ring
      · left
        rw [div_mul_cancel₀ _ hum]
        ring
    have hstep : ∃ t : ℝ, 0 < t ∧
        (u i ≠ 0 → t ≤ hitTime i) ∧
        (u j ≠ 0 → t ≤ hitTime j) ∧
        ((u i ≠ 0 ∧ t = hitTime i) ∨ (u j ≠ 0 ∧ t = hitTime j)) := by
      by_cases hui : u i = 0
      · have huj : u j ≠ 0 := hu_nz.resolve_left (not_not.mpr hui)
        exact ⟨hitTime j, hhit_pos j hj0 hj1 huj, fun h => absurd hui h, fun _ => le_rfl,
          Or.inr ⟨huj, rfl⟩⟩
      · by_cases huj : u j = 0
        · exact ⟨hitTime i, hhit_pos i hi0 hi1 hui, fun _ => le_rfl, fun h => absurd huj h,
            Or.inl ⟨hui, rfl⟩⟩
        · by_cases hle : hitTime i ≤ hitTime j
          · exact ⟨hitTime i, hhit_pos i hi0 hi1 hui, fun _ => le_rfl, fun _ => hle,
              Or.inl ⟨hui, rfl⟩⟩
          · exact ⟨hitTime j, hhit_pos j hj0 hj1 huj, fun _ => le_of_not_ge hle, fun _ => le_rfl,
              Or.inr ⟨huj, rfl⟩⟩
    obtain ⟨t, ht_pos, hti, htj, hhit⟩ := hstep
    let y' : Fin d → ℝ := ystar + t • u
    have hy'M : y' ∈ M := by
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro m
        simp only [y', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hmi : m = i
        · subst hmi
          by_cases hum : u m = 0
          · simp [hum]; exact hystarM.1.1 m
          · exact hhit_in m hi0 hi1 hum t ht_pos.le (hti hum)
        · by_cases hmj : m = j
          · subst hmj
            by_cases hum : u m = 0
            · simp [hum]; exact hystarM.1.1 m
            · exact hhit_in m hj0 hj1 hum t ht_pos.le (htj hum)
          · simp [hu_supp m hmi hmj]
            exact hystarM.1.1 m
      · intro m
        refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
        · have hy0 : ystar m = 0 := (hystarM.1.2.1 m).1 hx0
          have hmi : m ≠ i := fun h => by subst h; linarith
          have hmj : m ≠ j := fun h => by subst h; linarith
          simp [y', Pi.add_apply, Pi.smul_apply, hu_supp m hmi hmj, hy0]
        · have hy1 : ystar m = 1 := (hystarM.1.2.1 m).2 hx1
          have hmi : m ≠ i := fun h => by subst h; linarith
          have hmj : m ≠ j := fun h => by subst h; linarith
          simp [y', Pi.add_apply, Pi.smul_apply, hu_supp m hmi hmj, hy1]
      · rw [show y' = ystar + t • u from rfl, affine_add, map_smul, smul_eq_mul, hu_Z, mul_zero,
          add_zero]
        exact hystar_Z
      · rw [show y' = ystar + t • u from rfl, affine_add, map_smul, smul_eq_mul]
        have := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hu_Y
        linarith [hystarM.2]
    have hsub : Finset.univ.filter (fun m : Fin d => ystar m = 0 ∨ ystar m = 1) ⊆
        Finset.univ.filter (fun m : Fin d => y' m = 0 ∨ y' m = 1) := by
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨Finset.mem_univ m, ?_⟩
      have hmi : m ≠ i := fun h => by subst h; rcases hm.2 with h0 | h1 <;> linarith
      have hmj : m ≠ j := fun h => by subst h; rcases hm.2 with h0 | h1 <;> linarith
      have hyeq : y' m = ystar m := by
        simp [y', Pi.add_apply, Pi.smul_apply, hu_supp m hmi hmj]
      rw [hyeq]
      exact hm.2
    have hlt : intCount ystar < intCount y' := by
      refine Finset.card_lt_card (lt_of_le_of_ne hsub ?_)
      intro heq
      rcases hhit with ⟨hui, rfl⟩ | ⟨huj, rfl⟩
      · have hi_mem : i ∈ Finset.univ.filter (fun m : Fin d => y' m = 0 ∨ y' m = 1) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ i, by simpa [y', Pi.add_apply, Pi.smul_apply] using hhit_end i hui⟩
        rw [← heq, Finset.mem_filter] at hi_mem
        rcases hi_mem.2 with h0 | h1 <;> linarith
      · have hj_mem : j ∈ Finset.univ.filter (fun m : Fin d => y' m = 0 ∨ y' m = 1) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ j, by simpa [y', Pi.add_apply, Pi.smul_apply] using hhit_end j huj⟩
        rw [← heq, Finset.mem_filter] at hj_mem
        rcases hj_mem.2 with h0 | h1 <;> linarith
    exact not_lt_of_ge (hystar_max y' hy'M) hlt
  have hex_frac : ∃ k : Fin d, 0 < ystar k ∧ ystar k < 1 := by
    by_contra hall
    push_neg at hall
    let v : Fin d → Bool := fun i => if ystar i = 1 then true else false
    have hv_eq : cornerVec v = ystar := by
      ext i
      have hi := hystarM.1.1 i
      simp only [cornerVec, v]
      by_cases h0 : ystar i = 0
      · have h1 : ystar i ≠ 1 := by linarith
        simp [h0, h1]
      · have hpos : 0 < ystar i := lt_of_le_of_ne hi.1 (Ne.symm h0)
        have h1 : ystar i = 1 := le_antisymm hi.2 (hall i hpos)
        simp [h1]
    have hv_face : inFace x v := by
      intro i
      refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
      · have hy0 : ystar i = 0 := (hystarM.1.2.1 i).1 hx0
        have hy1 : ystar i ≠ 1 := by linarith
        simp [v, hy1]
      · have hy1 : ystar i = 1 := (hystarM.1.2.1 i).2 hx1
        simp [v, hy1]
    exact hno v hv_face ⟨hv_eq ▸ hystar_Y, hv_eq ▸ hystar_Z⟩
  obtain ⟨k, hk0, hk1⟩ := hex_frac
  have hother : ∀ i : Fin d, i ≠ k → ystar i = 0 ∨ ystar i = 1 := by
    intro i hik
    have hi := hystarM.1.1 i
    by_cases h0 : ystar i = 0
    · exact Or.inl h0
    · by_cases h1 : ystar i = 1
      · exact Or.inr h1
      · exact absurd (hatmost_one i k (lt_of_le_of_ne hi.1 (Ne.symm h0))
          (lt_of_le_of_ne hi.2 h1) hk0 hk1) hik
  let v0' : Fin d → Bool := fun i => if i = k then false else if ystar i = 1 then true else false
  let v1' : Fin d → Bool := fun i => if i = k then true else if ystar i = 1 then true else false
  have hv0'_face : inFace x v0' := by
    intro i
    refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
    · have hy0 : ystar i = 0 := (hystarM.1.2.1 i).1 hx0
      have hik : i ≠ k := fun h => by subst h; linarith
      have hy1 : ystar i ≠ 1 := by linarith
      simp [v0', hik, hy1]
    · have hy1 : ystar i = 1 := (hystarM.1.2.1 i).2 hx1
      have hik : i ≠ k := fun h => by subst h; linarith
      simp [v0', hik, hy1]
  have hv1'_face : inFace x v1' := by
    intro i
    refine ⟨fun hx0 => ?_, fun hx1 => ?_⟩
    · have hy0 : ystar i = 0 := (hystarM.1.2.1 i).1 hx0
      have hik : i ≠ k := fun h => by subst h; linarith
      have hy1 : ystar i ≠ 1 := by linarith
      simp [v1', hik, hy1]
    · have hy1 : ystar i = 1 := (hystarM.1.2.1 i).2 hx1
      have hik : i ≠ k := fun h => by subst h; linarith
      simp [v1', hik, hy1]
  let t₀ : ℝ := ystar k
  have hystar_comb : ystar = (1 - t₀) • cornerVec v0' + t₀ • cornerVec v1' := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerVec, v0', v1']
    by_cases hik : i = k
    · subst hik
      simp [t₀]
    · simp only [hik, ↓reduceIte]
      rcases hother i hik with h0 | h1
      · have hne1 : ystar i ≠ 1 := by linarith
        simp [h0, hne1]
      · simp [h1]
  have hY_comb : (1 - t₀) * Y (cornerVec v0') + t₀ * Y (cornerVec v1') ≤ 0 := by
    rw [← affine_comb, ← hystar_comb]
    exact hystar_Y
  have hZ_comb : (1 - t₀) * Z (cornerVec v0') + t₀ * Z (cornerVec v1') ≤ 0 := by
    rw [← affine_comb, ← hystar_comb]
    exact hystar_Z
  have hdiff_v : cornerVec v1' - cornerVec v0' = Pi.single k (1 : ℝ) := by
    ext i
    simp only [Pi.sub_apply, cornerVec, v0', v1']
    by_cases hik : i = k
    · subst hik
      simp [Pi.single_apply]
    · simp only [hik, ↓reduceIte, Pi.single_apply, Ne.symm hik]
      by_cases h1 : ystar i = 1 <;> simp [h1]
  have hv1'_ne_zero : v1' ≠ zeroCorner d := by
    intro h
    have := congrFun h k
    simp [v1', zeroCorner] at this
  by_cases hYv0 : Y (cornerVec v0') ≤ 0
  · have hZv0 : 0 < Z (cornerVec v0') := by
      by_contra hle
      exact hno v0' hv0'_face ⟨hYv0, not_lt.mp hle⟩
    have hZv1 : Z (cornerVec v1') ≤ 0 := by
      by_contra hgt
      push_neg at hgt
      have h1 : 0 < (1 - t₀) * Z (cornerVec v0') := mul_pos (by linarith) hZv0
      have h2 : 0 < t₀ * Z (cornerVec v1') := mul_pos hk0 hgt
      linarith
    have hYv1 : 0 < Y (cornerVec v1') := by
      by_contra hle
      exact hno v1' hv1'_face ⟨not_lt.mp hle, hZv1⟩
    refine ⟨k, v0', v1', t₀, 1, hv0'_face, hv1'_face, hk0, hk1, Or.inl rfl,
      by simp [hdiff_v], ?_, hYv0, hZv0, hYv1, hZv1, hY_comb, hZ_comb⟩
    intro hv0_zero
    ext i
    have hi := congrFun hv0_zero i
    simp only [v0', v1', eVec, zeroCorner, Function.update_apply] at hi ⊢
    by_cases hik : i = k
    · subst hik; simp
    · simp only [hik, ↓reduceIte] at hi ⊢
      exact hi
  · push_neg at hYv0
    have hYv1 : Y (cornerVec v1') ≤ 0 := by
      by_contra hgt
      push_neg at hgt
      have h1 : 0 < (1 - t₀) * Y (cornerVec v0') := mul_pos (by linarith) hYv0
      have h2 : 0 < t₀ * Y (cornerVec v1') := mul_pos hk0 hgt
      linarith
    have hZv1 : 0 < Z (cornerVec v1') := by
      by_contra hle
      exact hno v1' hv1'_face ⟨hYv1, not_lt.mp hle⟩
    have hZv0 : Z (cornerVec v0') ≤ 0 := by
      by_contra hgt
      push_neg at hgt
      have h1 : 0 < (1 - t₀) * Z (cornerVec v0') := mul_pos (by linarith) hgt
      have h2 : 0 < t₀ * Z (cornerVec v1') := mul_pos hk0 hZv1
      linarith
    refine ⟨k, v1', v0', 1 - t₀, -1, hv1'_face, hv0'_face, by linarith, by linarith,
      Or.inr rfl, ?_, fun h => absurd h hv1'_ne_zero, hYv1, hZv1, hYv0, hZv0, ?_, ?_⟩
    · rw [neg_one_smul, ← hdiff_v]
      abel
    · linarith
    · linarith

/-! ### Normalized core proof (`v₀ = 0`, `f 0 < 0`, `g 0 ≤ 1/2`) -/

private lemma twoHeightsCube_illuminates_normalized
    {d : ℕ} (hd : 1 ≤ d)
    (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (ha : ∀ i : Fin d, |f.linear (Pi.single i 1)| ≤ 1)
    (hb : ∀ i : Fin d, |g.linear (Pi.single i 1)| ≤ 1)
    (hminor : ∀ i j : Fin d,
      |f.linear (Pi.single i 1) * g.linear (Pi.single j 1) -
        f.linear (Pi.single j 1) * g.linear (Pi.single i 1)| ≤ 1)
    (hEnd : AttainsEndpoints
      {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1})
    (hf_range : f '' {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1} =
      Set.Icc (0 : ℝ) 1)
    (hg_range : g '' {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1} =
      Set.Icc (0 : ℝ) 1)
    (hf0 : f 0 < 0)
    (hg0 : g 0 ≤ 1 / 2)
    (hv₀_f : ∀ v : Fin d → Bool, unitIntervalExcess (f (cornerVec v)) ≤ -f 0)
    (hv₀_g : ∀ v : Fin d → Bool, unitIntervalExcess (g (cornerVec v)) ≤ -f 0) :
    ∃ w : {v : Fin d → Bool // v ≠ zeroCorner d} → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      (∀ (v : {v : Fin d → Bool // v ≠ zeroCorner d}) (i : Fin d),
        v.1 = eVec i → 0 < f.linear (w v)) ∧
      Illuminates
        {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1}
        (Set.range w) := by
  classical
  set K : Set (Fin d → ℝ) := {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1}
  set s : ℝ := -f 0
  have hs_pos : 0 < s := by linarith
  have hK_sub : K ⊆ unitCube d := fun _ hx => hx.1
  obtain ⟨p₀, hp₀⟩ := exists_mem_openK f g K rfl hEnd hf_range hg_range
  have hopen_int : openK f g ⊆ intrinsicInterior ℝ K := openK_subset_intrinsicInterior f g hp₀
  have hK_closed : IsClosed K := K_isClosed f g
  have hfe_le : ∀ i : Fin d, f (cornerVec (eVec i)) ≤ 1 - s := by
    intro i
    rw [cornerVec_eVec, affine_eq_zero_add_linear]
    linarith [(abs_le.mp (ha i)).2]
  have hfe_lt1 : ∀ i : Fin d, f (cornerVec (eVec i)) < 1 := fun i =>
    lt_of_le_of_lt (hfe_le i) (by linarith)
  let isNeighbor (v : Fin d → Bool) : Prop := ∃ i : Fin d, v = eVec i
  let inOpenSq (v : Fin d → Bool) : Prop :=
    f (cornerVec v) ∈ Set.Ioo (0 : ℝ) 1 ∧ g (cornerVec v) ∈ Set.Ioo (0 : ℝ) 1
  let hasNegUnitCol : Prop :=
    ∃ i : Fin d, f.linear (Pi.single i 1) * g.linear (Pi.single i 1) = -1
  let fLow (v : Fin d → Bool) : Prop := f (cornerVec v) ≤ 1 / 2 ∨ isNeighbor v
  let gLow (v : Fin d → Bool) : Prop :=
    g (cornerVec v) < 1 / 2 ∨
      (g (cornerVec v) = 1 / 2 ∧ (if hasNegUnitCol then fLow v else ¬ fLow v))
  have hex_w : ∀ v : {v : Fin d → Bool // v ≠ zeroCorner d},
      ∃ w : Fin d → ℝ,
        IsStrictlyInwardAtCorner v.1 w ∧
        (¬ inOpenSq v.1 →
          (fLow v.1 → 0 < f.linear w) ∧ (¬ fLow v.1 → f.linear w < 0) ∧
          (gLow v.1 → 0 < g.linear w) ∧ (¬ gLow v.1 → g.linear w < 0)) ∧
        (inOpenSq v.1 → isNeighbor v.1 →
          0 < f.linear w ∧ (g 0 < 0 → 0 < g.linear w)) := by
    intro ⟨v, hvne⟩
    by_cases hsq : inOpenSq v
    · by_cases hnb : isNeighbor v
      · obtain ⟨i, rfl⟩ := hnb
        obtain ⟨w, hwin, hwf, hwg⟩ := exists_vec_caseB_neighbor f g K rfl hEnd hf0 i
        exact ⟨w, hwin, fun h => absurd hsq h, fun _ _ => ⟨hwf, hwg⟩⟩
      · refine ⟨fun i => if v i then (-1 : ℝ) else 1, ?_, fun h => absurd hsq h,
          fun _ h => absurd h hnb⟩
        intro i
        by_cases hvi : v i = true <;> simp [hvi] <;> linarith
    · let f' : (Fin d → ℝ) →ᵃ[ℝ] ℝ := if fLow v then f else reflectAff f
      let g' : (Fin d → ℝ) →ᵃ[ℝ] ℝ := if gLow v then g else reflectAff g
      have hf'_img : f' '' K = Set.Icc (0 : ℝ) 1 := by
        dsimp [f']; split_ifs
        · exact hf_range
        · exact reflectAff_image_Icc f K hf_range
      have hg'_img : g' '' K = Set.Icc (0 : ℝ) 1 := by
        dsimp [g']; split_ifs
        · exact hg_range
        · exact reflectAff_image_Icc g K hg_range
      have hf'_p₀ : f' p₀ ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp [f']; split_ifs
        · exact hp₀.2.1
        · simp only [reflectAff_apply, Set.mem_Ioo]
          exact ⟨by linarith [hp₀.2.1.2], by linarith [hp₀.2.1.1]⟩
      have hg'_p₀ : g' p₀ ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp [g']; split_ifs
        · exact hp₀.2.2
        · simp only [reflectAff_apply, Set.mem_Ioo]
          exact ⟨by linarith [hp₀.2.2.2], by linarith [hp₀.2.2.1]⟩
      have hf'_lt1 : f' (cornerVec v) < 1 := by
        dsimp [f']; split_ifs with hfl
        · rcases hfl with hle | ⟨i, hi⟩
          · linarith
          · rw [hi]; exact hfe_lt1 i
        · simp only [fLow, not_or, not_le] at hfl
          simp only [reflectAff_apply]
          linarith [hfl.1]
      have hg'_lt1 : g' (cornerVec v) < 1 := by
        dsimp [g']; split_ifs with hgl
        · rcases hgl with hlt | ⟨heq, _⟩ <;> linarith
        · simp only [gLow, not_or, not_lt] at hgl
          simp only [reflectAff_apply]
          linarith [hgl.1]
      have hone_le0 : f' (cornerVec v) ≤ 0 ∨ g' (cornerVec v) ≤ 0 := by
        by_cases hf0v : f (cornerVec v) ≤ 0
        · left
          have hfl : fLow v := Or.inl (by linarith)
          simp [f', hfl, hf0v]
        · by_cases hf1v : 1 ≤ f (cornerVec v)
          · left
            have hnb : ¬ isNeighbor v := by
              rintro ⟨i, hi⟩
              rw [hi] at hf1v
              linarith [hfe_lt1 i]
            have hfl : ¬ fLow v := by
              rintro (hle | hnb')
              · linarith
              · exact hnb hnb'
            simp only [f', hfl, ↓reduceIte, reflectAff_apply]
            linarith
          · by_cases hg0v : g (cornerVec v) ≤ 0
            · right
              have hgl : gLow v := Or.inl (by linarith)
              simp [g', hgl, hg0v]
            · have hg1v : 1 ≤ g (cornerVec v) := by
                by_contra hlt
                exact hsq ⟨⟨not_le.mp hf0v, not_le.mp hf1v⟩, ⟨not_le.mp hg0v, not_le.mp hlt⟩⟩
              right
              have hgl : ¬ gLow v := by
                rintro (hlt | ⟨heq, _⟩) <;> linarith
              simp only [g', hgl, ↓reduceIte, reflectAff_apply]
              linarith
      have hvec : ∃ w : Fin d → ℝ,
          IsStrictlyInwardAtCorner v w ∧ 0 < f'.linear w ∧ 0 < g'.linear w := by
        rcases hone_le0 with hf0' | hg0'
        · exact exists_vec_caseA K hK_sub f' g' hf'_img hg'_img hp₀.1 hf'_p₀ hg'_p₀ v
            hf0' hg'_lt1
        · obtain ⟨w, hwin, hwg', hwf'⟩ :=
            exists_vec_caseA K hK_sub g' f' hg'_img hf'_img hp₀.1 hg'_p₀ hf'_p₀ v
              hg0' hf'_lt1
          exact ⟨w, hwin, hwf', hwg'⟩
      obtain ⟨w, hwin, hwf', hwg'⟩ := hvec
      refine ⟨w, hwin, fun _ => ⟨?_, ?_, ?_, ?_⟩, fun h _ => absurd h hsq⟩
      · intro hfl
        simpa [f', hfl] using hwf'
      · intro hfl
        have : 0 < -f.linear w := by simpa [f', hfl, reflectAff_linear] using hwf'
        linarith
      · intro hgl
        simpa [g', hgl] using hwg'
      · intro hgl
        have : 0 < -g.linear w := by simpa [g', hgl, reflectAff_linear] using hwg'
        linarith
  choose w hw_in hwA hwB using hex_w
  have hw_nb_f : ∀ (v : {v : Fin d → Bool // v ≠ zeroCorner d}) (i : Fin d),
      v.1 = eVec i → 0 < f.linear (w v) := by
    intro v i hvi
    by_cases hsq : inOpenSq v.1
    · exact (hwB v hsq ⟨i, hvi⟩).1
    · exact (hwA v hsq).1 (Or.inr ⟨i, hvi⟩)
  refine ⟨w, hw_in, hw_nb_f, ?_⟩
  -- Key illumination helper from an in-face corner with verified height signs
  have hillum_of_corner : ∀ {x : Fin d → ℝ} (hxK : x ∈ K)
      (v : {v : Fin d → Bool // v ≠ zeroCorner d}) (hv_face : inFace x v.1),
      (f x = 0 → 0 < f.linear (w v)) →
      (f x = 1 → f.linear (w v) < 0) →
      (g x = 0 → 0 < g.linear (w v)) →
      (g x = 1 → g.linear (w v) < 0) →
      ∃ u ∈ Set.range w, IlluminatesBy K u x := by
    intro x hxK v hv_face hf0x hf1x hg0x hg1x
    refine ⟨w v, ⟨v, rfl⟩, ?_⟩
    obtain ⟨t, ht_pos, ht_open⟩ := exists_pos_add_smul_mem_openK f g hxK
      (fun i hx0 => by
        have hvi : v.1 i = false := (hv_face i).1 hx0
        have := hw_in v i
        simpa [hvi] using this)
      (fun i hx1 => by
        have hvi : v.1 i = true := (hv_face i).2 hx1
        have := hw_in v i
        simpa [hvi] using this)
      hf0x hf1x hg0x hg1x
    exact ⟨t, ht_pos, hopen_int ht_open⟩
  -- Key omitted-corner lemma
  have homitted : ∀ {x : Fin d → ℝ} (hxK : x ∈ K),
      inFace x (zeroCorner d) → g 0 ≤ 0 → g x = 0 →
      ∃ i : Fin d, inFace x (eVec i) ∧
        0 < f.linear (w ⟨eVec i, eVec_ne_zeroCorner i⟩) ∧
        0 < g.linear (w ⟨eVec i, eVec_ne_zeroCorner i⟩) := by
    intro x hxK h0face hg0_le hgx0
    have hpos_ex : ∃ i : Fin d, 0 < x i := by
      by_contra hall
      push_neg at hall
      have hx0 : x = 0 := by
        ext i
        exact le_antisymm (hall i) (hxK.1 i).1
      rw [hx0] at hxK
      linarith [hxK.2.1.1]
    have hface_e : ∀ i : Fin d, 0 < x i → inFace x (eVec i) := by
      intro i hxi j
      refine ⟨fun hxj0 => ?_, fun hxj1 => ?_⟩
      · have hji : j ≠ i := fun h => by subst h; linarith
        simp [eVec, zeroCorner, Function.update_apply, hji]
      · have := (h0face j).2 hxj1
        simp [zeroCorner] at this
    by_cases hneg_nb : ∃ i : Fin d, 0 < x i ∧ g (cornerVec (eVec i)) ≤ 0
    · obtain ⟨i, hxi, hgi⟩ := hneg_nb
      have hsq : ¬ inOpenSq (eVec i) := fun h => by linarith [h.2.1]
      refine ⟨i, hface_e i hxi,
        hw_nb_f ⟨eVec i, eVec_ne_zeroCorner i⟩ i rfl,
        (hwA ⟨eVec i, eVec_ne_zeroCorner i⟩ hsq).2.2.1 (Or.inl (by linarith))⟩
    · push_neg at hneg_nb
      have hge_diff : ∀ i : Fin d, g.linear (Pi.single i 1) = g (cornerVec (eVec i)) - g 0 := by
        intro i
        rw [cornerVec_eVec, affine_eq_zero_add_linear]
        ring
      have hgx_sum : g 0 + ∑ i : Fin d, (g (cornerVec (eVec i)) - g 0) * x i = 0 := by
        have := affine_eq_zero_add_linear g x
        rw [linear_eq_sum] at this
        have hcongr : ∑ i : Fin d, g.linear (Pi.single i 1) * x i =
            ∑ i : Fin d, (g (cornerVec (eVec i)) - g 0) * x i :=
          Finset.sum_congr rfl fun i _ => by rw [hge_diff i]
        linarith
      obtain ⟨i₀, hi₀⟩ := hpos_ex
      have hg0_neg : g 0 < 0 := by
        by_contra hge
        have hg0_eq : g 0 = 0 := le_antisymm hg0_le (not_lt.mp hge)
        have hsum_pos : 0 < ∑ i : Fin d, (g (cornerVec (eVec i)) - g 0) * x i := by
          have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)),
              0 ≤ (g (cornerVec (eVec i)) - g 0) * x i := by
            intro i _
            by_cases hxi : x i = 0
            · simp [hxi]
            · have hpos : 0 < x i := lt_of_le_of_ne (hxK.1 i).1 (Ne.symm hxi)
              have hgi := hneg_nb i hpos
              exact mul_nonneg (by linarith) hpos.le
          have hterm : 0 < (g (cornerVec (eVec i₀)) - g 0) * x i₀ :=
            mul_pos (by linarith [hneg_nb i₀ hi₀]) hi₀
          have hle := Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
          linarith
        linarith
      have hsum_x_lt1 : ∑ i : Fin d, x i < 1 := by
        have hlt : ∑ i : Fin d, (-g 0) * x i <
            ∑ i : Fin d, (g (cornerVec (eVec i)) - g 0) * x i := by
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · by_cases hxi : x i = 0
            · simp [hxi]
            · have hpos : 0 < x i := lt_of_le_of_ne (hxK.1 i).1 (Ne.symm hxi)
              exact mul_le_mul_of_nonneg_right (by linarith [hneg_nb i hpos]) hpos.le
          · exact mul_lt_mul_of_pos_right (by linarith [hneg_nb i₀ hi₀]) hi₀
        rw [← Finset.mul_sum] at hlt
        by_contra hge
        have h1 : (-g 0) * 1 ≤ (-g 0) * ∑ i : Fin d, x i :=
          mul_le_mul_of_nonneg_left (not_lt.mp hge) (by linarith)
        rw [mul_one] at h1
        linarith
      have hfx_exp : f x = (1 - ∑ i : Fin d, x i) * f 0 +
          ∑ i : Fin d, f (cornerVec (eVec i)) * x i := by
        rw [affine_eq_zero_add_linear, linear_eq_sum]
        have hfe_diff : ∀ i : Fin d,
            f.linear (Pi.single i 1) * x i = f (cornerVec (eVec i)) * x i - f 0 * x i := by
          intro i
          rw [cornerVec_eVec, affine_eq_zero_add_linear]
          ring
        have hcongr : ∑ i : Fin d, f.linear (Pi.single i 1) * x i =
            ∑ i : Fin d, (f (cornerVec (eVec i)) * x i - f 0 * x i) :=
          Finset.sum_congr rfl fun i _ => hfe_diff i
        rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      have hsum_f_pos : 0 < ∑ i : Fin d, f (cornerVec (eVec i)) * x i := by
        have hterm_neg : (1 - ∑ i : Fin d, x i) * f 0 < 0 :=
          mul_neg_of_pos_of_neg (by linarith) hf0
        linarith [hxK.2.1.1]
      have hex_fi : ∃ i : Fin d, 0 < f (cornerVec (eVec i)) * x i := by
        by_contra hall
        push_neg at hall
        have := Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) => hall i)
        linarith
      obtain ⟨i, hfi_mul⟩ := hex_fi
      have hxi_pos : 0 < x i := by
        by_contra hle
        have hxi0 : x i = 0 := le_antisymm (not_lt.mp hle) (hxK.1 i).1
        simp [hxi0] at hfi_mul
      have hfi_pos : 0 < f (cornerVec (eVec i)) := by
        by_contra hle
        have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hxi_pos.le
        linarith
      have hgi_pos : 0 < g (cornerVec (eVec i)) := hneg_nb i hxi_pos
      have hgi_lt1 : g (cornerVec (eVec i)) < 1 := by
        rw [cornerVec_eVec, affine_eq_zero_add_linear]
        linarith [(abs_le.mp (hb i)).2]
      have hsq : inOpenSq (eVec i) := ⟨⟨hfi_pos, hfe_lt1 i⟩, ⟨hgi_pos, hgi_lt1⟩⟩
      have hB := hwB ⟨eVec i, eVec_ne_zeroCorner i⟩ hsq ⟨i, rfl⟩
      exact ⟨i, hface_e i hxi_pos, hB.1, hB.2 hg0_neg⟩
  -- Main illumination proof for x ∈ intrinsicFrontier ℝ K
  intro x hxFr
  rw [intrinsicFrontier_eq_sdiff hK_closed] at hxFr
  have hxK : x ∈ K := hxFr.1
  have hpos_ex : ∃ i : Fin d, 0 < x i := by
    by_contra hall
    push_neg at hall
    have hx0 : x = 0 := by
      ext i
      exact le_antisymm (hall i) (hxK.1 i).1
    rw [hx0] at hxK
    linarith [hxK.2.1.1]
  -- Case split on active heights among f, g at x
  by_cases hf_act : f x = 0 ∨ f x = 1
  · by_cases hg_act : g x = 0 ∨ g x = 1
    · -- Two active heights at x
      let sf : Bool := if f x = 1 then true else false
      let sg : Bool := if g x = 1 then true else false
      let Y : (Fin d → ℝ) →ᵃ[ℝ] ℝ := if sf then reflectAff f else f
      let Z : (Fin d → ℝ) →ᵃ[ℝ] ℝ := if sg then reflectAff g else g
      have hsf_cases : sf = false ∨ sf = true := by dsimp [sf]; split_ifs <;> simp
      have hsg_cases : sg = false ∨ sg = true := by dsimp [sg]; split_ifs <;> simp
      have hYx : Y x = 0 := by
        rcases hf_act with h0 | h1
        · have hsf : sf = false := by simp [sf, h0]
          simp [Y, hsf, h0]
        · have hsf : sf = true := by simp [sf, h1]
          simp [Y, hsf, h1, reflectAff_apply]
      have hZx : Z x = 0 := by
        rcases hg_act with h0 | h1
        · have hsg : sg = false := by simp [sg, h0]
          simp [Z, hsg, h0]
        · have hsg : sg = true := by simp [sg, h1]
          simp [Z, hsg, h1, reflectAff_apply]
      have hillum_YZ : ∀ (v : {v : Fin d → Bool // v ≠ zeroCorner d}),
          inFace x v.1 → 0 < Y.linear (w v) → 0 < Z.linear (w v) →
          ∃ u ∈ Set.range w, IlluminatesBy K u x := by
        intro v hv_face hYw hZw
        refine hillum_of_corner hxK v hv_face ?_ ?_ ?_ ?_
        · intro h0
          have hsf : sf = false := by simp [sf, h0]
          simpa [Y, hsf] using hYw
        · intro h1
          have hsf : sf = true := by simp [sf, h1]
          have : 0 < -f.linear (w v) := by simpa [Y, hsf, reflectAff_linear] using hYw
          linarith
        · intro h0
          have hsg : sg = false := by simp [sg, h0]
          simpa [Z, hsg] using hZw
        · intro h1
          have hsg : sg = true := by simp [sg, h1]
          have : 0 < -g.linear (w v) := by simpa [Z, hsg, reflectAff_linear] using hZw
          linarith
      have hY_not_sq : ∀ v : Fin d → Bool, Y (cornerVec v) ≤ 0 → ¬ inOpenSq v := by
        intro v hYv hsq
        rcases hsf_cases with hsf | hsf
        · simp only [Y, hsf, Bool.false_eq_true, ↓reduceIte] at hYv
          linarith [hsq.1.1]
        · simp only [Y, hsf, ↓reduceIte, reflectAff_apply] at hYv
          linarith [hsq.1.2]
      have hZ_not_sq : ∀ v : Fin d → Bool, Z (cornerVec v) ≤ 0 → ¬ inOpenSq v := by
        intro v hZv hsq
        rcases hsg_cases with hsg | hsg
        · simp only [Z, hsg, Bool.false_eq_true, ↓reduceIte] at hZv
          linarith [hsq.2.1]
        · simp only [Z, hsg, ↓reduceIte, reflectAff_apply] at hZv
          linarith [hsq.2.2]
      have hY_le0_good : ∀ (v : {v : Fin d → Bool // v ≠ zeroCorner d}),
          Y (cornerVec v.1) ≤ 0 → 0 < Y.linear (w v) := by
        intro v hYv
        have hnsq := hY_not_sq v.1 hYv
        have hA := hwA v hnsq
        rcases hsf_cases with hsf | hsf
        · simp only [Y, hsf, Bool.false_eq_true, ↓reduceIte] at hYv ⊢
          exact hA.1 (Or.inl (by linarith))
        · simp only [Y, hsf, ↓reduceIte, reflectAff_apply, reflectAff_linear] at hYv ⊢
          have hnb : ¬ isNeighbor v.1 := by
            rintro ⟨i, hi⟩
            rw [hi] at hYv
            linarith [hfe_lt1 i]
          have hnfl : ¬ fLow v.1 := by
            rintro (hle | hnb')
            · linarith
            · exact hnb hnb'
          linarith [hA.2.1 hnfl]
      have hZ_lt_half_good : ∀ (v : {v : Fin d → Bool // v ≠ zeroCorner d}),
          ¬ inOpenSq v.1 → Z (cornerVec v.1) < 1 / 2 → 0 < Z.linear (w v) := by
        intro v hnsq hZv
        have hA := hwA v hnsq
        rcases hsg_cases with hsg | hsg
        · simp only [Z, hsg, Bool.false_eq_true, ↓reduceIte] at hZv ⊢
          exact hA.2.2.1 (Or.inl hZv)
        · simp only [Z, hsg, ↓reduceIte, reflectAff_apply, reflectAff_linear] at hZv ⊢
          have hngl : ¬ gLow v.1 := by
            rintro (hlt | ⟨heq, _⟩) <;> linarith
          linarith [hA.2.2.2 hngl]
      by_cases hcor : ∃ v : Fin d → Bool,
          inFace x v ∧ Y (cornerVec v) ≤ 0 ∧ Z (cornerVec v) ≤ 0
      · obtain ⟨v, hv_face, hYv, hZv⟩ := hcor
        by_cases hv0 : v = zeroCorner d
        · subst hv0
          rw [cornerVec_zeroCorner] at hYv hZv
          have hsf : sf = false := by
            rcases hsf_cases with h | h
            · exact h
            · simp only [Y, h, ↓reduceIte, reflectAff_apply] at hYv
              linarith
          have hsg : sg = false := by
            rcases hsg_cases with h | h
            · exact h
            · simp only [Z, h, ↓reduceIte, reflectAff_apply] at hZv
              linarith
          have hg0_le : g 0 ≤ 0 := by simpa [Z, hsg] using hZv
          have hgx0 : g x = 0 := by simpa [Z, hsg] using hZx
          obtain ⟨i, hfi, hwf, hwg⟩ := homitted hxK hv_face hg0_le hgx0
          refine hillum_YZ ⟨eVec i, eVec_ne_zeroCorner i⟩ hfi ?_ ?_
          · simpa [Y, hsf] using hwf
          · simpa [Z, hsg] using hwg
        · exact hillum_YZ ⟨v, hv0⟩ hv_face (hY_le0_good ⟨v, hv0⟩ hYv)
            (hZ_lt_half_good ⟨v, hv0⟩ (hZ_not_sq v hZv) (by linarith))
      · obtain ⟨k, A, B, t, σ, hA_face, hB_face, ht0, ht1, hσ, hdiff, hA0_imp,
          hYA, hZA, hYB, hZB, hYt, hZt⟩ :=
          exists_edge_point_of_no_corner Y Z hxK.1 hYx hZx
            (fun v hv ⟨h1, h2⟩ => hcor ⟨v, hv, h1, h2⟩)
        set r : ℝ := -Y (cornerVec A)
        set p : ℝ := Z (cornerVec A)
        set q : ℝ := Y (cornerVec B)
        set u : ℝ := -Z (cornerVec B)
        have hr_nonneg : 0 ≤ r := by linarith
        have hu_nonneg : 0 ≤ u := by linarith
        have hr_le_s : r ≤ s := by
          have hex := hv₀_f A
          have hYex : unitIntervalExcess (Y (cornerVec A)) = unitIntervalExcess (f (cornerVec A)) := by
            rcases hsf_cases with hsf | hsf
            · simp [Y, hsf]
            · simp [Y, hsf, reflectAff_apply, unitIntervalExcess_reflect]
          have : -Y (cornerVec A) ≤ unitIntervalExcess (Y (cornerVec A)) := le_max_left _ _
          linarith
        have hu_le_s : u ≤ s := by
          have hex := hv₀_g B
          have hZex : unitIntervalExcess (Z (cornerVec B)) = unitIntervalExcess (g (cornerVec B)) := by
            rcases hsg_cases with hsg | hsg
            · simp [Z, hsg]
            · simp [Z, hsg, reflectAff_apply, unitIntervalExcess_reflect]
          have : -Z (cornerVec B) ≤ unitIntervalExcess (Z (cornerVec B)) := le_max_left _ _
          linarith
        have hY_lin_k : Y.linear (Pi.single k 1) =
            (if sf then (-1 : ℝ) else 1) * f.linear (Pi.single k 1) := by
          rcases hsf_cases with hsf | hsf <;> simp [Y, hsf, reflectAff_linear]
        have hZ_lin_k : Z.linear (Pi.single k 1) =
            (if sg then (-1 : ℝ) else 1) * g.linear (Pi.single k 1) := by
          rcases hsg_cases with hsg | hsg <;> simp [Z, hsg, reflectAff_linear]
        have hqr_eq : q + r = σ * (if sf then (-1 : ℝ) else 1) * f.linear (Pi.single k 1) := by
          have h1 : Y (cornerVec B) - Y (cornerVec A) =
              σ * Y.linear (Pi.single k 1) := by
            rw [affine_sub, hdiff, map_smul, smul_eq_mul]
          rw [hY_lin_k, ← mul_assoc] at h1
          linarith
        have hpu_eq : -(p + u) = σ * (if sg then (-1 : ℝ) else 1) * g.linear (Pi.single k 1) := by
          have h1 : Z (cornerVec B) - Z (cornerVec A) =
              σ * Z.linear (Pi.single k 1) := by
            rw [affine_sub, hdiff, map_smul, smul_eq_mul]
          rw [hZ_lin_k, ← mul_assoc] at h1
          linarith
        have hqr_le1 : q + r ≤ 1 := by
          have h1 : |σ * (if sf then (-1 : ℝ) else 1)| = 1 := by
            rcases hσ with rfl | rfl <;> rcases hsf_cases with hsf | hsf <;> simp [hsf]
          have h2 : |q + r| ≤ 1 := by
            rw [hqr_eq, abs_mul, h1, one_mul]
            exact ha k
          exact (abs_le.mp h2).2
        have hpu_le1 : p + u ≤ 1 := by
          have h1 : |σ * (if sg then (-1 : ℝ) else 1)| = 1 := by
            rcases hσ with rfl | rfl <;> rcases hsg_cases with hsg | hsg <;> simp [hsg]
          have h2 : |-(p + u)| ≤ 1 := by
            rw [hpu_eq, abs_mul, h1, one_mul]
            exact hb k
          rw [abs_neg] at h2
          exact (abs_le.mp h2).2
        have hpq_le_ru : p * q ≤ r * u := by
          have ht_qr : t * (q + r) ≤ r := by
            have hid : t * (q + r) - r = (1 - t) * Y (cornerVec A) + t * Y (cornerVec B) := by
              dsimp only [q, r]; ring
            linarith
          have hp_tu : p ≤ t * (p + u) := by
            have hid : p - t * (p + u) = (1 - t) * Z (cornerVec A) + t * Z (cornerVec B) := by
              dsimp only [p, u]; ring
            linarith
          have h1 : p * (q + r) ≤ (t * (p + u)) * (q + r) :=
            mul_le_mul_of_nonneg_right hp_tu (by linarith)
          have h2 : (t * (q + r)) * (p + u) ≤ r * (p + u) :=
            mul_le_mul_of_nonneg_right ht_qr (by linarith)
          have h3 : (t * (p + u)) * (q + r) = (t * (q + r)) * (p + u) := by ring
          have h4 : p * (q + r) ≤ r * (p + u) := by linarith
          linarith [show p * (q + r) = p * q + p * r by ring,
                    show r * (p + u) = p * r + r * u by ring]
        have hr_pos : 0 < r := by
          by_contra hle
          have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hr_nonneg
          have hpq : 0 < p * q := mul_pos hZA hYB
          rw [hr0, zero_mul] at hpq_le_ru
          linarith
        have hu_pos : 0 < u := by
          by_contra hle
          have hu0 : u = 0 := le_antisymm (not_lt.mp hle) hu_nonneg
          have hpq : 0 < p * q := mul_pos hZA hYB
          rw [hu0, mul_zero] at hpq_le_ru
          linarith
        have hB_ne : B ≠ zeroCorner d := by
          intro hB0
          have hY0 : Y 0 = q := by
            rw [← cornerVec_zeroCorner, ← hB0]
          rcases hsf_cases with hsf | hsf
          · simp only [Y, hsf, Bool.false_eq_true, ↓reduceIte] at hY0
            linarith
          · simp only [Y, hsf, ↓reduceIte, reflectAff_apply] at hY0
            linarith
        have hZB_good : 0 < Z.linear (w ⟨B, hB_ne⟩) :=
          hZ_lt_half_good ⟨B, hB_ne⟩ (hZ_not_sq B hZB) (by linarith)
        by_cases hA0 : A = zeroCorner d
        · have hsf : sf = false := by
            rcases hsf_cases with h | h
            · exact h
            · have hY0 : Y 0 ≤ 0 := by
                rw [← cornerVec_zeroCorner, ← hA0]
                exact hYA
              simp only [Y, h, ↓reduceIte, reflectAff_apply] at hY0
              exfalso
              linarith
          have hB_eq : B = eVec k := hA0_imp hA0
          have hYB_good : 0 < Y.linear (w ⟨B, hB_ne⟩) := by
            have := hw_nb_f ⟨B, hB_ne⟩ k hB_eq
            simpa [Y, hsf] using this
          exact hillum_YZ ⟨B, hB_ne⟩ hB_face hYB_good hZB_good
        · have hYA_good : 0 < Y.linear (w ⟨A, hA0⟩) := hY_le0_good ⟨A, hA0⟩ hYA
          by_cases hYB_good : 0 < Y.linear (w ⟨B, hB_ne⟩)
          · exact hillum_YZ ⟨B, hB_ne⟩ hB_face hYB_good hZB_good
          · have hB_nsq : ¬ inOpenSq B := hZ_not_sq B hZB
            have hA_nsq : ¬ inOpenSq A := hY_not_sq A hYA
            have hq_ge : 1 / 2 ≤ q ∨ s ≤ q := by
              have hBA := hwA ⟨B, hB_ne⟩ hB_nsq
              rcases hsf_cases with hsf | hsf
              · left
                have hnfl : ¬ fLow B := by
                  intro hfl
                  exact hYB_good (by simpa [Y, hsf] using hBA.1 hfl)
                have hgt : 1 / 2 < f (cornerVec B) := not_le.mp (fun h => hnfl (Or.inl h))
                have hq_eq : q = f (cornerVec B) := by simp [q, Y, hsf]
                linarith
              · have hfl : fLow B := by
                  by_contra hnfl
                  have hlt := hBA.2.1 hnfl
                  exact hYB_good (by simp only [Y, hsf, ↓reduceIte, reflectAff_linear]; linarith)
                have hq_eq : q = 1 - f (cornerVec B) := by simp [q, Y, hsf, reflectAff_apply]
                rcases hfl with hle | ⟨j, hBj⟩
                · left; linarith
                · right
                  rw [hBj] at hq_eq
                  linarith [hfe_le j]
            have hr_le_q : r ≤ q := by
              rcases hq_ge with h1 | h2 <;> linarith
            have hp_le_u : p ≤ u := by
              have h1 : q * p ≤ q * u := by
                have h2 : r * u ≤ q * u := mul_le_mul_of_nonneg_right hr_le_q hu_nonneg
                linarith [mul_comm q p]
              exact le_of_mul_le_mul_left h1 hYB
            have hp_le_half : p ≤ 1 / 2 := by linarith
            by_cases hp_lt : p < 1 / 2
            · exact hillum_YZ ⟨A, hA0⟩ hA_face hYA_good
                (hZ_lt_half_good ⟨A, hA0⟩ hA_nsq hp_lt)
            · have hp_eq : p = 1 / 2 := le_antisymm hp_le_half (not_lt.mp hp_lt)
              have hu_eq : u = 1 / 2 := by linarith
              have hq_half : 1 / 2 ≤ q := by
                rcases hq_ge with h1 | h2 <;> linarith
              have hq_le_r : q ≤ r := by
                rw [hp_eq, hu_eq] at hpq_le_ru
                linarith
              have hq_eq : q = 1 / 2 := by linarith
              have hr_eq : r = 1 / 2 := by linarith
              have hqr1 : q + r = 1 := by linarith
              have hpu1 : -(p + u) = -1 := by linarith
              have hprod_eq :
                  ((if sf then (-1 : ℝ) else 1) * (if sg then (-1 : ℝ) else 1)) *
                    (f.linear (Pi.single k 1) * g.linear (Pi.single k 1)) = -1 := by
                have hmul : (q + r) * (-(p + u)) = -1 := by rw [hqr1, hpu1]; ring
                rw [hqr_eq, hpu_eq] at hmul
                have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
                calc ((if sf then (-1 : ℝ) else 1) * (if sg then (-1 : ℝ) else 1)) *
                      (f.linear (Pi.single k 1) * g.linear (Pi.single k 1))
                    = (σ * σ) * (((if sf then (-1 : ℝ) else 1) * (if sg then (-1 : ℝ) else 1)) *
                        (f.linear (Pi.single k 1) * g.linear (Pi.single k 1))) := by
                        rw [hσsq, one_mul]
                  _ = (σ * (if sf then (-1 : ℝ) else 1) * f.linear (Pi.single k 1)) *
                        (σ * (if sg then (-1 : ℝ) else 1) * g.linear (Pi.single k 1)) := by ring
                  _ = -1 := hmul
              have hgA_half : g (cornerVec A) = 1 / 2 := by
                have hZeq : Z (cornerVec A) = 1 / 2 := hp_eq
                rcases hsg_cases with hsg | hsg
                · simpa [Z, hsg] using hZeq
                · simp only [Z, hsg, ↓reduceIte, reflectAff_apply] at hZeq
                  linarith
              have hAA := hwA ⟨A, hA0⟩ hA_nsq
              have hfLowA_iff : fLow A ↔ sf = false := by
                rcases hsf_cases with hsf | hsf
                · refine ⟨fun _ => hsf, fun _ => ?_⟩
                  by_contra hnfl
                  have := hAA.2.1 hnfl
                  simp only [Y, hsf, Bool.false_eq_true, ↓reduceIte] at hYA_good
                  linarith
                · refine ⟨fun hfl => ?_, fun h => by rw [hsf] at h; exact absurd h (by decide)⟩
                  have := hAA.1 hfl
                  simp only [Y, hsf, ↓reduceIte, reflectAff_linear] at hYA_good
                  linarith
              have hZA_good : 0 < Z.linear (w ⟨A, hA0⟩) := by
                by_cases hsame : sf = sg
                · have hab : f.linear (Pi.single k 1) * g.linear (Pi.single k 1) = -1 := by
                    rw [hsame] at hprod_eq
                    rcases hsg_cases with hsg | hsg <;>
                      (simp only [hsg, Bool.false_eq_true, ↓reduceIte] at hprod_eq; linarith)
                  have hnegCol : hasNegUnitCol := ⟨k, hab⟩
                  rcases hsg_cases with hsg | hsg
                  · have hsf : sf = false := hsame.trans hsg
                    have hflA : fLow A := hfLowA_iff.mpr hsf
                    have hglA : gLow A := Or.inr ⟨hgA_half, by simp [hnegCol, hflA]⟩
                    simpa [Z, hsg] using hAA.2.2.1 hglA
                  · have hsf : sf = true := hsame.trans hsg
                    have hnflA : ¬ fLow A := fun h => by
                      have := hfLowA_iff.mp h
                      rw [hsf] at this
                      exact absurd this (by decide)
                    have hnglA : ¬ gLow A := by
                      rintro (hlt | ⟨_, htie⟩)
                      · linarith
                      · simp [hnegCol, hnflA] at htie
                    have := hAA.2.2.2 hnglA
                    simp only [Z, hsg, ↓reduceIte, reflectAff_linear]
                    linarith
                · have hab : f.linear (Pi.single k 1) * g.linear (Pi.single k 1) = 1 := by
                    rcases hsf_cases with hsf | hsf <;> rcases hsg_cases with hsg | hsg
                    · exact absurd (hsf.trans hsg.symm) hsame
                    · simp only [hsf, hsg, Bool.false_eq_true, ↓reduceIte] at hprod_eq
                      linarith
                    · simp only [hsf, hsg, Bool.false_eq_true, ↓reduceIte] at hprod_eq
                      linarith
                    · exact absurd (hsf.trans hsg.symm) hsame
                  have hnoNegCol : ¬ hasNegUnitCol := by
                    rintro ⟨i, hi⟩
                    exact not_both_unit_col_signs (ha i) (hb i) (ha k) (hb k)
                      (hminor i k) hi hab
                  rcases hsg_cases with hsg | hsg
                  · have hsf : sf = true := by
                      rcases hsf_cases with h | h
                      · exact absurd (h.trans hsg.symm) hsame
                      · exact h
                    have hnflA : ¬ fLow A := fun h => by
                      have := hfLowA_iff.mp h
                      rw [hsf] at this
                      exact absurd this (by decide)
                    have hglA : gLow A := Or.inr ⟨hgA_half, by simp [hnoNegCol, hnflA]⟩
                    simpa [Z, hsg] using hAA.2.2.1 hglA
                  · have hsf : sf = false := by
                      rcases hsf_cases with h | h
                      · exact h
                      · exact absurd (h.trans hsg.symm) hsame
                    have hflA : fLow A := hfLowA_iff.mpr hsf
                    have hnglA : ¬ gLow A := by
                      rintro (hlt | ⟨_, htie⟩)
                      · linarith
                      · simp [hnoNegCol, hflA] at htie
                    have := hAA.2.2.2 hnglA
                    simp only [Z, hsg, ↓reduceIte, reflectAff_linear]
                    linarith
              exact hillum_YZ ⟨A, hA0⟩ hA_face hYA_good hZA_good
    · -- Only f active, g strictly interior
      push_neg at hg_act
      rcases hf_act with hfx0 | hfx1
      · obtain ⟨v, hv_face, hfv⟩ := exists_corner_face_le f hxK.1
        rw [hfx0] at hfv
        by_cases hv0 : v = zeroCorner d
        · subst hv0
          obtain ⟨i, hxi⟩ := hpos_ex
          have hfe_face : inFace x (eVec i) := by
            intro j
            refine ⟨fun hxj0 => ?_, fun hxj1 => ?_⟩
            · have hji : j ≠ i := fun h => by subst h; linarith
              simp [eVec, zeroCorner, Function.update_apply, hji]
            · have := (hv_face j).2 hxj1
              simp [zeroCorner] at this
          exact hillum_of_corner hxK ⟨eVec i, eVec_ne_zeroCorner i⟩ hfe_face
            (fun _ => hw_nb_f ⟨eVec i, eVec_ne_zeroCorner i⟩ i rfl)
            (fun h1 => by linarith)
            (fun h => absurd h hg_act.1)
            (fun h => absurd h hg_act.2)
        · have hnsq : ¬ inOpenSq v := fun h => by linarith [h.1.1]
          exact hillum_of_corner hxK ⟨v, hv0⟩ hv_face
            (fun _ => (hwA ⟨v, hv0⟩ hnsq).1 (Or.inl (by linarith)))
            (fun h1 => by linarith)
            (fun h => absurd h hg_act.1)
            (fun h => absurd h hg_act.2)
      · obtain ⟨v, hv_face, hfv⟩ := exists_corner_face_le (reflectAff f) hxK.1
        simp only [reflectAff_apply, hfx1] at hfv
        have hfv1 : 1 ≤ f (cornerVec v) := by linarith
        have hv0 : v ≠ zeroCorner d := by
          intro h
          rw [h, cornerVec_zeroCorner] at hfv1
          linarith
        have hnb : ¬ isNeighbor v := by
          rintro ⟨i, rfl⟩
          linarith [hfe_lt1 i]
        have hnsq : ¬ inOpenSq v := fun h => by linarith [h.1.2]
        have hnfl : ¬ fLow v := by
          rintro (hle | hnb')
          · linarith
          · exact hnb hnb'
        exact hillum_of_corner hxK ⟨v, hv0⟩ hv_face
          (fun h0 => by linarith)
          (fun _ => (hwA ⟨v, hv0⟩ hnsq).2.1 hnfl)
          (fun h => absurd h hg_act.1)
          (fun h => absurd h hg_act.2)
  · push_neg at hf_act
    by_cases hg_act : g x = 0 ∨ g x = 1
    · -- Only g active, f strictly interior
      rcases hg_act with hgx0 | hgx1
      · obtain ⟨v, hv_face, hgv⟩ := exists_corner_face_le g hxK.1
        rw [hgx0] at hgv
        by_cases hv0 : v = zeroCorner d
        · subst hv0
          rw [cornerVec_zeroCorner] at hgv
          obtain ⟨i, hfi, _, hwg⟩ := homitted hxK hv_face hgv hgx0
          exact hillum_of_corner hxK ⟨eVec i, eVec_ne_zeroCorner i⟩ hfi
            (fun h => absurd h hf_act.1)
            (fun h => absurd h hf_act.2)
            (fun _ => hwg)
            (fun h1 => by linarith)
        · have hnsq : ¬ inOpenSq v := fun h => by linarith [h.2.1]
          exact hillum_of_corner hxK ⟨v, hv0⟩ hv_face
            (fun h => absurd h hf_act.1)
            (fun h => absurd h hf_act.2)
            (fun _ => (hwA ⟨v, hv0⟩ hnsq).2.2.1 (Or.inl (by linarith)))
            (fun h1 => by linarith)
      · obtain ⟨v, hv_face, hgv⟩ := exists_corner_face_le (reflectAff g) hxK.1
        simp only [reflectAff_apply, hgx1] at hgv
        have hgv1 : 1 ≤ g (cornerVec v) := by linarith
        have hv0 : v ≠ zeroCorner d := by
          intro h
          rw [h, cornerVec_zeroCorner] at hgv1
          linarith
        have hnsq : ¬ inOpenSq v := fun h => by linarith [h.2.2]
        have hngl : ¬ gLow v := by
          rintro (hlt | ⟨heq, _⟩) <;> linarith
        exact hillum_of_corner hxK ⟨v, hv0⟩ hv_face
          (fun h => absurd h hf_act.1)
          (fun h => absurd h hf_act.2)
          (fun h0 => by linarith)
          (fun _ => (hwA ⟨v, hv0⟩ hnsq).2.2.2 hngl)
    · -- Neither f nor g active
      push_neg at hg_act
      let v : Fin d → Bool := fun i => if 0 < x i then true else false
      have hv_face : inFace x v := by
        intro i
        refine ⟨fun h0 => by simp [v, h0], fun h1 => by simp [v, h1]⟩
      have hv0 : v ≠ zeroCorner d := by
        obtain ⟨i, hxi⟩ := hpos_ex
        intro h
        have := congrFun h i
        simp [v, zeroCorner, hxi] at this
      exact hillum_of_corner hxK ⟨v, hv0⟩ hv_face
        (fun h => absurd h hf_act.1)
        (fun h => absurd h hf_act.2)
        (fun h => absurd h hg_act.1)
        (fun h => absurd h hg_act.2)

/-! ### Main Theorem -/

/-- Cube-coordinate core of Section 2 (Paper §2, lines 148–280):
given `f, g : (Fin d → ℝ) →ᵃ[ℝ] ℝ` satisfying the `1 × 1` and `2 × 2` minor bounds (1) on
`K = {x ∈ [0, 1]^d | f x ∈ [0, 1] ∧ g x ∈ [0, 1]}` with `K ≠ [0, 1]^d`, every coordinate and
both `f, g` attaining `[0, 1]` on `K`, and a corner `v₀` where `f` attains the global maximum
excess beyond `[0, 1]` over all corners and `{f, g}`, there exist `2^d - 1` strictly inward
orthant lights (one per `v ≠ v₀`), giving the common inward sign for `f` at every neighbor of
`v₀`, that illuminate `K`. -/
theorem twoHeightsCube_illuminates
    {d : ℕ} (hd : 1 ≤ d)
    (f g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (ha : ∀ i : Fin d, |f.linear (Pi.single i 1)| ≤ 1)
    (hb : ∀ i : Fin d, |g.linear (Pi.single i 1)| ≤ 1)
    (hminor : ∀ i j : Fin d,
      |f.linear (Pi.single i 1) * g.linear (Pi.single j 1) -
        f.linear (Pi.single j 1) * g.linear (Pi.single i 1)| ≤ 1)
    (K : Set (Fin d → ℝ))
    (hK_def : K = {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1})
    (hEnd : AttainsEndpoints K)
    (hf_range : f '' K = Set.Icc (0 : ℝ) 1)
    (hg_range : g '' K = Set.Icc (0 : ℝ) 1)
    (hNotCube : K ≠ unitCube d)
    (v₀ : Fin d → Bool)
    (hv₀_f : ∀ v : Fin d → Bool,
      unitIntervalExcess (f (cornerVec v)) ≤ unitIntervalExcess (f (cornerVec v₀)))
    (hv₀_g : ∀ v : Fin d → Bool,
      unitIntervalExcess (g (cornerVec v)) ≤ unitIntervalExcess (f (cornerVec v₀))) :
    ∃ w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      (∀ (v : {v : Fin d → Bool // v ≠ v₀}) (i : Fin d),
        v.1 = Function.update v₀ i (!v₀ i) →
          (f (cornerVec v₀) < 0 → 0 < f.linear (w v)) ∧
          (1 < f (cornerVec v₀) → f.linear (w v) < 0)) ∧
      Illuminates K (Set.range w) := by
  classical
  subst hK_def
  have hs_pos : 0 < unitIntervalExcess (f (cornerVec v₀)) :=
    unitIntervalExcess_pos f g hNotCube v₀ hv₀_f hv₀_g
  let φ : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := flipCube v₀
  let f₁ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := f.comp φ
  let g₁ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := g.comp φ
  let K₁ : Set (Fin d → ℝ) :=
    {x ∈ unitCube d | f₁ x ∈ Set.Icc (0 : ℝ) 1 ∧ g₁ x ∈ Set.Icc (0 : ℝ) 1}
  have hφ_img : φ '' K₁ = {x ∈ unitCube d | f x ∈ Set.Icc (0 : ℝ) 1 ∧ g x ∈ Set.Icc (0 : ℝ) 1} := by
    ext x
    simp only [Set.mem_image, K₁, f₁, g₁, AffineMap.comp_apply, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, ⟨hyu, hyf, hyg⟩, rfl⟩
      exact ⟨(flipCube_mem_unitCube v₀ y).mpr hyu, hyf, hyg⟩
    · intro ⟨hxu, hxf, hxg⟩
      refine ⟨φ x, ⟨(flipCube_mem_unitCube v₀ x).mpr hxu, ?_, ?_⟩, flipCube_invol v₀ x⟩
      · simpa [φ, flipCube_invol] using hxf
      · simpa [φ, flipCube_invol] using hxg
  have hK₁_mem : ∀ x, x ∈ K₁ ↔ φ x ∈ {y ∈ unitCube d | f y ∈ Set.Icc (0 : ℝ) 1 ∧ g y ∈ Set.Icc (0 : ℝ) 1} := by
    intro x
    simp only [K₁, f₁, g₁, φ, AffineMap.comp_apply, Set.mem_setOf_eq, flipCube_mem_unitCube]
  have hf₁_range : f₁ '' K₁ = Set.Icc (0 : ℝ) 1 := by
    rw [← hf_range, ← hφ_img, Set.image_image]
    rfl
  have hg₁_range : g₁ '' K₁ = Set.Icc (0 : ℝ) 1 := by
    rw [← hg_range, ← hφ_img, Set.image_image]
    rfl
  have hEnd₁ : AttainsEndpoints K₁ := by
    intro i
    obtain ⟨⟨x0, hx0K, hx0⟩, ⟨x1, hx1K, hx1⟩⟩ := hEnd i
    have hφx0 : φ x0 ∈ K₁ := (hK₁_mem _).mpr (by simpa [φ, flipCube_invol] using hx0K)
    have hφx1 : φ x1 ∈ K₁ := (hK₁_mem _).mpr (by simpa [φ, flipCube_invol] using hx1K)
    rcases (by cases v₀ i <;> simp : v₀ i = false ∨ v₀ i = true) with hv | hv
    · exact ⟨⟨φ x0, hφx0, by simp [φ, flipCube_apply, hv, hx0]⟩,
             ⟨φ x1, hφx1, by simp [φ, flipCube_apply, hv, hx1]⟩⟩
    · exact ⟨⟨φ x1, hφx1, by simp [φ, flipCube_apply, hv, hx1]⟩,
             ⟨φ x0, hφx0, by simp [φ, flipCube_apply, hv, hx0]⟩⟩
  have hf₁_lin : ∀ i : Fin d,
      f₁.linear (Pi.single i 1) = (if v₀ i then (-1 : ℝ) else 1) * f.linear (Pi.single i 1) := by
    intro i
    show f.linear (flipLin v₀ (Pi.single i 1)) = _
    rw [flipLin_single, map_smul, smul_eq_mul]
  have hg₁_lin : ∀ i : Fin d,
      g₁.linear (Pi.single i 1) = (if v₀ i then (-1 : ℝ) else 1) * g.linear (Pi.single i 1) := by
    intro i
    show g.linear (flipLin v₀ (Pi.single i 1)) = _
    rw [flipLin_single, map_smul, smul_eq_mul]
  have ha₁ : ∀ i : Fin d, |f₁.linear (Pi.single i 1)| ≤ 1 := by
    intro i
    rw [hf₁_lin i, abs_mul]
    rcases (by cases v₀ i <;> simp : v₀ i = false ∨ v₀ i = true) with hv | hv <;> simp [hv, ha i]
  have hb₁ : ∀ i : Fin d, |g₁.linear (Pi.single i 1)| ≤ 1 := by
    intro i
    rw [hg₁_lin i, abs_mul]
    rcases (by cases v₀ i <;> simp : v₀ i = false ∨ v₀ i = true) with hv | hv <;> simp [hv, hb i]
  have hminor₁ : ∀ i j : Fin d,
      |f₁.linear (Pi.single i 1) * g₁.linear (Pi.single j 1) -
        f₁.linear (Pi.single j 1) * g₁.linear (Pi.single i 1)| ≤ 1 := by
    intro i j
    rw [hf₁_lin i, hf₁_lin j, hg₁_lin i, hg₁_lin j]
    have hfac :
        (if v₀ i then (-1 : ℝ) else 1) * f.linear (Pi.single i 1) *
          ((if v₀ j then (-1 : ℝ) else 1) * g.linear (Pi.single j 1)) -
        (if v₀ j then (-1 : ℝ) else 1) * f.linear (Pi.single j 1) *
          ((if v₀ i then (-1 : ℝ) else 1) * g.linear (Pi.single i 1)) =
        ((if v₀ i then (-1 : ℝ) else 1) * (if v₀ j then (-1 : ℝ) else 1)) *
          (f.linear (Pi.single i 1) * g.linear (Pi.single j 1) -
            f.linear (Pi.single j 1) * g.linear (Pi.single i 1)) := by ring
    rw [hfac, abs_mul]
    have hsign : |(if v₀ i then (-1 : ℝ) else 1) * (if v₀ j then (-1 : ℝ) else 1)| = 1 := by
      rcases (by cases v₀ i <;> simp : v₀ i = false ∨ v₀ i = true) with hvi | hvi <;>
        rcases (by cases v₀ j <;> simp : v₀ j = false ∨ v₀ j = true) with hvj | hvj <;>
        simp [hvi, hvj]
    rw [hsign, one_mul]
    exact hminor i j
  have hf₁0 : f₁ 0 = f (cornerVec v₀) := by
    show f (flipCube v₀ 0) = f (cornerVec v₀)
    rw [← cornerVec_zeroCorner, flipCube_cornerVec, flipBool_zeroCorner]
  let flipF : Bool := if 1 < f₁ 0 then true else false
  let flipG : Bool := if 1 / 2 < g₁ 0 then true else false
  let f₂ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := if flipF then reflectAff f₁ else f₁
  let g₂ : (Fin d → ℝ) →ᵃ[ℝ] ℝ := if flipG then reflectAff g₁ else g₁
  have hflipF_cases : flipF = false ∨ flipF = true := by dsimp [flipF]; split_ifs <;> simp
  have hflipG_cases : flipG = false ∨ flipG = true := by dsimp [flipG]; split_ifs <;> simp
  have hf₂_mem : ∀ x, f₂ x ∈ Set.Icc (0 : ℝ) 1 ↔ f₁ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    rcases hflipF_cases with hflF | hflF
    · simp only [f₂, hflF, Bool.false_eq_true, ↓reduceIte]
    · simp only [f₂, hflF, ↓reduceIte, reflectAff_mem_Icc]
  have hg₂_mem : ∀ x, g₂ x ∈ Set.Icc (0 : ℝ) 1 ↔ g₁ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    rcases hflipG_cases with hflG | hflG
    · simp only [g₂, hflG, Bool.false_eq_true, ↓reduceIte]
    · simp only [g₂, hflG, ↓reduceIte, reflectAff_mem_Icc]
  have hK₂_eq : {x ∈ unitCube d | f₂ x ∈ Set.Icc (0 : ℝ) 1 ∧ g₂ x ∈ Set.Icc (0 : ℝ) 1} = K₁ := by
    ext x
    simp only [K₁, Set.mem_setOf_eq, hf₂_mem, hg₂_mem]
  have hf₂_range : f₂ '' K₁ = Set.Icc (0 : ℝ) 1 := by
    rcases hflipF_cases with hflF | hflF
    · simpa [f₂, hflF] using hf₁_range
    · simpa [f₂, hflF] using reflectAff_image_Icc f₁ K₁ hf₁_range
  have hg₂_range : g₂ '' K₁ = Set.Icc (0 : ℝ) 1 := by
    rcases hflipG_cases with hflG | hflG
    · simpa [g₂, hflG] using hg₁_range
    · simpa [g₂, hflG] using reflectAff_image_Icc g₁ K₁ hg₁_range
  have ha₂ : ∀ i : Fin d, |f₂.linear (Pi.single i 1)| ≤ 1 := by
    intro i
    rcases hflipF_cases with hflF | hflF
    · simpa [f₂, hflF] using ha₁ i
    · simpa [f₂, hflF, reflectAff_linear] using ha₁ i
  have hb₂ : ∀ i : Fin d, |g₂.linear (Pi.single i 1)| ≤ 1 := by
    intro i
    rcases hflipG_cases with hflG | hflG
    · simpa [g₂, hflG] using hb₁ i
    · simpa [g₂, hflG, reflectAff_linear] using hb₁ i
  have hminor₂ : ∀ i j : Fin d,
      |f₂.linear (Pi.single i 1) * g₂.linear (Pi.single j 1) -
        f₂.linear (Pi.single j 1) * g₂.linear (Pi.single i 1)| ≤ 1 := by
    intro i j
    rcases hflipF_cases with hflF | hflF <;> rcases hflipG_cases with hflG | hflG
    · simpa [f₂, g₂, hflF, hflG] using hminor₁ i j
    · simp only [f₂, g₂, hflF, hflG, Bool.false_eq_true, ↓reduceIte, reflectAff_linear]
      have h : f₁.linear (Pi.single i 1) * -g₁.linear (Pi.single j 1) -
          f₁.linear (Pi.single j 1) * -g₁.linear (Pi.single i 1) =
          -(f₁.linear (Pi.single i 1) * g₁.linear (Pi.single j 1) -
            f₁.linear (Pi.single j 1) * g₁.linear (Pi.single i 1)) := by ring
      rw [h, abs_neg]
      exact hminor₁ i j
    · simp only [f₂, g₂, hflF, hflG, Bool.false_eq_true, ↓reduceIte, reflectAff_linear]
      have h : -f₁.linear (Pi.single i 1) * g₁.linear (Pi.single j 1) -
          -f₁.linear (Pi.single j 1) * g₁.linear (Pi.single i 1) =
          -(f₁.linear (Pi.single i 1) * g₁.linear (Pi.single j 1) -
            f₁.linear (Pi.single j 1) * g₁.linear (Pi.single i 1)) := by ring
      rw [h, abs_neg]
      exact hminor₁ i j
    · simp only [f₂, g₂, hflF, hflG, ↓reduceIte, reflectAff_linear]
      have h : -f₁.linear (Pi.single i 1) * -g₁.linear (Pi.single j 1) -
          -f₁.linear (Pi.single j 1) * -g₁.linear (Pi.single i 1) =
          f₁.linear (Pi.single i 1) * g₁.linear (Pi.single j 1) -
            f₁.linear (Pi.single j 1) * g₁.linear (Pi.single i 1) := by ring
      rw [h]
      exact hminor₁ i j
  have hf₂0 : f₂ 0 < 0 := by
    by_cases h1 : 1 < f₁ 0
    · have hflF : flipF = true := by simp [flipF, h1]
      simp only [f₂, hflF, ↓reduceIte, reflectAff_apply]
      linarith
    · have hflF : flipF = false := by simp [flipF, h1]
      simp only [f₂, hflF, Bool.false_eq_true, ↓reduceIte]
      rw [← hf₁0] at hs_pos
      unfold unitIntervalExcess at hs_pos
      rcases lt_max_iff.mp hs_pos with hlt | hgt <;> linarith
  have hg₂0 : g₂ 0 ≤ 1 / 2 := by
    by_cases h1 : 1 / 2 < g₁ 0
    · have hflG : flipG = true := by dsimp [flipG]; exact if_pos h1
      simp only [g₂, hflG, ↓reduceIte, reflectAff_apply]
      linarith
    · have hflG : flipG = false := by dsimp [flipG]; exact if_neg h1
      simp only [g₂, hflG, Bool.false_eq_true, ↓reduceIte]
      linarith
  have hex_f₂0 : unitIntervalExcess (f (cornerVec v₀)) = -f₂ 0 := by
    have h1 : unitIntervalExcess (f₂ 0) = unitIntervalExcess (f (cornerVec v₀)) := by
      rw [← hf₁0]
      rcases hflipF_cases with hflF | hflF
      · simp [f₂, hflF]
      · simp [f₂, hflF, reflectAff_apply, unitIntervalExcess_reflect]
    rw [← h1]
    unfold unitIntervalExcess
    exact max_eq_left (by linarith)
  have hv₀_f₂ : ∀ v : Fin d → Bool, unitIntervalExcess (f₂ (cornerVec v)) ≤ -f₂ 0 := by
    intro v
    rw [← hex_f₂0]
    have h1 : unitIntervalExcess (f₂ (cornerVec v)) = unitIntervalExcess (f₁ (cornerVec v)) := by
      rcases hflipF_cases with hflF | hflF
      · simp [f₂, hflF]
      · simp [f₂, hflF, reflectAff_apply, unitIntervalExcess_reflect]
    rw [h1]
    have h2 : f₁ (cornerVec v) = f (cornerVec (flipBool v₀ v)) := by
      show f (flipCube v₀ (cornerVec v)) = f (cornerVec (flipBool v₀ v))
      rw [flipCube_cornerVec]
    rw [h2]
    exact hv₀_f (flipBool v₀ v)
  have hv₀_g₂ : ∀ v : Fin d → Bool, unitIntervalExcess (g₂ (cornerVec v)) ≤ -f₂ 0 := by
    intro v
    rw [← hex_f₂0]
    have h1 : unitIntervalExcess (g₂ (cornerVec v)) = unitIntervalExcess (g₁ (cornerVec v)) := by
      rcases hflipG_cases with hflG | hflG
      · simp [g₂, hflG]
      · simp [g₂, hflG, reflectAff_apply, unitIntervalExcess_reflect]
    rw [h1]
    have h2 : g₁ (cornerVec v) = g (cornerVec (flipBool v₀ v)) := by
      show g (flipCube v₀ (cornerVec v)) = g (cornerVec (flipBool v₀ v))
      rw [flipCube_cornerVec]
    rw [h2]
    exact hv₀_g (flipBool v₀ v)
  obtain ⟨w₂, hw₂_in, hw₂_nb, hw₂_illum⟩ :=
    twoHeightsCube_illuminates_normalized hd f₂ g₂ ha₂ hb₂ hminor₂
      (by rw [hK₂_eq]; exact hEnd₁)
      (by rw [hK₂_eq]; exact hf₂_range)
      (by rw [hK₂_eq]; exact hg₂_range)
      hf₂0 hg₂0 hv₀_f₂ hv₀_g₂
  rw [hK₂_eq] at hw₂_illum
  have hflip_ne : ∀ v : Fin d → Bool, v ≠ v₀ → flipBool v₀ v ≠ zeroCorner d := by
    intro v hv heq
    apply hv
    have := congrArg (flipBool v₀) heq
    simpa [flipBool_invol, flipBool_zeroCorner] using this
  have hflip_ne' : ∀ u : Fin d → Bool, u ≠ zeroCorner d → flipBool v₀ u ≠ v₀ := by
    intro u hu heq
    apply hu
    have h := congrArg (flipBool v₀) heq
    rw [flipBool_invol] at h
    have h0 : flipBool v₀ v₀ = zeroCorner d := by
      ext i
      simp only [flipBool, zeroCorner]
      cases v₀ i <;> simp
    exact h.trans h0
  let w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ) :=
    fun v => flipLin v₀ (w₂ ⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro v
    have h := isStrictlyInward_flipLin v₀ (flipBool v₀ v.1)
      (w₂ ⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩) (hw₂_in ⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩)
    simpa [w, flipBool_invol] using h
  · intro v i hvi
    have hu_eq : flipBool v₀ v.1 = eVec i := by
      rw [hvi, ← flipBool_eVec, flipBool_invol]
    have hpos2 : 0 < f₂.linear (w₂ ⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩) :=
      hw₂_nb ⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩ i hu_eq
    have hlin_eq : f.linear (w v) = f₁.linear (w₂ ⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩) := rfl
    rw [hlin_eq]
    refine ⟨fun hf_neg => ?_, fun hf_gt1 => ?_⟩
    · have hfl : flipF = false := by
        dsimp [flipF]
        rw [hf₁0]
        exact if_neg (by linarith)
      simpa [f₂, hfl] using hpos2
    · have hfl : flipF = true := by
        dsimp [flipF]
        rw [hf₁0]
        exact if_pos hf_gt1
      have : 0 < -f₁.linear (w₂ ⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩) := by
        simpa [f₂, hfl, reflectAff_linear] using hpos2
      linarith
  · intro x hxFr
    have hinj : Set.InjOn φ (affineSpan ℝ K₁) := fun _ _ _ _ h => flipCube_injective v₀ h
    rw [← hφ_img, intrinsicFrontier_image_of_injOn φ hinj] at hxFr
    obtain ⟨y, hyFr, rfl⟩ := hxFr
    obtain ⟨u_vec, ⟨u, rfl⟩, hill⟩ := hw₂_illum y hyFr
    have hill' : IlluminatesBy (φ '' K₁) (φ.linear (w₂ u)) (φ y) :=
      illuminatesBy_image_of_injOn_forward φ hinj hill
    have hφ_lin : φ.linear = flipLin v₀ := rfl
    rw [hφ_img, hφ_lin] at hill'
    let v : {v : Fin d → Bool // v ≠ v₀} := ⟨flipBool v₀ u.1, hflip_ne' u.1 u.2⟩
    have hwv : w v = flipLin v₀ (w₂ u) := by
      have hsub :
          (⟨flipBool v₀ v.1, hflip_ne v.1 v.2⟩ : {z : Fin d → Bool // z ≠ zeroCorner d}) = u :=
        Subtype.ext (flipBool_invol v₀ u.1)
      dsimp [w]
      rw [hsub]
    refine ⟨w v, ⟨v, rfl⟩, ?_⟩
    rw [hwv]
    exact hill'

end SlabsIllumination
