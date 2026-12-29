-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.HyperplaneSection
public import SlabsIllumination.CarriersCore

/-!
# Family U (`§10`): Sharp Comparisons in Rank One (`Theorem 1.8`)
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open Filter Topology

set_option maxHeartbeats 800000

section FaceCounting

private def retained {d : ℕ} (K : Set (Fin d → ℝ)) : Finset (Fin d → Bool) :=
  open Classical in
  Finset.univ.filter fun v => centeredCorner v ∈ K

private lemma mem_retained {d : ℕ} {K : Set (Fin d → ℝ)} {v : Fin d → Bool} :
    v ∈ retained K ↔ centeredCorner v ∈ K := by
  classical
  simp [retained]

private lemma corner_mem_centeredCube {d : ℕ} (v : Fin d → Bool) :
    centeredCorner v ∈ centeredCube d := by
  intro i
  simp only [centeredCorner, Set.mem_Icc]
  cases v i <;> norm_num

private lemma exists_face_hitting {d : ℕ} (K : Set (Fin d → ℝ)) :
    ∃ T : Finset (Fin d → Bool), T.card ≤ faceHitNumber K ∧
      ∀ fix : Fin d → Option Bool, (K ∩ centeredCubeFace fix).Nonempty →
        ∃ v ∈ T, cornerOnFace fix v := by
  classical
  unfold faceHitNumber
  refine Nat.sInf_mem (s := {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, (K ∩ centeredCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}) ?_
  refine ⟨Finset.univ.card, Finset.univ, le_rfl, ?_⟩
  intro fix _
  refine ⟨fun i => (fix i).getD false, Finset.mem_univ _, ?_⟩
  intro i b hb
  simp [hb]

private lemma retained_card_le {d : ℕ} (K : Set (Fin d → ℝ)) :
    (retained K).card ≤ faceHitNumber K := by
  classical
  obtain ⟨T, hT, hit⟩ := exists_face_hitting K
  refine le_trans (Finset.card_le_card ?_) hT
  intro v hv
  have hne : (K ∩ centeredCubeFace (fun i => some (v i))).Nonempty := by
    refine ⟨centeredCorner v, mem_retained.mp hv, corner_mem_centeredCube v, ?_⟩
    intro i b hb
    have h : v i = b := Option.some.inj hb
    simp [centeredCorner, h]
  obtain ⟨w, hw, hface⟩ := hit _ hne
  have he : w = v := funext fun i => hface i (v i) rfl
  exact he ▸ hw

private lemma faceHit_eq_of_retained {d : ℕ} (K : Set (Fin d → ℝ))
    (h : ∀ fix : Fin d → Option Bool, (K ∩ centeredCubeFace fix).Nonempty →
      ∃ v : Fin d → Bool, centeredCorner v ∈ K ∧ cornerOnFace fix v) :
    faceHitNumber K = (retained K).card := by
  classical
  apply le_antisymm _ (retained_card_le K)
  unfold faceHitNumber
  apply Nat.sInf_le
  refine ⟨retained K, le_rfl, ?_⟩
  intro fix hf
  obtain ⟨v, hv, hfix⟩ := h fix hf
  exact ⟨v, mem_retained.mpr hv, hfix⟩

private lemma faceHit_pos_of_nonempty {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : K.Nonempty) (hsub : K ⊆ centeredCube d) :
    0 < faceHitNumber K := by
  classical
  obtain ⟨T, hT, hit⟩ := exists_face_hitting K
  obtain ⟨x, hx⟩ := hK
  have hne : (K ∩ centeredCubeFace (fun _ => none)).Nonempty :=
    ⟨x, hx, hsub hx, by simp⟩
  obtain ⟨v, hv, _⟩ := hit _ hne
  exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨v, hv⟩) hT

private def activeFace {d : ℕ} (x : Fin d → ℝ) : Fin d → Option Bool :=
  fun i => if x i = -(1 / 2 : ℝ) then some false
    else if x i = 1 / 2 then some true else none

private lemma mem_activeFace {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ centeredCube d) :
    x ∈ centeredCubeFace (activeFace x) := by
  refine ⟨hx, ?_⟩
  intro i b hb
  by_cases hl : x i = -(1 / 2 : ℝ)
  · simp [activeFace, hl] at hb
    subst b
    simpa using hl
  · by_cases hu : x i = (1 / 2 : ℝ)
    · simp only [activeFace, if_neg hl, if_pos hu, Option.some.injEq] at hb
      subst b
      simpa using hu
    · simp only [activeFace, if_neg hl, if_neg hu] at hb
      cases hb

private def fits {d : ℕ} (x w : Fin d → ℝ) : Prop :=
  ∀ i, (x i = -(1 / 2 : ℝ) → 0 < w i) ∧ (x i = 1 / 2 → w i < 0)

private lemma fits_of_corner {d : ℕ} {v : Fin d → Bool} {x w : Fin d → ℝ}
    (hv : cornerOnFace (activeFace x) v) (hw : IsStrictlyInwardAtCorner v w) :
    fits x w := by
  intro i
  constructor
  · intro hi
    have hvi : v i = false := hv i false (by simp [activeFace, hi])
    simpa [hvi] using hw i
  · intro hi
    have hvi : v i = true := hv i true (by norm_num [activeFace, hi])
    simpa [hvi] using hw i

end FaceCounting

section RankOneGeometry

private def box (r : ℕ) (l u : ℝ) : Set (Fin r → ℝ) :=
  Set.Icc (fun _ => l) (fun _ => u)

private lemma mem_box {r : ℕ} {l u : ℝ} {x : Fin r → ℝ} :
    x ∈ box r l u ↔ ∀ i, l ≤ x i ∧ x i ≤ u := by
  constructor
  · intro h i
    exact ⟨h.1 i, h.2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private lemma box_compact (r : ℕ) (l u : ℝ) : IsCompact (box r l u) := by
  unfold box
  exact isCompact_Icc

private lemma box_convex (r : ℕ) (l u : ℝ) : Convex ℝ (box r l u) := by
  unfold box
  exact convex_Icc _ _

private lemma strict_box_open (r : ℕ) (l u : ℝ) :
    IsOpen {x : Fin r → ℝ | ∀ i, l < x i ∧ x i < u} := by
  simp only [Set.setOf_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_Ioo.preimage (continuous_apply i)

private lemma mem_interior_box {r : ℕ} {l u : ℝ} {x : Fin r → ℝ}
    (hx : ∀ i, l < x i ∧ x i < u) : x ∈ interior (box r l u) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((strict_box_open r l u).mem_nhds hx)
  intro y hy
  exact mem_box.mpr fun i => ⟨(hy i).1.le, (hy i).2.le⟩

private lemma box_int {r : ℕ} {l u : ℝ} (h : l < u) :
    (interior (box r l u)).Nonempty := by
  refine ⟨fun _ => (l + u) / 2, mem_interior_box ?_⟩
  intro i
  constructor <;> linarith

private lemma centeredCube_eq_box (d : ℕ) :
    centeredCube d = box d (-(1 / 2)) (1 / 2) := by
  ext x
  exact mem_box.symm

private lemma zero_mem_centered_interior (d : ℕ) :
    (0 : Fin d → ℝ) ∈ interior (centeredCube d) := by
  rw [centeredCube_eq_box]
  apply mem_interior_box
  intro i
  norm_num

private lemma zero_mem_image_centered_interior {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    (0 : Fin r → ℝ) ∈ A '' interior (centeredCube d) :=
  ⟨0, zero_mem_centered_interior d, map_zero A⟩

private lemma carrier_compact {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) {Y : Set (Fin r → ℝ)}
    (hY : IsCompact Y) : IsCompact (carrierBody A Y) := by
  unfold carrierBody
  rw [centeredCube_eq_box]
  exact (box_compact _ _ _).inter_right
    (hY.isClosed.preimage A.continuous_of_finiteDimensional)

private lemma carrier_convex {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) {Y : Set (Fin r → ℝ)}
    (hY : Convex ℝ Y) : Convex ℝ (carrierBody A Y) := by
  unfold carrierBody
  rw [centeredCube_eq_box]
  exact (box_convex _ _ _).inter (hY.linear_preimage A)

private lemma col_single {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (i : Fin d) (t : ℝ) :
    A (Pi.single i t) = t • linCol A i := by
  have he : (Pi.single i t : Fin d → ℝ) = t • Pi.single i (1 : ℝ) := by
    ext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [he, map_smul]
  rfl

private lemma col_sum {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (x : Fin d → ℝ) (j : Fin r) :
    A x j = ∑ i, x i * linCol A i j := by
  have hx : (∑ i, Pi.single i (x i) : Fin d → ℝ) = x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    A x j = A (∑ i, Pi.single i (x i)) j := by rw [hx]
    _ = ∑ i, x i * linCol A i j := by
      rw [map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [col_single, Pi.smul_apply, smul_eq_mul]

private lemma nonzero_col {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hs : Function.Surjective A) :
    ∃ j, linCol A j 0 ≠ 0 := by
  obtain ⟨x, hx⟩ := hs (fun _ => 1)
  by_contra h
  push_neg at h
  have he := col_sum A x 0
  rw [hx] at he
  simp [h] at he

private lemma singleton_basis {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) {i : Fin d}
    (hi : linCol A i 0 ≠ 0) : IsColumnBasis A {i} := by
  classical
  refine ⟨by simp, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have hb : b.val = i := Finset.mem_singleton.mp b.property
  have hu : (Finset.univ : Finset ↥({i} : Finset (Fin d))) = {b} := by
    ext a
    have ha : a = b := Subtype.ext ((Finset.mem_singleton.mp a.property).trans hb.symm)
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr ha)
  rw [hu, Finset.sum_singleton] at hg
  have hn : linCol A b.val ≠ 0 := by
    rw [hb]
    intro he
    exact hi (congrFun he 0)
  exact (smul_eq_zero.mp hg).resolve_right hn

private lemma base_col_mem {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) {Y : Set (Fin 1 → ℝ)}
    {c : Fin 1 → ℝ} (hbase : BasisBoxContained A Y c)
    {i : Fin d} (hi : linCol A i 0 ≠ 0) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    c + t • linCol A i ∈ Y := by
  have hz : t • linCol A i ∈ basisBox A {i} := by
    exact ⟨fun _ => t, fun _ _ => ht, by simp⟩
  simpa using hbase {i} (singleton_basis A hi) _ hz

private lemma rankOne_interval {Y : Set (Fin 1 → ℝ)}
    (hcomp : IsCompact Y) (hconv : Convex ℝ Y) (hne : Y.Nonempty) :
    ∃ l u : ℝ, ∀ y : Fin 1 → ℝ, y ∈ Y ↔ l ≤ y 0 ∧ y 0 ≤ u := by
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne (continuous_apply 0).continuousOn
  obtain ⟨q, hq, hmax⟩ := hcomp.exists_isMaxOn hne (continuous_apply 0).continuousOn
  refine ⟨p 0, q 0, ?_⟩
  intro y
  constructor
  · intro hy
    exact ⟨hmin hy, hmax hy⟩
  · rintro ⟨hl, hu⟩
    by_cases he : p 0 = q 0
    · have hy : y = p := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        rw [hi]
        linarith
      exact hy.symm ▸ hp
    have hpos : 0 < q 0 - p 0 := by
      have hle : p 0 ≤ q 0 := hl.trans hu
      exact sub_pos.mpr (lt_of_le_of_ne hle he)
    let a := (q 0 - y 0) / (q 0 - p 0)
    let b := (y 0 - p 0) / (q 0 - p 0)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu) hpos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) hpos.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div, div_eq_iff hpos.ne']
      ring
    have hy : a • p + b • q = y := by
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hi, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      dsimp [a, b]
      field_simp
      <;> ring
    rw [← hy]
    exact hconv hp hq ha hb hab

private lemma base_strict_interval {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hs : Function.Surjective A)
    {Y : Set (Fin 1 → ℝ)} {c : Fin 1 → ℝ} (hbase : BasisBoxContained A Y c)
    {l u : ℝ} (hY : ∀ y : Fin 1 → ℝ, y ∈ Y ↔ l ≤ y 0 ∧ y 0 ≤ u) :
    l < c 0 ∧ c 0 < u := by
  obtain ⟨i, hi⟩ := nonzero_col A hs
  have hp := (hY _).mp (base_col_mem A hbase hi (1 / 2) (by norm_num))
  have hn := (hY _).mp (base_col_mem A hbase hi (-(1 / 2)) (by norm_num))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hn
  rcases lt_or_gt_of_ne hi with h | h <;> constructor <;> linarith

private lemma step_interval {a b x v : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (hl : x = a → 0 < v) (hu : x = b → v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a < x + t * v ∧ x + t * v < b := by
  have hc : Tendsto (fun t : ℝ => x + t * v) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun t : ℝ => x + t * v) := by fun_prop
    simpa using (h.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply Filter.Eventually.and
  · rcases hx.1.eq_or_lt with he | h
    · filter_upwards [ht] with t htp
      have hv := hl he.symm
      linarith [mul_pos htp hv]
    · exact hc.eventually (Ioi_mem_nhds h)
  · rcases hx.2.eq_or_lt with he | h
    · filter_upwards [ht] with t htp
      have hv := hu he
      linarith [mul_neg_of_pos_of_neg htp hv]
    · exact hc.eventually (Iio_mem_nhds h)

private lemma illuminates_rankOne {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) {Y : Set (Fin 1 → ℝ)}
    {l u : ℝ} (hY : ∀ y : Fin 1 → ℝ, y ∈ Y ↔ l ≤ y 0 ∧ y 0 ≤ u)
    {x w : Fin d → ℝ} (hx : x ∈ carrierBody A Y) (hw : fits x w)
    (hl : A x 0 = l → 0 < A w 0) (hu : A x 0 = u → A w 0 < 0) :
    IlluminatesBy (carrierBody A Y) w x := by
  have hcoord : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ i, -(1 / 2 : ℝ) < x i + t * w i ∧ x i + t * w i < 1 / 2 := by
    rw [Filter.eventually_all]
    intro i
    exact step_interval (hx.1 i) (hw i).1 (hw i).2
  have hheight := step_interval ((hY _).mp hx.2) hl hu
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, htp, htc, hth⟩ := (ht.and (hcoord.and hheight)).exists
  refine ⟨t, htp, ?_⟩
  have hC : x + t • w ∈ interior (centeredCube d) := by
    rw [centeredCube_eq_box]
    apply mem_interior_box
    intro i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using htc i
  have hA : A (x + t • w) 0 ∈ Set.Ioo l u := by
    simpa [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hth
  have hopen : IsOpen {z : Fin d → ℝ | A z 0 ∈ Set.Ioo l u} :=
    isOpen_Ioo.preimage ((continuous_apply 0).comp A.continuous_of_finiteDimensional)
  have hi : x + t • w ∈ interior (carrierBody A Y) := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset
      (inter_mem (mem_interior_iff_mem_nhds.mp hC) (hopen.mem_nhds hA))
    intro z hz
    exact ⟨hz.1, (hY _).mpr ⟨hz.2.1.le, hz.2.2.le⟩⟩
  exact interior_subset_intrinsicInterior hi

end RankOneGeometry

section FirstBound

private lemma inward_nonzero {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hs : Function.Surjective A)
    (v : Fin d → Bool) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner v w ∧ A w 0 ≠ 0 := by
  let w := -centeredCorner v
  have hw : IsStrictlyInwardAtCorner v w := by
    intro i
    simp only [w, Pi.neg_apply, centeredCorner]
    cases v i <;> norm_num
  by_cases h : A w 0 = 0
  · obtain ⟨i, hi⟩ := nonzero_col A hs
    refine ⟨w + Pi.single i (w i), ?_, ?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        have hh := hw i
        cases he : v i <;> simp [he] at hh ⊢ <;> linarith
      · simpa [Pi.single_apply, hj] using hw j
    · rw [map_add, col_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, zero_add]
      apply mul_ne_zero _ hi
      simp only [w, Pi.neg_apply, centeredCorner]
      cases v i <;> norm_num
  · exact ⟨w, hw, h⟩

private def redirected {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    (w : Fin d → ℝ) (i : Fin d) : Fin d → ℝ :=
  w + Pi.single i (-(2 * A w 0) / linCol A i 0)

private lemma redirected_height {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    (w : Fin d → ℝ) {i : Fin d} (hi : linCol A i 0 ≠ 0) :
    A (redirected A w i) 0 = -A w 0 := by
  unfold redirected
  rw [map_add, col_single, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ hi]
  ring

private lemma redirected_fits {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    {x z w : Fin d → ℝ} (hz : z ∈ centeredCube d) (hw : fits x w)
    {i : Fin d}
    (hsign : (z i - x i) * linCol A i 0 * A w 0 < 0) :
    fits x (redirected A w i) := by
  have ha : linCol A i 0 ≠ 0 := by
    intro h
    simp [h] at hsign
  let t := -(2 * A w 0) / linCol A i 0
  have he : t * linCol A i 0 = -(2 * A w 0) := div_mul_cancel₀ _ ha
  have hprod : 0 < (z i - x i) * t := by
    have hp : 0 < (z i - x i) * t * (linCol A i 0) ^ 2 := by
      calc
        (0 : ℝ) < -2 * ((z i - x i) * linCol A i 0 * A w 0) := by linarith
        _ = (z i - x i) * t * (linCol A i 0) ^ 2 := by
          calc
            _ = (z i - x i) * linCol A i 0 * (-(2 * A w 0)) := by ring
            _ = _ := by rw [← he]; ring
    exact pos_of_mul_pos_left hp (sq_nonneg _)
  intro j
  by_cases hj : j = i
  · subst j
    have hz' := hz i
    change -(1 / 2 : ℝ) ≤ z i ∧ z i ≤ 1 / 2 at hz'
    have hh := hw i
    change (x i = -(1 / 2 : ℝ) → 0 < (w + Pi.single i t : Fin d → ℝ) i) ∧
      (x i = 1 / 2 → (w + Pi.single i t : Fin d → ℝ) i < 0)
    rw [Pi.add_apply, Pi.single_eq_same]
    constructor
    · intro h
      have hnon : 0 ≤ z i - x i := by linarith
      have ht : 0 < t := pos_of_mul_pos_right hprod hnon
      exact add_pos (hh.1 h) ht
    · intro h
      have hnon : z i - x i ≤ 0 := by linarith
      have ht : t < 0 := by
        by_contra! hn
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hnon hn)) hprod
      exact add_neg (hh.2 h) ht
  · simpa [redirected, Pi.single_apply, hj] using hw j

private lemma exists_redirect {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    {x z w : Fin d → ℝ} (hz : z ∈ centeredCube d) (hw : fits x w)
    (h : (A z 0 - A x 0) * A w 0 < 0) :
    ∃ i, fits x (redirected A w i) ∧ A (redirected A w i) 0 = -A w 0 := by
  have hs : (∑ i, (z i - x i) * linCol A i 0 * A w 0) < 0 := by
    rw [← Finset.sum_mul]
    have he := col_sum A (z - x) 0
    simp only [map_sub, Pi.sub_apply] at he
    rw [← he]
    exact h
  have hex : ∃ i, (z i - x i) * linCol A i 0 * A w 0 < 0 := by
    by_contra! hn
    exact (not_lt_of_ge (Finset.sum_nonneg fun i _ => hn i)) hs
  obtain ⟨i, hi⟩ := hex
  have ha : linCol A i 0 ≠ 0 := by
    intro h0
    simp [h0] at hi
  exact ⟨i, redirected_fits A hz hw hi, redirected_height A w ha⟩

private def lightAt {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    (w : Fin d → ℝ) : Option (Fin d) → (Fin d → ℝ)
  | none => w
  | some i => redirected A w i

private lemma lightAt_covers {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) {Y : Set (Fin 1 → ℝ)}
    {l u : ℝ} (hY : ∀ y : Fin 1 → ℝ, y ∈ Y ↔ l ≤ y 0 ∧ y 0 ≤ u)
    {z : Fin d → ℝ} (hz : z ∈ centeredCube d)
    (hzc : l < A z 0 ∧ A z 0 < u)
    {x w : Fin d → ℝ} (hx : x ∈ carrierBody A Y) (hw : fits x w)
    (hn : A w 0 ≠ 0) :
    ∃ k : Option (Fin d), IlluminatesBy (carrierBody A Y) (lightAt A w k) x := by
  by_cases hb : (A z 0 - A x 0) * A w 0 < 0
  · obtain ⟨i, hi, he⟩ := exists_redirect A hz hw hb
    refine ⟨some i, illuminates_rankOne A hY hx hi ?_ ?_⟩
    · intro h
      rw [lightAt, he]
      have hpos : 0 < A z 0 - A x 0 := by linarith
      have hneg : A w 0 < 0 := by
        by_contra! hnon
        exact (not_lt_of_ge (mul_nonneg hpos.le hnon)) hb
      linarith
    · intro h
      rw [lightAt, he]
      have hneg : A z 0 - A x 0 < 0 := by linarith
      have hpos : 0 < A w 0 := by
        by_contra! hnon
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le hnon)) hb
      linarith
  · refine ⟨none, illuminates_rankOne A hY hx hw ?_ ?_⟩
    · intro h
      rcases lt_or_gt_of_ne hn with hn' | hn'
      · exact False.elim (hb (mul_neg_of_pos_of_neg (by linarith) hn'))
      · exact hn'
    · intro h
      rcases lt_or_gt_of_ne hn with hn' | hn'
      · exact hn'
      · exact False.elim (hb (mul_neg_of_neg_of_pos (by linarith) hn'))

private lemma rankOne_first_bound {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin 1 → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin 1 → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    illuminationNumber (carrierBody A Y) ≤ (d + 1) * faceHitNumber (carrierBody A Y) := by
  classical
  obtain ⟨l, u, hY⟩ := rankOne_interval hYcomp hYconv
    (hYint.mono interior_subset)
  obtain ⟨z, hz, hzc⟩ := hc
  have hstrict := base_strict_interval A hSurj hbase hY
  rw [← hzc] at hstrict
  have hzK : z ∈ carrierBody A Y :=
    ⟨interior_subset hz, (hY _).mpr ⟨hstrict.1.le, hstrict.2.le⟩⟩
  obtain ⟨T, hT, hit⟩ := exists_face_hitting (carrierBody A Y)
  choose w hw hn using inward_nonzero A hSurj
  let V := (T ×ˢ (Finset.univ : Finset (Option (Fin d)))).image
    (fun p => lightAt A (w p.1) p.2)
  have hV : Illuminates (carrierBody A Y) (V : Set (Fin d → ℝ)) := by
    intro x hx
    rw [intrinsicFrontier_eq_sdiff (carrier_compact A hYcomp).isClosed] at hx
    have hxK := hx.1
    obtain ⟨v, hv, hface⟩ := hit (activeFace x) ⟨x, hxK, mem_activeFace hxK.1⟩
    obtain ⟨k, hk⟩ := lightAt_covers A hY (interior_subset hz) hstrict hxK
      (fits_of_corner hface (hw v)) (hn v)
    refine ⟨lightAt A (w v) k, ?_, hk⟩
    exact Finset.mem_image.mpr ⟨(v, k), Finset.mem_product.mpr
      ⟨hv, Finset.mem_univ _⟩, rfl⟩
  have hVne : V.Nonempty := by
    obtain ⟨v, hv, _⟩ := hit (activeFace z) ⟨z, hzK, mem_activeFace hzK.1⟩
    exact ⟨lightAt A (w v) none, Finset.mem_image.mpr
      ⟨(v, none), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩⟩
  calc
    illuminationNumber (carrierBody A Y) ≤ V.card :=
      illuminationNumber_le_of_illuminates_body hV hVne
    _ ≤ (T ×ˢ (Finset.univ : Finset (Option (Fin d)))).card :=
      Finset.card_image_le
    _ = (d + 1) * T.card := by simp [Finset.card_product, mul_comm]
    _ ≤ (d + 1) * faceHitNumber (carrierBody A Y) :=
      Nat.mul_le_mul_left _ hT

end FirstBound

section WideBound

private def prepend {α : Type} {n : ℕ} (b : α) (v : Fin n → α) :
    Fin (n + 1) → α :=
  Fin.cons b v

@[simp] private lemma prepend_zero {α : Type} {n : ℕ} (b : α) (v : Fin n → α) :
    prepend b v 0 = b := by
  simp [prepend]

@[simp] private lemma prepend_succ {α : Type} {n : ℕ} (b : α) (v : Fin n → α)
    (i : Fin n) : prepend b v i.succ = v i := by
  simp [prepend]

private lemma prepend_injective {α : Type} {n : ℕ} (b : α) :
    Function.Injective (prepend (n := n) b) := by
  intro x y h
  ext i
  simpa using congrFun h i.succ

private lemma prepend_surjective {α : Type} {n : ℕ} (v : Fin (n + 1) → α) :
    ∃ b : α, ∃ w : Fin n → α, v = prepend b w := by
  refine ⟨v 0, fun i => v i.succ, ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private lemma section_attains {n : ℕ} (a : Fin n → ℝ) (c : ℝ)
    (ha : ∀ i, 0 < a i) (hlo : ∀ i, a i ≤ c)
    (hhi : ∀ i, a i + c ≤ ∑ j, a j) :
    AttainsEndpoints (hyperplaneSection a c) := by
  classical
  intro i
  let S := ∑ j ∈ Finset.univ.erase i, a j
  have hS : S + a i = ∑ j, a j :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hSc : c ≤ S := by linarith [hhi i]
  have hSp : 0 < S := lt_of_lt_of_le (ha i) ((hlo i).trans hSc)
  have make : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      ∃ x ∈ hyperplaneSection a c, x i = b := by
    intro b hb hb'
    let t := (c - a i * b) / S
    have ht0 : 0 ≤ t := by
      apply div_nonneg _ hSp.le
      nlinarith [ha i, hlo i]
    have ht1 : t ≤ 1 := by
      apply (div_le_iff₀ hSp).mpr
      nlinarith [ha i]
    let x : Fin n → ℝ := fun j => if j = i then b else t
    refine ⟨x, ⟨?_, ?_⟩, by simp [x]⟩
    · intro j
      by_cases h : j = i
      · simpa [x, h] using (show b ∈ Set.Icc (0 : ℝ) 1 from ⟨hb, hb'⟩)
      · simpa [x, h] using (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ht0, ht1⟩)
    · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have he : (∑ j ∈ Finset.univ.erase i, a j * x j) = S * t := by
        dsimp [S]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j hj
        simp [x, (Finset.mem_erase.mp hj).1]
      rw [he]
      have ht : S * t = c - a i * b := by
        dsimp [t]
        rw [mul_div_cancel₀ _ hSp.ne']
      rw [ht]
      simp [x]
  exact ⟨make 0 le_rfl zero_le_one, make 1 zero_le_one le_rfl⟩

private def slabWords {n : ℕ} (a : Fin n → ℝ) (l u : ℝ) :
    Finset (Fin n → Bool) :=
  open Classical in
  Finset.univ.filter fun v => l ≤ cubeCornerWeight a v ∧ cubeCornerWeight a v ≤ u

private lemma wide_section_attains {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hu : u ≤ ∑ i, a i) (hw : ∀ i, a i ≤ u - l) :
    AttainsEndpoints (hyperplaneSection (prepend (u - l) a) u) := by
  apply section_attains
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using sub_pos.mpr hlu
    · simpa using ha j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
      <;> linarith
    · simp only [prepend_succ]
      linarith [hw j]
  · intro i
    rw [Fin.sum_univ_succ]
    simp only [prepend_zero, prepend_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [prepend_zero]
      linarith
    · simp only [prepend_succ]
      linarith [hw j]

private def toggleBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

@[simp] private lemma toggleBit_twice {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    toggleBit (toggleBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [toggleBit]
  · simp [toggleBit, Function.update_of_ne h]

private lemma toggleBit_comm {n : ℕ} (x : Fin n → Bool) (i j : Fin n) :
    toggleBit (toggleBit x i) j = toggleBit (toggleBit x j) i := by
  by_cases hij : i = j
  · subst j
    rfl
  funext k
  by_cases hki : k = i
  · subst k
    simp [toggleBit, Function.update_of_ne hij]
  by_cases hkj : k = j
  · subst k
    simp [toggleBit, Function.update_of_ne hki]
  simp [toggleBit, Function.update_of_ne hki, Function.update_of_ne hkj]

private lemma toggleBit_weight_le {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {W : ℝ} (hw : ∀ i, a i ≤ W)
    (x : Fin n → Bool) (i : Fin n) :
    cubeCornerWeight a (toggleBit x i) ≤ cubeCornerWeight a x + W := by
  classical
  let f := fun (v : Fin n → Bool) (j : Fin n) =>
    a j * (if v j then (1 : ℝ) else 0)
  have he : (∑ j ∈ Finset.univ.erase i, f (toggleBit x i) j) =
      ∑ j ∈ Finset.univ.erase i, f x j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [f, toggleBit, Function.update_of_ne (Finset.mem_erase.mp hj).1]
  change (∑ j, f (toggleBit x i) j) ≤ (∑ j, f x j) + W
  rw [← Finset.sum_erase_add _ (f (toggleBit x i)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (f x) (Finset.mem_univ i), he]
  have h₁ : f (toggleBit x i) i ≤ a i := by
    dsimp [f]
    split <;> linarith [ha i]
  have h₂ : 0 ≤ f x i := by
    dsimp [f]
    split <;> linarith [ha i]
  linarith [hw i]

private lemma toggleBit_weight {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {W : ℝ} (hw : ∀ i, a i ≤ W)
    (x : Fin n → Bool) (i : Fin n) :
    cubeCornerWeight a (toggleBit x i) ≤ cubeCornerWeight a x + W ∧
    cubeCornerWeight a x ≤ cubeCornerWeight a (toggleBit x i) + W := by
  refine ⟨toggleBit_weight_le a ha hw x i, ?_⟩
  simpa only [toggleBit_twice] using toggleBit_weight_le a ha hw (toggleBit x i) i

private def nearIndices {n : ℕ} (S : Finset (Fin n → Bool))
    (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => toggleBit x i ∈ S

private lemma mem_nearIndices {n : ℕ} {S : Finset (Fin n → Bool)}
    {x : Fin n → Bool} {i : Fin n} :
    i ∈ nearIndices S x ↔ toggleBit x i ∈ S := by
  simp [nearIndices]

private lemma incidence_exchange {n : ℕ} (P R : Finset (Fin n → Bool)) :
    (∑ x ∈ P, (nearIndices R x).card) =
      ∑ x ∈ R, (nearIndices P x).card := by
  classical
  have count : ∀ S T : Finset (Fin n → Bool),
      (∑ x ∈ S, (nearIndices T x).card) =
        ∑ i : Fin n, (S.filter fun x => toggleBit x i ∈ T).card := by
    intro S T
    calc
      _ = ∑ x ∈ S, ∑ i : Fin n,
          if toggleBit x i ∈ T then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro x _
            rw [← Finset.sum_filter]
            simp [nearIndices]
      _ = ∑ i : Fin n, ∑ x ∈ S,
          if toggleBit x i ∈ T then (1 : ℕ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simp
  rw [count P R, count R P]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.card_bij (fun x _ => toggleBit x i)
  · intro x hx
    obtain ⟨hx, hxi⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxi, by simpa only [toggleBit_twice] using hx⟩
  · intro x _ y _ he
    have h := congrArg (fun z => toggleBit z i) he
    simpa only [toggleBit_twice] using h
  · intro y hy
    obtain ⟨hy, hyi⟩ := Finset.mem_filter.mp hy
    exact ⟨toggleBit y i, Finset.mem_filter.mpr
      ⟨hyi, by simpa only [toggleBit_twice] using hy⟩, toggleBit_twice y i⟩

private lemma mem_slabWords {n : ℕ} {a : Fin n → ℝ} {l u : ℝ}
    {v : Fin n → Bool} :
    v ∈ slabWords a l u ↔ l ≤ cubeCornerWeight a v ∧ cubeCornerWeight a v ≤ u := by
  classical
  simp [slabWords]

private lemma incidence_one_side {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {l u : ℝ} (hlu : l < u)
    (hw : ∀ i, a i ≤ u - l)
    (D Q : Finset (Fin n → Bool)) (p : (Fin n → Bool) → (Fin n → Bool))
    (hD : D ⊆ slabWords a l u)
    (hp : Set.InjOn p (↑D : Set (Fin n → Bool)))
    (hedge : ∀ x ∈ D, ∃ i, p x = toggleBit x i)
    (hopp : ∀ x ∈ D, ∀ z ∈ Q,
      (cubeCornerWeight a (p x) < l ∧ u < cubeCornerWeight a z) ∨
      (u < cubeCornerWeight a (p x) ∧ cubeCornerWeight a z < l)) :
    D.card + (∑ x ∈ D, (nearIndices Q x).card) ≤
      ∑ v ∈ slabWords a l u, (nearIndices (D.image p) v).card := by
  classical
  rw [← incidence_exchange (D.image p) (slabWords a l u), Finset.sum_image hp]
  calc
    _ = ∑ x ∈ D, (1 + (nearIndices Q x).card) := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨i, hi⟩ := hedge x hx
      have hnot : i ∉ nearIndices Q x := by
        intro h
        have hz := mem_nearIndices.mp h
        rw [← hi] at hz
        rcases hopp x hx _ hz with h' | h' <;> linarith
      have hsub : insert i (nearIndices Q x) ⊆ nearIndices (slabWords a l u) (p x) := by
        intro j hj
        rw [mem_nearIndices, mem_slabWords]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hi, toggleBit_twice]
          exact mem_slabWords.mp (hD hx)
        · have hz := mem_nearIndices.mp hj
          have h₁ := toggleBit_weight a ha hw (p x) j
          have h₂ := toggleBit_weight a ha hw (toggleBit x j) i
          have he : toggleBit (toggleBit x j) i = toggleBit (p x) j := by
            rw [hi, toggleBit_comm]
          rw [he] at h₂
          rcases hopp x hx _ hz with h | h <;> constructor <;> linarith
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot] at hc
      omega

private lemma double_assignment_bound {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {l u : ℝ} (hlu : l < u)
    (hw : ∀ i, a i ≤ u - l)
    (D : Finset (Fin n → Bool)) (hD : D ⊆ slabWords a l u)
    (p q : (Fin n → Bool) → (Fin n → Bool))
    (hp : Set.InjOn p (↑D : Set (Fin n → Bool)))
    (hq : Set.InjOn q (↑D : Set (Fin n → Bool)))
    (hpl : ∀ x ∈ D, cubeCornerWeight a (p x) < l)
    (hqu : ∀ x ∈ D, u < cubeCornerWeight a (q x))
    (hep : ∀ x ∈ D, ∃ i, p x = toggleBit x i)
    (heq : ∀ x ∈ D, ∃ i, q x = toggleBit x i) :
    (n + 2) * D.card ≤ n * (slabWords a l u).card := by
  classical
  let R := slabWords a l u
  let P := D.image p
  let Q := D.image q
  have hP : ∀ v ∈ P, cubeCornerWeight a v < l := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact hpl x hx
  have hQ : ∀ v ∈ Q, u < cubeCornerWeight a v := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact hqu x hx
  have h₁ := incidence_one_side a ha hlu hw D Q p hD hp hep
    (fun x hx z hz => Or.inl ⟨hpl x hx, hQ z hz⟩)
  have h₂ := incidence_one_side a ha hlu hw D P q hD hq heq
    (fun x hx z hz => Or.inr ⟨hqu x hx, hP z hz⟩)
  let deg := fun v => (nearIndices P v).card + (nearIndices Q v).card
  have hdeg : ∀ v, deg v ≤ n := by
    intro v
    have hd : Disjoint (nearIndices P v) (nearIndices Q v) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      have hl := hP _ (mem_nearIndices.mp hi)
      have hu := hQ _ (mem_nearIndices.mp hi')
      linarith
    dsimp [deg]
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_univ (nearIndices P v ∪ nearIndices Q v)
  have hsum : 2 * D.card + (∑ x ∈ D, deg x) ≤ ∑ v ∈ R, deg v := by
    dsimp [deg, R, P, Q] at *
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  have hsplit : (∑ v ∈ R \ D, deg v) + (∑ x ∈ D, deg x) = ∑ v ∈ R, deg v :=
    Finset.sum_sdiff hD
  have hrest : (∑ v ∈ R \ D, deg v) ≤ (R \ D).card * n := by
    calc
      _ ≤ ∑ _v ∈ R \ D, n := Finset.sum_le_sum fun v _ => hdeg v
      _ = _ := by simp
  have hcard : (R \ D).card + D.card = R.card := by
    rw [Finset.card_sdiff_of_subset hD]
    exact Nat.sub_add_cancel (Finset.card_le_card hD)
  have hsmall : 2 * D.card ≤ (R \ D).card * n := by omega
  change (n + 2) * D.card ≤ n * R.card
  rw [← hcard]
  nlinarith

private def wideTail {n : ℕ} (v : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => v i.succ

@[simp] private lemma wideTail_prepend {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    wideTail (prepend b x) = x := by
  funext i
  simp [wideTail]

private lemma wide_rebuild {n : ℕ} (v : Fin (n + 1) → Bool) :
    v = prepend (v 0) (wideTail v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [wideTail]

private lemma wide_weight {n : ℕ} (a : Fin n → ℝ) (W : ℝ)
    (v : Fin (n + 1) → Bool) :
    cubeCornerWeight (prepend W a) v =
      (if v 0 then W else 0) + cubeCornerWeight a (wideTail v) := by
  unfold cubeCornerWeight
  rw [Fin.sum_univ_succ]
  simp only [prepend_zero, prepend_succ, wideTail]
  have hh : W * (if v 0 then (1 : ℝ) else 0) = (if v 0 then W else 0) := by
    cases v 0 <;> simp
  rw [hh]
  <;> rfl

private lemma wide_edge_shape {n : ℕ} {v w : Fin (n + 1) → Bool}
    (h : ∃ i, v i = false ∧ w = Function.update v i true) :
    (v 0 = false ∧ w = prepend true (wideTail v)) ∨
    (∃ i, w 0 = v 0 ∧ wideTail w = toggleBit (wideTail v) i) := by
  obtain ⟨i, hi, rfl⟩ := h
  cases i using Fin.cases with
  | zero =>
    left
    refine ⟨hi, ?_⟩
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simp
    · simp [wideTail]
  | succ i =>
    right
    refine ⟨i, Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i)) _ _, ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simp [wideTail, toggleBit, hi]
    · have hji : j.succ ≠ i.succ := fun he => hj (Fin.succ_injective _ he)
      simp [wideTail, toggleBit, Function.update_of_ne hj, Function.update_of_ne hji]

private lemma wide_false_assignment {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {l u : ℝ} (hw : ∀ i, a i ≤ u - l)
    {v w : Fin (n + 1) → Bool}
    (h : IsCrossingEdge (prepend (u - l) a) u v w) (hv : v 0 = false) :
    (l < cubeCornerWeight a (wideTail v) ∧ cubeCornerWeight a (wideTail v) < u) ∧
    (w = prepend true (wideTail v) ∨
      ∃ i, w = prepend false (toggleBit (wideTail v) i) ∧
        u < cubeCornerWeight a (toggleBit (wideTail v) i)) := by
  obtain ⟨he, hl, hu⟩ := h
  rw [wide_weight, hv] at hl
  simp only [Bool.false_eq_true, if_false, zero_add] at hl
  rcases wide_edge_shape he with ⟨_, he'⟩ | ⟨i, h₀, ht⟩
  · rw [he', wide_weight] at hu
    simp only [prepend_zero, if_true, wideTail_prepend] at hu
    exact ⟨⟨by linarith, hl⟩, Or.inl he'⟩
  · have h₀' : w 0 = false := h₀.trans hv
    rw [wide_weight, h₀', ht] at hu
    simp only [Bool.false_eq_true, if_false, zero_add] at hu
    have hs := toggleBit_weight a ha hw (wideTail v) i
    refine ⟨⟨by linarith, hl⟩, Or.inr ⟨i, ?_, hu⟩⟩
    exact (wide_rebuild w).trans (by rw [h₀', ht])

private lemma wide_true_assignment {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {l u : ℝ} (hw : ∀ i, a i ≤ u - l)
    {v w : Fin (n + 1) → Bool}
    (h : IsCrossingEdge (prepend (u - l) a) u v w) (hv : v 0 = true) :
    w 0 = true ∧
    (l < cubeCornerWeight a (wideTail w) ∧ cubeCornerWeight a (wideTail w) < u) ∧
    ∃ i, v = prepend true (toggleBit (wideTail w) i) ∧
      cubeCornerWeight a (toggleBit (wideTail w) i) < l := by
  obtain ⟨he, hl, hu⟩ := h
  rcases wide_edge_shape he with ⟨h₀, _⟩ | ⟨i, h₀, ht⟩
  · simp [hv] at h₀
  have hw₀ := h₀.trans hv
  have ht' : wideTail v = toggleBit (wideTail w) i := by
    rw [ht, toggleBit_twice]
  rw [wide_weight, hv, ht'] at hl
  rw [wide_weight, hw₀] at hu
  simp only [if_true] at hl hu
  have hs := toggleBit_weight a ha hw (wideTail w) i
  refine ⟨hw₀, ⟨by linarith, by linarith⟩, i, ?_, by linarith⟩
  exact (wide_rebuild v).trans (by rw [hv, ht'])

private lemma wide_binary_projection {n : ℕ} (a : Fin n → ℝ)
    {l u : ℝ} (hlu : l < u) :
    ∃ C : Finset (Fin n → Bool),
      C.card = (binaryPointsOn (prepend (u - l) a) u).ncard ∧
      ∀ x ∈ C, cubeCornerWeight a x = l ∨ cubeCornerWeight a x = u := by
  classical
  let B := Finset.univ.filter fun v => v ∈ binaryPointsOn (prepend (u - l) a) u
  have hB : (↑B : Set (Fin (n + 1) → Bool)) =
      binaryPointsOn (prepend (u - l) a) u := by
    ext v
    simp [B]
  have hval : ∀ v ∈ B,
      (if v 0 then u - l else 0) + cubeCornerWeight a (wideTail v) = u := by
    intro v hv
    have h : cubeCornerWeight (prepend (u - l) a) v = u :=
      (Finset.mem_filter.mp hv).2
    rw [wide_weight] at h
    exact h
  have hinj : Set.InjOn wideTail (↑B : Set (Fin (n + 1) → Bool)) := by
    intro v hv w hw he
    have h₁ := hval v hv
    have h₂ := hval w hw
    rw [he] at h₁
    have h₀ : v 0 = w 0 := by
      cases hv₀ : v 0 <;> cases hw₀ : w 0 <;>
        simp [hv₀, hw₀] at h₁ h₂ ⊢ <;> linarith
    exact (wide_rebuild v).trans
      ((show prepend (v 0) (wideTail v) = prepend (w 0) (wideTail w) by
        rw [h₀, he]).trans (wide_rebuild w).symm)
  refine ⟨B.image wideTail, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr hinj, ← hB, Set.ncard_coe_finset]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    have h := hval v hv
    cases h₀ : v 0 with
    | false =>
      right
      simpa [h₀] using h
    | true =>
      left
      simp [h₀] at h
      linarith

private lemma wide_matching_card {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {l u : ℝ} (hlu : l < u)
    (hw : ∀ i, a i ≤ u - l)
    (M : Finset ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)))
    (hM : IsCrossingMatching (prepend (u - l) a) u M) :
    ∃ k : ℕ,
      (binaryPointsOn (prepend (u - l) a) u).ncard + M.card ≤
        (slabWords a l u).card + k ∧
      (n + 2) * k ≤ n * (slabWords a l u).card := by
  classical
  let S := M.filter fun e => e.1 0 = false
  let T := M.filter fun e => ¬ e.1 0 = false
  let X := S.image fun e => wideTail e.1
  let Z := T.image fun e => wideTail e.2
  let D := X ∩ Z
  have hst : S.card + T.card = M.card := by
    unfold S T
    apply Finset.card_filter_add_card_filter_not
  have src : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f := by
    intro e he f hf h
    by_contra hn
    exact (hM.2 e he f hf hn).1 h
  have dst : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f := by
    intro e he f hf h
    by_contra hn
    exact (hM.2 e he f hf hn).2.2.2 h
  have hs : ∀ e ∈ S, e ∈ M ∧ e.1 0 = false :=
    fun _ he => Finset.mem_filter.mp he
  have ht : ∀ e ∈ T, e ∈ M ∧ e.1 0 = true := by
    intro e he
    obtain ⟨he, h₀⟩ := Finset.mem_filter.mp he
    exact ⟨he, by cases h : e.1 0 <;> simp_all only [not_true_eq_false, not_false_eq_true]⟩
  have hxcard : X.card = S.card := by
    apply Finset.card_image_iff.mpr
    intro e he f hf h
    apply src e (hs e he).1 f (hs f hf).1
    change wideTail e.1 = wideTail f.1 at h
    calc
      e.1 = prepend (e.1 0) (wideTail e.1) := wide_rebuild _
      _ = prepend (f.1 0) (wideTail f.1) := by rw [(hs e he).2, (hs f hf).2, h]
      _ = f.1 := (wide_rebuild _).symm
  have hzcard : Z.card = T.card := by
    apply Finset.card_image_iff.mpr
    intro e he f hf h
    have he' := wide_true_assignment a ha hw (hM.1 e (ht e he).1) (ht e he).2
    have hf' := wide_true_assignment a ha hw (hM.1 f (ht f hf).1) (ht f hf).2
    apply dst e (ht e he).1 f (ht f hf).1
    change wideTail e.2 = wideTail f.2 at h
    calc
      e.2 = prepend (e.2 0) (wideTail e.2) := wide_rebuild _
      _ = prepend (f.2 0) (wideTail f.2) := by rw [he'.1, hf'.1, h]
      _ = f.2 := (wide_rebuild _).symm
  have hX : ∀ x ∈ X,
      (l < cubeCornerWeight a x ∧ cubeCornerWeight a x < u) ∧
      ((prepend false x, prepend true x) ∈ M ∨
        ∃ i, (prepend false x, prepend false (toggleBit x i)) ∈ M ∧
          u < cubeCornerWeight a (toggleBit x i)) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hem, h₀⟩ := hs e he
    obtain ⟨hi, ho⟩ := wide_false_assignment a ha hw (hM.1 e hem) h₀
    have hfirst : e.1 = prepend false (wideTail e.1) :=
      (wide_rebuild _).trans (by rw [h₀])
    refine ⟨hi, ?_⟩
    rcases ho with h | ⟨i, h, hu⟩
    · left
      have heq : e = (prepend false (wideTail e.1), prepend true (wideTail e.1)) :=
        Prod.ext hfirst h
      exact heq ▸ hem
    · right
      refine ⟨i, ?_, hu⟩
      have heq : e = (prepend false (wideTail e.1),
          prepend false (toggleBit (wideTail e.1) i)) := Prod.ext hfirst h
      exact heq ▸ hem
  have hZ : ∀ x ∈ Z,
      (l < cubeCornerWeight a x ∧ cubeCornerWeight a x < u) ∧
      ∃ i, (prepend true (toggleBit x i), prepend true x) ∈ M ∧
        cubeCornerWeight a (toggleBit x i) < l := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hem, h₀⟩ := ht e he
    obtain ⟨h₁, hi, i, h, hl⟩ := wide_true_assignment a ha hw (hM.1 e hem) h₀
    have hlast : e.2 = prepend true (wideTail e.2) :=
      (wide_rebuild _).trans (by rw [h₁])
    have heq : e = (prepend true (toggleBit (wideTail e.2) i),
        prepend true (wideTail e.2)) := Prod.ext h hlast
    exact ⟨hi, i, heq ▸ hem, hl⟩
  have hinner : ∀ x ∈ X ∪ Z,
      l < cubeCornerWeight a x ∧ cubeCornerWeight a x < u := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (hX x h).1
    · exact (hZ x h).1
  have hD : D ⊆ slabWords a l u := by
    intro x hx
    have h := (hX x (Finset.mem_inter.mp hx).1).1
    exact mem_slabWords.mpr ⟨h.1.le, h.2.le⟩
  have double : ∀ x : Fin n → Bool, ∃ p q : Fin n → Bool, x ∈ D →
      (prepend true p, prepend true x) ∈ M ∧
      (prepend false x, prepend false q) ∈ M ∧
      cubeCornerWeight a p < l ∧ u < cubeCornerWeight a q ∧
      (∃ i, p = toggleBit x i) ∧ (∃ i, q = toggleBit x i) := by
    intro x
    by_cases hx : x ∈ D
    · obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, hl⟩ := (hZ x hx₂).2
      rcases (hX x hx₁).2 with hv | ⟨j, hj, hu⟩
      · have he := dst _ hv _ hi rfl
        have h := congrFun (congrArg Prod.fst he) 0
        simp at h
      · exact ⟨toggleBit x i, toggleBit x j, fun _ =>
          ⟨hi, hj, hl, hu, ⟨i, rfl⟩, ⟨j, rfl⟩⟩⟩
    · exact ⟨x, x, fun h => False.elim (hx h)⟩
  choose p q hpq using double
  have hp : Set.InjOn p (↑D : Set (Fin n → Bool)) := by
    intro x hx y hy he
    have h := src _ (hpq x hx).1 _ (hpq y hy).1 (congrArg (prepend true) he)
    exact prepend_injective true (congrArg Prod.snd h)
  have hq : Set.InjOn q (↑D : Set (Fin n → Bool)) := by
    intro x hx y hy he
    have h := dst _ (hpq x hx).2.1 _ (hpq y hy).2.1 (congrArg (prepend false) he)
    exact prepend_injective false (congrArg Prod.fst h)
  refine ⟨D.card, ?_, double_assignment_bound a ha hlu hw D hD p q hp hq
    (fun x hx => (hpq x hx).2.2.1)
    (fun x hx => (hpq x hx).2.2.2.1)
    (fun x hx => (hpq x hx).2.2.2.2.1)
    (fun x hx => (hpq x hx).2.2.2.2.2)⟩
  obtain ⟨C, hc, hC⟩ := wide_binary_projection a hlu
  have hd : Disjoint C (X ∪ Z) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hi := hinner x hx'
    rcases hC x hx with h | h <;> linarith
  have hsub : C ∪ (X ∪ Z) ⊆ slabWords a l u := by
    intro x hx
    apply mem_slabWords.mpr
    rcases Finset.mem_union.mp hx with h | h
    · rcases hC x h with h' | h' <;> constructor <;> linarith
    · have hi := hinner x h
      exact ⟨hi.1.le, hi.2.le⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, hc] at hcard
  have hunion := Finset.card_union_add_card_inter X Z
  change (X ∪ Z).card + D.card = X.card + Z.card at hunion
  omega

private lemma wide_matching_estimate {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u)
    (hu : u ≤ ∑ i, a i) (hw : ∀ i, a i ≤ u - l) :
    (((binaryPointsOn (prepend (u - l) a) u).ncard +
        maxCrossingMatching (prepend (u - l) a) u : ℕ) : ℝ) ≤
      (1 + (n : ℝ) / ((n : ℝ) + 2)) * ((slabWords a l u).card : ℝ) := by
  classical
  let b := prepend (u - l) a
  let F := Finset.univ.filter fun M => IsCrossingMatching b u M
  have hF : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨by simp, by simp⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hM' : IsCrossingMatching b u M := (Finset.mem_filter.mp hM).2
  have hsup : maxCrossingMatching b u ≤ M.card := by
    unfold maxCrossingMatching
    apply csSup_le
    · exact ⟨M.card, M, hM', rfl⟩
    · rintro k ⟨N, hN, rfl⟩
      exact hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
  obtain ⟨k, hk, hmul⟩ := wide_matching_card a ha hlu hw M hM'
  have hnat : (binaryPointsOn b u).ncard + maxCrossingMatching b u ≤
      (slabWords a l u).card + k :=
    le_trans (Nat.add_le_add_left hsup _) hk
  have hreal : ((n : ℝ) + 2) * (k : ℝ) ≤
      (n : ℝ) * ((slabWords a l u).card : ℝ) := by
    exact_mod_cast hmul
  calc
    _ ≤ ((slabWords a l u).card : ℝ) + (k : ℝ) := by
      dsimp [b] at hnat
      exact_mod_cast hnat
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      apply add_le_add_right
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      simpa only [mul_comm] using hreal

private def weightedValue {d : ℕ} (b : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, b i * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private def weightedSlab {d : ℕ} (b : Fin d → ℝ) (l u : ℝ) :
    Set (Fin d → ℝ) :=
  {x ∈ unitCube d | l ≤ weightedValue b x ∧ weightedValue b x ≤ u}

private lemma weightedValue_bounds {d : ℕ} (b : Fin d → ℝ)
    (hb : ∀ i, 0 ≤ b i) {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    0 ≤ weightedValue b x ∧ weightedValue b x ≤ ∑ i, b i := by
  change 0 ≤ ∑ i, b i * x i ∧ (∑ i, b i * x i) ≤ ∑ i, b i
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hx i).1
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (hb i) (hx i).2

private def orientLinear {d : ℕ} (b : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x i := if b i < 0 then -x i else x i
  map_add' x y := by
    funext i
    by_cases h : b i < 0 <;> simp [h, add_comm]
  map_smul' t x := by
    funext i
    by_cases h : b i < 0 <;> simp [h]

private def orientCube {d : ℕ} (b : Fin d → ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) where
  toFun x i := (if b i < 0 then -x i else x i) + 1 / 2
  linear := orientLinear b
  map_vadd' x y := by
    funext i
    by_cases h : b i < 0 <;>
      simp [orientLinear, vadd_eq_add, h] <;> ring

private lemma orientCube_apply {d : ℕ} (b x : Fin d → ℝ) (i : Fin d) :
    orientCube b x i = (if b i < 0 then -x i else x i) + 1 / 2 := rfl

private lemma orientCube_injective {d : ℕ} (b : Fin d → ℝ) :
    Function.Injective (orientCube b) := by
  intro x y he
  funext i
  have h := congrFun he i
  by_cases hi : b i < 0 <;> simpa [orientCube_apply, hi] using h

private lemma orientCube_surjective {d : ℕ} (b : Fin d → ℝ) :
    Function.Surjective (orientCube b) := by
  intro y
  refine ⟨fun i => if b i < 0 then -(y i - 1 / 2) else y i - 1 / 2, ?_⟩
  funext i
  by_cases h : b i < 0 <;> simp [orientCube_apply, h]

private lemma orientCube_mem {d : ℕ} (b x : Fin d → ℝ) :
    orientCube b x ∈ unitCube d ↔ x ∈ centeredCube d := by
  constructor
  · intro h i
    have hi := h i
    rw [orientCube_apply] at hi
    by_cases hs : b i < 0
    · rw [if_pos hs] at hi
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · rw [if_neg hs] at hi
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · intro h i
    have hi := h i
    rw [orientCube_apply]
    by_cases hs : b i < 0
    · rw [if_pos hs]
      exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
    · rw [if_neg hs]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

private def orientWord {d : ℕ} (b : Fin d → ℝ) (v : Fin d → Bool) :
    Fin d → Bool :=
  fun i => if b i < 0 then !(v i) else v i

private lemma orientWord_injective {d : ℕ} (b : Fin d → ℝ) :
    Function.Injective (orientWord b) := by
  intro v w h
  funext i
  have hi := congrFun h i
  by_cases hs : b i < 0 <;> simpa [orientWord, hs] using hi

private lemma orientWord_corner {d : ℕ} (b : Fin d → ℝ) (v : Fin d → Bool) :
    orientCube b (centeredCorner (orientWord b v)) = cornerVec v := by
  funext i
  by_cases hs : b i < 0 <;> cases hv : v i <;>
    norm_num [orientCube_apply, centeredCorner, orientWord, cornerVec, hs, hv]

private lemma oriented_height {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (x : Fin d → ℝ) :
    weightedValue (fun i => |linCol A i 0|)
        (orientCube (fun i => linCol A i 0) x) =
      A x 0 + (∑ i, |linCol A i 0|) / 2 := by
  rw [col_sum]
  change (∑ i, |linCol A i 0| * orientCube (fun i => linCol A i 0) x i) = _
  rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [orientCube_apply]
  by_cases h : linCol A i 0 < 0
  · rw [if_pos h, abs_of_neg h]
    ring
  · rw [if_neg h, abs_of_nonneg (le_of_not_gt h)]
    ring

private lemma oriented_clipping {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    {Y : Set (Fin 1 → ℝ)} {p q : ℝ}
    (hY : ∀ y : Fin 1 → ℝ, y ∈ Y ↔ p ≤ y 0 ∧ y 0 ≤ q) :
    let b := fun i => |linCol A i 0|
    let S := ∑ i, b i
    let l := max 0 (p + S / 2)
    let u := min S (q + S / 2)
    let e := orientCube (fun i => linCol A i 0)
    (∀ x, x ∈ carrierBody A Y ↔ e x ∈ weightedSlab b l u) ∧
    e '' carrierBody A Y = weightedSlab b l u ∧
    (slabWords b l u).card ≤ faceHitNumber (carrierBody A Y) := by
  classical
  let b := fun i => |linCol A i 0|
  let S := ∑ i, b i
  let l := max 0 (p + S / 2)
  let u := min S (q + S / 2)
  let e := orientCube (fun i => linCol A i 0)
  have he : ∀ x, x ∈ carrierBody A Y ↔ e x ∈ weightedSlab b l u := by
    intro x
    have hh : weightedValue b (e x) = A x 0 + S / 2 := oriented_height A x
    constructor
    · intro hx
      have hc : e x ∈ unitCube d := (orientCube_mem _ _).mpr hx.1
      have hb := weightedValue_bounds b (fun i => abs_nonneg _) hc
      have hy := (hY _).mp hx.2
      exact ⟨hc, max_le hb.1 (by rw [hh]; linarith),
        le_min hb.2 (by rw [hh]; linarith)⟩
    · rintro ⟨hc, hl, hu⟩
      have hl' := (max_le_iff.mp hl).2
      have hu' := (le_min_iff.mp hu).2
      rw [hh] at hl' hu'
      exact ⟨(orientCube_mem _ _).mp hc, (hY _).mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨he, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).mp hx
    · intro hy
      obtain ⟨x, rfl⟩ := orientCube_surjective (fun i => linCol A i 0) y
      exact ⟨x, (he x).mpr hy, rfl⟩
  · let f := orientWord (fun i => linCol A i 0)
    have hsub : (slabWords b l u).image f ⊆ retained (carrierBody A Y) := by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      apply mem_retained.mpr
      apply (he _).mpr
      have hc : e (centeredCorner (f w)) = cornerVec w := orientWord_corner _ _
      rw [hc]
      exact ⟨cornerVec_mem_unitCube w, mem_slabWords.mp hw⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (orientWord_injective _)] at hcard
    exact hcard.trans (retained_card_le _)

private lemma clipped_column_width {d : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
    {Y : Set (Fin 1 → ℝ)} {c : Fin 1 → ℝ}
    (hbase : BasisBoxContained A Y c)
    (hshift : ∀ i, c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d ∧
      c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d)
    {p q : ℝ} (hY : ∀ y : Fin 1 → ℝ, y ∈ Y ↔ p ≤ y 0 ∧ y 0 ≤ q)
    (i : Fin d) (hi : linCol A i 0 ≠ 0) :
    let S := ∑ j, |linCol A j 0|
    |linCol A i 0| ≤ min S (q + S / 2) - max 0 (p + S / 2) := by
  let S := ∑ j, |linCol A j 0|
  let l := max 0 (p + S / 2)
  let u := min S (q + S / 2)
  have hclip := (oriented_clipping A hY).1
  have hmem : ∀ y : Fin 1 → ℝ, y ∈ A '' centeredCube d → y ∈ Y →
      l ≤ y 0 + S / 2 ∧ y 0 + S / 2 ≤ u := by
    rintro y ⟨x, hx, rfl⟩ hy
    have h := ((hclip x).mp ⟨hx, hy⟩).2
    rw [oriented_height] at h
    exact h
  have hp := hmem _ (hshift i).1
    (base_col_mem A hbase hi (1 / 2) (by norm_num))
  have hnY : c - (1 / 2 : ℝ) • linCol A i ∈ Y := by
    simpa only [neg_smul, sub_eq_add_neg] using
      base_col_mem A hbase hi (-(1 / 2)) (by norm_num)
  have hn := hmem _ (hshift i).2 hnY
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp hn
  change |linCol A i 0| ≤ u - l
  rw [abs_le]
  constructor <;> linarith

private def joinCoords {α : Type} {d n k : ℕ}
    (e : Fin n ⊕ Fin k ≃ Fin d) (x : Fin n → α) (y : Fin k → α) :
    Fin d → α :=
  fun i => Sum.elim x y (e.symm i)

@[simp] private lemma joinCoords_left {α : Type} {d n k : ℕ}
    (e : Fin n ⊕ Fin k ≃ Fin d) (x : Fin n → α) (y : Fin k → α) (i : Fin n) :
    joinCoords e x y (e (Sum.inl i)) = x i := by
  simp [joinCoords]

@[simp] private lemma joinCoords_right {α : Type} {d n k : ℕ}
    (e : Fin n ⊕ Fin k ≃ Fin d) (x : Fin n → α) (y : Fin k → α) (i : Fin k) :
    joinCoords e x y (e (Sum.inr i)) = y i := by
  simp [joinCoords]

private lemma joinCoords_injective {α : Type} {d n k : ℕ}
    (e : Fin n ⊕ Fin k ≃ Fin d) :
    Function.Injective (fun p : (Fin n → α) × (Fin k → α) =>
      joinCoords e p.1 p.2) := by
  intro x y h
  apply Prod.ext
  · funext i
    simpa using congrFun h (e (Sum.inl i))
  · funext i
    simpa using congrFun h (e (Sum.inr i))

private lemma split_weightedValue {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (a : Fin n → ℝ)
    (hleft : ∀ i, b (e (Sum.inl i)) = a i)
    (hright : ∀ i, b (e (Sum.inr i)) = 0)
    (x : Fin d → ℝ) :
    weightedValue b x = ∑ i, a i * x (e (Sum.inl i)) := by
  change (∑ i, b i * x i) = _
  rw [← e.sum_comp (fun i => b i * x i), Fintype.sum_sum_type]
  simp [hleft, hright]

private lemma split_slabWords {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (a : Fin n → ℝ)
    (hleft : ∀ i, b (e (Sum.inl i)) = a i)
    (hright : ∀ i, b (e (Sum.inr i)) = 0)
    (l u : ℝ) :
    2 ^ k * (slabWords a l u).card ≤ (slabWords b l u).card := by
  classical
  let T := slabWords a l u ×ˢ (Finset.univ : Finset (Fin k → Bool))
  let f := fun p : (Fin n → Bool) × (Fin k → Bool) => joinCoords e p.1 p.2
  have hsub : T.image f ⊆ slabWords b l u := by
    intro v hv
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hv
    have hx := mem_slabWords.mp (Finset.mem_product.mp hxy).1
    have he : cubeCornerWeight b (f (x, y)) = cubeCornerWeight a x := by
      change weightedValue b (cornerVec (joinCoords e x y)) = _
      rw [split_weightedValue e b a hleft hright]
      simp only [cornerVec, joinCoords_left, cubeCornerWeight]
    rw [mem_slabWords, he]
    exact hx
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (joinCoords_injective e)] at hc
  simpa [T, Finset.card_product, Fintype.card_fun, mul_comm] using hc

private def splitLiftLinear {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (W : ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := prepend (-(weightedValue b x) / W) (fun i => x (e (Sum.inl i)))
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [map_add]
      <;> ring
    · simp
  map_smul' t x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [map_smul]
      <;> ring
    · simp

private def splitLift {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (l u : ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x := prepend ((u - weightedValue b x) / (u - l))
    (fun i => x (e (Sum.inl i)))
  linear := splitLiftLinear e b (u - l)
  map_vadd' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [splitLiftLinear, vadd_eq_add, map_add]
      <;> ring
    · simp [splitLiftLinear, vadd_eq_add]

@[simp] private lemma splitLift_zero {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (l u : ℝ) (x : Fin d → ℝ) :
    splitLift e b l u x 0 = (u - weightedValue b x) / (u - l) := by
  simp [splitLift]

@[simp] private lemma splitLift_succ {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (l u : ℝ) (x : Fin d → ℝ) (i : Fin n) :
    splitLift e b l u x i.succ = x (e (Sum.inl i)) := by
  simp [splitLift]

private def splitDim (n k : ℕ) : Fin (k + 1) → ℕ :=
  prepend (n + 1) (fun _ => 1)

private def splitFactors {n : ℕ} (k : ℕ) (a : Fin n → ℝ) (l u : ℝ) :
    ∀ j : Fin (k + 1), Set (Fin (splitDim n k j) → ℝ) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact hyperplaneSection (prepend (u - l) a) u
  · exact unitCube 1

private def singleRead {d : ℕ} (i : Fin d) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun x _ := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def splitComponents {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (l u : ℝ) :
    ∀ j : Fin (k + 1), (Fin d → ℝ) →ᵃ[ℝ] (Fin (splitDim n k j) → ℝ) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact splitLift e b l u
  · exact (singleRead (e (Sum.inr i))).toAffineMap

private def splitProductLift {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (l u : ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] ((j : Fin (k + 1)) → Fin (splitDim n k j) → ℝ) where
  toFun x j := splitComponents e b l u j x
  linear := LinearMap.pi (fun j => (splitComponents e b l u j).linear)
  map_vadd' x y := by
    funext j
    exact (splitComponents e b l u j).map_vadd x y

private lemma splitProductLift_injective {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (l u : ℝ) :
    Function.Injective (splitProductLift e b l u) := by
  intro x y h
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | inl j =>
    have he : splitLift e b l u x = splitLift e b l u y := congrFun h 0
    simpa only [splitLift_succ] using congrFun he j.succ
  | inr j =>
    have he : singleRead (e (Sum.inr j)) x = singleRead (e (Sum.inr j)) y :=
      congrFun h j.succ
    exact congrFun he 0

private lemma splitProductLift_image {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (a : Fin n → ℝ)
    (hleft : ∀ i, b (e (Sum.inl i)) = a i)
    (hright : ∀ i, b (e (Sum.inr i)) = 0)
    {l u : ℝ} (hlu : l < u) :
    splitProductLift e b l u '' weightedSlab b l u =
      Set.pi Set.univ (splitFactors k a l u) := by
  have hp : 0 < u - l := sub_pos.mpr hlu
  have hv := split_weightedValue e b a hleft hright
  ext y
  constructor
  · rintro ⟨x, ⟨hc, hl, hu⟩, rfl⟩
    intro j _
    refine Fin.cases ?_ (fun i => ?_) j
    · change splitLift e b l u x ∈ hyperplaneSection (prepend (u - l) a) u
      constructor
      · intro i
        refine Fin.cases ?_ (fun t => ?_) i
        · rw [splitLift_zero]
          refine ⟨div_nonneg (sub_nonneg.mpr hu) hp.le, ?_⟩
          rw [div_le_iff₀ hp]
          linarith
        · rw [splitLift_succ]
          exact hc _
      · rw [Fin.sum_univ_succ]
        simp only [prepend_zero, prepend_succ, splitLift_zero, splitLift_succ]
        rw [mul_div_cancel₀ _ hp.ne', ← hv x]
        ring
    · change singleRead (e (Sum.inr i)) x ∈ unitCube 1
      exact fun _ => hc _
  · intro hy
    let z : Fin (n + 1) → ℝ := y 0
    let w : Fin k → ℝ := fun i => (show Fin 1 → ℝ from y i.succ) 0
    let x := joinCoords e (fun i => z i.succ) w
    have hz : z ∈ hyperplaneSection (prepend (u - l) a) u :=
      hy 0 (Set.mem_univ _)
    have hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      have hi : (show Fin 1 → ℝ from y i.succ) ∈ unitCube 1 :=
        hy i.succ (Set.mem_univ _)
      exact hi 0
    have he : (u - l) * z 0 + weightedValue b x = u := by
      have h := hz.2
      rw [Fin.sum_univ_succ] at h
      simp only [prepend_zero, prepend_succ] at h
      rw [hv x]
      simpa only [x, joinCoords_left] using h
    have h₀ := hz.1 0
    have hlow : 0 ≤ (u - l) * z 0 := mul_nonneg hp.le h₀.1
    have hhigh : (u - l) * z 0 ≤ u - l :=
      mul_le_of_le_one_right hp.le h₀.2
    refine ⟨x, ⟨?_, by linarith, by linarith⟩, ?_⟩
    · intro i
      obtain ⟨j, rfl⟩ := e.surjective i
      cases j with
      | inl j => simpa only [x, joinCoords_left] using hz.1 j.succ
      | inr j => simpa only [x, joinCoords_right] using hw j
    · funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · change splitLift e b l u x = z
        funext i
        refine Fin.cases ?_ (fun t => ?_) i
        · rw [splitLift_zero, div_eq_iff hp.ne']
          linarith
        · simp only [splitLift_succ, x, joinCoords_left]
      · change singleRead (e (Sum.inr i)) x = (show Fin 1 → ℝ from y i.succ)
        funext t
        have ht : t = 0 := Subsingleton.elim _ _
        subst t
        change x (e (Sum.inr i)) = w i
        exact joinCoords_right _ _ _ _

private lemma split_illumination {d n k : ℕ} (e : Fin n ⊕ Fin k ≃ Fin d)
    (b : Fin d → ℝ) (a : Fin n → ℝ)
    (hleft : ∀ i, b (e (Sum.inl i)) = a i)
    (hright : ∀ i, b (e (Sum.inr i)) = 0)
    (hn : 1 ≤ n) (ha : ∀ i, 0 < a i)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l < u) (hu : u ≤ ∑ i, a i)
    (hw : ∀ i, a i ≤ u - l) :
    illuminationNumber (weightedSlab b l u) =
      2 ^ k * illuminationNumber (hyperplaneSection (prepend (u - l) a) u) := by
  have hf : ∀ j, IsSectionOrSegment (splitFactors k a l u j) := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · change IsSectionOrSegment (hyperplaneSection (prepend (u - l) a) u)
      refine Or.inr ⟨by omega, prepend (u - l) a, u, ?_, rfl,
        wide_section_attains a ha hl hlu hu hw⟩
      intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · simpa using sub_pos.mpr hlu
      · simpa using ha i
    · change IsSectionOrSegment (unitCube 1)
      exact Or.inl ⟨rfl, rfl⟩
  have he := illuminationNumber_image_of_injOn (K := weightedSlab b l u)
    (splitProductLift e b l u) (splitProductLift_injective e b l u).injOn
  rw [splitProductLift_image e b a hleft hright hlu,
    theorem_1_3_products_proof (splitDim n k) (splitFactors k a l u) hf,
    Fin.prod_univ_succ] at he
  change illuminationNumber (hyperplaneSection (prepend (u - l) a) u) *
    (∏ _i : Fin k, illuminationNumber (unitCube 1)) =
      illuminationNumber (weightedSlab b l u) at he
  rw [← he]
  simp [illuminationNumber_unitCube, mul_comm]

private lemma wide_rankOne_reduction {d : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin 1 → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin 1 → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (hshift : ∀ i, c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d ∧
      c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d) :
    ∃ (n : ℕ) (a : Fin n → ℝ) (l u : ℝ),
      1 ≤ n ∧ n ≤ d ∧ (∀ i, 0 < a i) ∧ 0 ≤ l ∧ l < u ∧
      u ≤ ∑ i, a i ∧ (∀ i, a i ≤ u - l) ∧
      illuminationNumber (carrierBody A Y) =
        2 ^ (d - n) * illuminationNumber (hyperplaneSection (prepend (u - l) a) u) ∧
      2 ^ (d - n) * (slabWords a l u).card ≤ faceHitNumber (carrierBody A Y) := by
  classical
  obtain ⟨p, q, hY⟩ := rankOne_interval hYcomp hYconv (hYint.mono interior_subset)
  let b := fun i => |linCol A i 0|
  let S := ∑ i, b i
  let l := max 0 (p + S / 2)
  let u := min S (q + S / 2)
  let P := fun i => linCol A i 0 ≠ 0
  let n := Fintype.card {i : Fin d // P i}
  let k := Fintype.card {i : Fin d // ¬ P i}
  let f : Fin n ≃ {i : Fin d // P i} := (Fintype.equivFin _).symm
  let g : Fin k ≃ {i : Fin d // ¬ P i} := (Fintype.equivFin _).symm
  let e : Fin n ⊕ Fin k ≃ Fin d :=
    (Equiv.sumCongr f g).trans (Equiv.sumCompl P)
  let a : Fin n → ℝ := fun i => b (e (Sum.inl i))
  have hleft : ∀ i, b (e (Sum.inl i)) = a i := fun _ => rfl
  have hactive : ∀ i, linCol A (e (Sum.inl i)) 0 ≠ 0 :=
    fun i => (f i).property
  have hright : ∀ i, b (e (Sum.inr i)) = 0 := by
    intro i
    have h : ¬ linCol A (e (Sum.inr i)) 0 ≠ 0 := (g i).property
    exact abs_eq_zero.mpr (not_not.mp h)
  have hdim : n + k = d := by
    have h := Fintype.card_congr e
    simpa only [Fintype.card_sum, Fintype.card_fin] using h
  obtain ⟨i₀, hi₀⟩ := nonzero_col A hSurj
  have hn : 1 ≤ n := by
    have h : Nonempty {i : Fin d // P i} := ⟨⟨i₀, hi₀⟩⟩
    exact Fintype.card_pos_iff.mpr h
  have ha : ∀ i, 0 < a i := fun i => abs_pos.mpr (hactive i)
  have hS : S = ∑ i, a i := by
    change (∑ i, b i) = _
    rw [← e.sum_comp b, Fintype.sum_sum_type]
    simp [hleft, hright]
  have hl : 0 ≤ l := le_max_left _ _
  have hu : u ≤ ∑ i, a i := (min_le_left _ _).trans hS.le
  have hw : ∀ i, a i ≤ u - l := by
    intro i
    exact clipped_column_width A hbase hshift hY _ (hactive i)
  have hlu : l < u := by
    let i : Fin n := ⟨0, hn⟩
    exact sub_pos.mp (lt_of_lt_of_le (ha i) (hw i))
  have hclip := oriented_clipping A hY
  have hclipImage : orientCube (fun i => linCol A i 0) '' carrierBody A Y =
      weightedSlab b l u := hclip.2.1
  have hclipCard : (slabWords b l u).card ≤ faceHitNumber (carrierBody A Y) :=
    hclip.2.2
  have hk : d - n = k := by omega
  refine ⟨n, a, l, u, hn, by omega, ha, hl, hlu, hu, hw, ?_, ?_⟩
  · have he := illuminationNumber_image_of_injOn (K := carrierBody A Y)
      (orientCube (fun i => linCol A i 0)) (orientCube_injective _).injOn
    rw [hclipImage] at he
    rw [← he, hk]
    exact split_illumination e b a hleft hright hn ha hl hlu hu hw
  · rw [hk]
    exact (split_slabWords e b a hleft hright l u).trans hclipCard

private lemma ratio_factor_mono {n d : ℕ} (h : n ≤ d) :
    1 + (n : ℝ) / ((n : ℝ) + 2) ≤ 1 + (d : ℝ) / ((d : ℝ) + 2) := by
  have hn : (n : ℝ) ≤ d := by exact_mod_cast h
  have hn' : 0 < (n : ℝ) + 2 := by positivity
  have hd' : 0 < (d : ℝ) + 2 := by positivity
  apply add_le_add_right
  rw [div_le_div_iff₀ hn' hd']
  nlinarith

private lemma wide_rankOne_bound {d : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin 1 → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYint : (interior Y).Nonempty)
    (c : Fin 1 → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (hcond : c = 0 ∨ Y ⊆ A '' centeredCube d) :
    (illuminationNumber (carrierBody A Y) : ℝ) ≤
      (1 + (d : ℝ) / ((d : ℝ) + 2)) * (faceHitNumber (carrierBody A Y) : ℝ) := by
  obtain ⟨n, a, l, u, hn, hnd, ha, hl, hlu, hu, hw, hI, hT⟩ :=
    wide_rankOne_reduction hd A hSurj Y hYcomp hYconv hYint c hc hbase
      (shift_cond_of_zero_or_subset (by omega) hd A hSurj Y c hbase hcond)
  have hp : ∀ i, 0 < prepend (u - l) a i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using sub_pos.mpr hlu
    · simpa using ha j
  have he := (theorem_1_3_proof (by omega : 2 ≤ n + 1) (prepend (u - l) a) hp u
    (wide_section_attains a ha hl hlu hu hw)).1
  have hcount := wide_matching_estimate a ha hl hlu hu hw
  have ht : ((2 ^ (d - n) : ℕ) : ℝ) * ((slabWords a l u).card : ℝ) ≤
      (faceHitNumber (carrierBody A Y) : ℝ) := by
    exact_mod_cast hT
  rw [hI, he, Nat.cast_mul]
  calc
    _ ≤ ((2 ^ (d - n) : ℕ) : ℝ) *
        ((1 + (n : ℝ) / ((n : ℝ) + 2)) * ((slabWords a l u).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (1 + (n : ℝ) / ((n : ℝ) + 2)) *
        (((2 ^ (d - n) : ℕ) : ℝ) * ((slabWords a l u).card : ℝ)) := by ring
    _ ≤ (1 + (d : ℝ) / ((d : ℝ) + 2)) * (faceHitNumber (carrierBody A Y) : ℝ) :=
      mul_le_mul (ratio_factor_mono hnd) ht (by positivity) (by positivity)

end WideBound

/-- **Theorem 1.8 (rank-one upper bounds, §10):** Under `BasisBoxContained A Y c` with `r = 1`:
`I(K) ≤ (d + 1) τ(K)`, and if `c = 0 ∨ Y ⊆ A(C)`, `I(K) ≤ (1 + d / (d + 2)) τ(K)`. -/
theorem theorem_1_8_bounds_proof {d : ℕ} (hd : 1 ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin 1 → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin 1 → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    illuminationNumber (carrierBody A Y) ≤ (d + 1) * faceHitNumber (carrierBody A Y) ∧
    ((c = 0 ∨ Y ⊆ A '' centeredCube d) →
      (illuminationNumber (carrierBody A Y) : ℝ) ≤
        (1 + (d : ℝ) / ((d : ℝ) + 2)) * (faceHitNumber (carrierBody A Y) : ℝ)) := by
  exact ⟨rankOne_first_bound A hSurj Y hYcomp hYconv hYint c hc hbase,
    wide_rankOne_bound hd A hSurj Y hYcomp hYconv hYint c hc hbase⟩

section SumCarriers

private def sumRow (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun x _ := ∑ i, x i
  map_add' x y := by
    ext j
    simp [Finset.sum_add_distrib]
  map_smul' t x := by
    ext j
    simp [Finset.mul_sum]

@[simp] private lemma sumRow_apply {d : ℕ} (x : Fin d → ℝ) (j : Fin 1) :
    sumRow d x j = ∑ i, x i := rfl

private lemma sumRow_col {d : ℕ} (i : Fin d) (j : Fin 1) :
    linCol (sumRow d) i j = 1 := by
  simp [linCol, Pi.single_apply]

private lemma sumRow_surjective {d : ℕ} (hd : 1 ≤ d) :
    Function.Surjective (sumRow d) := by
  intro y
  let i : Fin d := ⟨0, hd⟩
  refine ⟨Pi.single i (y 0), ?_⟩
  ext j
  have hj : j = 0 := Subsingleton.elim _ _
  simp [Pi.single_apply, hj]

private lemma sumRow_scaled {d : ℕ} {lam b l u : ℝ}
    (hlam : 0 ≤ lam) (hl : l ≤ b - lam / 2) (hu : b + lam / 2 ≤ u) :
    ScaledBasisBoxContained (sumRow d) (box 1 l u) (fun _ => b) lam := by
  classical
  intro B hB z hz
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hB.1
  subst B
  obtain ⟨t, ht, rfl⟩ := hz
  have hti := abs_le.mp (ht i (by simp))
  apply mem_box.mpr
  intro j
  simp only [Finset.sum_singleton, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    sumRow_col, mul_one]
  constructor <;> nlinarith

private lemma sumRow_scaled_zero {d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ScaledBasisBoxContained (sumRow d) (box 1 (-(lam / 2)) (lam / 2)) 0 lam := by
  have h := sumRow_scaled (d := d) (b := 0) (l := -(lam / 2)) (u := lam / 2)
    hlam (by linarith) (by linarith)
  exact h

private lemma sumRow_base_of_scaled {d : ℕ} {lam b l u : ℝ}
    (h1 : 1 ≤ lam) (hl : l ≤ b - lam / 2) (hu : b + lam / 2 ≤ u) :
    BasisBoxContained (sumRow d) (box 1 l u) (fun _ => b) := by
  exact sumRow_scaled (by norm_num : (0 : ℝ) ≤ 1) (by linarith) (by linarith)

private lemma sum_translate {d : ℕ} (x : Fin d → ℝ) :
    (∑ i, (x i + 1 / 2)) = (∑ i, x i) + (d : ℝ) / 2 := by
  rw [Finset.sum_add_distrib]
  simp
  <;> ring

private lemma sumRow_const {d : ℕ} (x : ℝ) (j : Fin 1) :
    sumRow d (fun _ => x) j = (d : ℝ) * x := by
  simp

private lemma sumRow_mem {d : ℕ} {x : Fin d → ℝ} {l u : ℝ} :
    x ∈ carrierBody (sumRow d) (box 1 l u) ↔
      x ∈ centeredCube d ∧ l ≤ ∑ i, x i ∧ (∑ i, x i) ≤ u := by
  constructor
  · intro h
    exact ⟨h.1, (mem_box.mp h.2) 0⟩
  · rintro ⟨hx, hl, hu⟩
    exact ⟨hx, mem_box.mpr fun _ => ⟨hl, hu⟩⟩

private lemma sumRow_center {d : ℕ} (hd : 1 ≤ d) {b : ℝ}
    (hl : -(d : ℝ) / 2 < b) (hu : b < (d : ℝ) / 2) :
    (fun _ : Fin 1 => b) ∈ sumRow d '' interior (centeredCube d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨fun _ => b / d, ?_, ?_⟩
  · rw [centeredCube_eq_box]
    apply mem_interior_box
    intro i
    constructor
    · rw [lt_div_iff₀ hd']
      linarith
    · rw [div_lt_iff₀ hd']
      linarith
  · ext j
    rw [sumRow_const, mul_div_cancel₀ _ hd'.ne']

end SumCarriers

section Simplex

private def simplexBody (d : ℕ) (t lam : ℝ) : Set (Fin d → ℝ) :=
  carrierBody (sumRow d) (box 1 (t - lam - (d : ℝ) / 2) (t - (d : ℝ) / 2))

private lemma simplex_mem {d : ℕ} {t lam : ℝ} (ht : t ≤ lam) (ht1 : t ≤ 1)
    (x : Fin d → ℝ) :
    x ∈ simplexBody d t lam ↔
      (∀ i, 0 ≤ x i + 1 / 2) ∧ (∑ i, (x i + 1 / 2)) ≤ t := by
  unfold simplexBody
  rw [sumRow_mem, sum_translate]
  constructor
  · rintro ⟨hx, hl, hu⟩
    refine ⟨?_, by linarith⟩
    intro i
    have hi := (hx i).1
    linarith
  · rintro ⟨hx, hu⟩
    have hsum : 0 ≤ (∑ i, x i) + (d : ℝ) / 2 := by
      rw [← sum_translate]
      exact Finset.sum_nonneg fun i _ => hx i
    refine ⟨?_, by linarith, by linarith⟩
    intro i
    have hi : x i + 1 / 2 ≤ ∑ j, (x j + 1 / 2) :=
      Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    rw [sum_translate] at hi
    exact ⟨by linarith [hx i], by linarith⟩

private lemma simplex_hit {d : ℕ} {t lam : ℝ} (ht : 0 < t)
    (ht1 : t < 1) (htl : t ≤ lam) :
    faceHitNumber (simplexBody d t lam) = 1 := by
  classical
  let v : Fin d → Bool := fun _ => false
  have hv : centeredCorner v ∈ simplexBody d t lam := by
    rw [simplex_mem htl ht1.le]
    simp [centeredCorner, v, ht.le]
  have hpos := faceHit_pos_of_nonempty ⟨centeredCorner v, hv⟩
    (show simplexBody d t lam ⊆ centeredCube d from fun _ h => h.1)
  apply le_antisymm _ hpos
  unfold faceHitNumber
  apply Nat.sInf_le
  refine ⟨{v}, by simp, ?_⟩
  intro fix hf
  obtain ⟨x, hx, hface⟩ := hf
  obtain ⟨hx0, hsum⟩ := (simplex_mem htl ht1.le x).mp hx
  refine ⟨v, by simp, ?_⟩
  intro i b hb
  cases b with
  | false => rfl
  | true =>
    have hi := hface.2 i true hb
    simp only [if_true] at hi
    have hle : x i + 1 / 2 ≤ ∑ j, (x j + 1 / 2) :=
      Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)
    exfalso
    linarith

private def simplexPoint {d : ℕ} (t : ℝ) (k : Option (Fin d)) : Fin d → ℝ :=
  fun i => (if k = some i then t else 0) - 1 / 2

private lemma simplexPoint_coord {d : ℕ} (t : ℝ) (k : Option (Fin d)) (i : Fin d) :
    simplexPoint t k i + 1 / 2 = if k = some i then t else 0 := by
  unfold simplexPoint
  ring

private lemma simplexPoint_sum {d : ℕ} (t : ℝ) (k : Option (Fin d)) :
    (∑ i, (simplexPoint t k i + 1 / 2)) = if k = none then 0 else t := by
  simp only [simplexPoint_coord]
  cases k with
  | none => simp
  | some j =>
    simp [eq_comm]

private lemma simplexPoint_mem {d : ℕ} {t lam : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (htl : t ≤ lam) (k : Option (Fin d)) :
    simplexPoint t k ∈ simplexBody d t lam := by
  rw [simplex_mem htl ht1.le]
  constructor
  · intro i
    rw [simplexPoint_coord]
    split <;> linarith
  · rw [simplexPoint_sum]
    split <;> linarith

private lemma simplexPoint_injective {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Function.Injective (simplexPoint (d := d) t) := by
  intro k j he
  cases k with
  | none =>
    cases j with
    | none => rfl
    | some i =>
      have h := congrFun he i
      simp [simplexPoint] at h
      linarith
  | some i =>
    have h := congrFun he i
    by_cases hj : j = some i
    · exact hj.symm
    · simp [simplexPoint, hj] at h
      linarith

private def simplexCoord {d : ℕ} (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma simplex_antipodal_to_some {d : ℕ} {t lam : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (htl : t ≤ lam)
    (k : Option (Fin d)) (i : Fin d) (hne : k ≠ some i) :
    AreAntipodal (simplexBody d t lam) (simplexPoint t k) (simplexPoint t (some i)) := by
  refine ⟨simplexPoint_mem ht ht1 htl _, simplexPoint_mem ht ht1 htl _,
    simplexCoord i, ?_, ?_⟩
  · intro z hz
    obtain ⟨hz0, hsum⟩ := (simplex_mem htl ht1.le z).mp hz
    have hi : z i + 1 / 2 ≤ ∑ j, (z j + 1 / 2) :=
      Finset.single_le_sum (fun j _ => hz0 j) (Finset.mem_univ i)
    change simplexPoint t k i ≤ z i ∧ z i ≤ simplexPoint t (some i) i
    simp only [simplexPoint, hne, if_false, if_true]
    constructor <;> linarith [hz0 i]
  · change simplexPoint t k i < simplexPoint t (some i) i
    simp only [simplexPoint, hne, if_false, if_true]
    linarith

private lemma antipodal_symm {d : ℕ} {K : Set (Fin d → ℝ)} {x y : Fin d → ℝ}
    (h : AreAntipodal K x y) : AreAntipodal K y x := by
  obtain ⟨hx, hy, f, hf, hlt⟩ := h
  refine ⟨hy, hx, -f, ?_, ?_⟩
  · intro z hz
    exact ⟨neg_le_neg (hf z hz).2, neg_le_neg (hf z hz).1⟩
  · exact neg_lt_neg hlt

private lemma simplex_antipodal {d : ℕ} {t lam : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (htl : t ≤ lam)
    (k j : Option (Fin d)) (hne : k ≠ j) :
    AreAntipodal (simplexBody d t lam) (simplexPoint t k) (simplexPoint t j) := by
  cases j with
  | some i => exact simplex_antipodal_to_some ht ht1 htl k i hne
  | none =>
    cases k with
    | none => exact False.elim (hne rfl)
    | some i =>
      exact antipodal_symm (simplex_antipodal_to_some ht ht1 htl none i (by simp))

private lemma simplex_lower {d : ℕ} (hd : 1 ≤ d) {t lam : ℝ}
    (ht : 0 < t) (ht1 : t < 1) (htl : t ≤ lam) :
    d + 1 ≤ illuminationNumber (simplexBody d t lam) := by
  classical
  let K := simplexBody d t lam
  let i : Fin d := ⟨0, hd⟩
  let p := simplexPoint (d := d) t
  have hK : IsConvexBody K := by
    refine ⟨carrier_convex _ (box_convex _ _ _), carrier_compact _ (box_compact _ _ _),
      p none, simplexPoint_mem ht ht1 htl _⟩
  have hdiff : p (some i) ≠ p none :=
    (simplexPoint_injective ht).ne (by simp)
  have hdim : 1 ≤ affineDim K := by
    have hv : p (some i) - p none ∈ vectorSpan ℝ K :=
      sub_mem_vectorSpan_of_mem_affineSpan
        (subset_affineSpan ℝ K (simplexPoint_mem ht ht1 htl _))
        (subset_affineSpan ℝ K (simplexPoint_mem ht ht1 htl _))
    let v : vectorSpan ℝ K := ⟨p (some i) - p none, hv⟩
    have hv0 : v ≠ 0 := by
      intro h
      exact hdiff (sub_eq_zero.mp (congrArg Subtype.val h))
    letI : Nontrivial (vectorSpan ℝ K) := ⟨v, 0, hv0⟩
    exact Module.finrank_pos
  let P := Finset.univ.image p
  have hP : P.card = d + 1 := by
    rw [show P = Finset.univ.image p from rfl,
      Finset.card_image_of_injective _ (simplexPoint_injective ht)]
    simp
  rw [← hP]
  apply card_le_illuminationNumber_of_pairwise_antipodal hK hdim P
  intro x hx y hy hxy
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
  exact simplex_antipodal ht ht1 htl k j (fun h => hxy (congrArg p h))

private lemma simplex_witness {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2)
    (d : ℕ) (hd : 1 ≤ d) :
    ∃ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (Y : Set (Fin 1 → ℝ)) (c : Fin 1 → ℝ),
      Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
      c ∈ A '' interior (centeredCube d) ∧ ScaledBasisBoxContained A Y c lam ∧
      0 < faceHitNumber (carrierBody A Y) ∧
      illuminationNumber (carrierBody A Y) = (d + 1) * faceHitNumber (carrierBody A Y) := by
  let t := (lam + 2) / 4
  let b := t - lam / 2 - (d : ℝ) / 2
  let l := t - lam - (d : ℝ) / 2
  let u := t - (d : ℝ) / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have htl : t ≤ lam := by dsimp [t]; linarith
  have ht2 : lam / 2 < t := by dsimp [t]; linarith
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hbl : l ≤ b - lam / 2 := by dsimp [l, b]; linarith
  have hbu : b + lam / 2 ≤ u := by dsimp [u, b]; linarith
  have hlu : l < u := by dsimp [l, u]; linarith
  have hc : (fun _ : Fin 1 => b) ∈ sumRow d '' interior (centeredCube d) := by
    apply sumRow_center hd
    · dsimp [b]
      linarith
    · dsimp [b]
      linarith
  have hbase := sumRow_base_of_scaled (d := d) h1 hbl hbu
  have hhit : faceHitNumber (carrierBody (sumRow d) (box 1 l u)) = 1 :=
    simplex_hit ht ht1 htl
  refine ⟨sumRow d, box 1 l u, fun _ => b, sumRow_surjective hd,
    box_compact _ _ _, box_convex _ _ _, box_int hlu, hc,
    sumRow_scaled (by linarith) hbl hbu, by rw [hhit]; omega, ?_⟩
  apply le_antisymm
  · exact rankOne_first_bound _ (sumRow_surjective hd) _ (box_compact _ _ _)
      (box_convex _ _ _) (box_int hlu) _ hc hbase
  · rw [hhit, mul_one]
    exact simplex_lower hd ht ht1 htl

end Simplex

section BooleanChains

private def wordRank {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ∑ i, if v i then 1 else 0

private def layer (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun v => wordRank v = k

private lemma mem_layer {n k : ℕ} {v : Fin n → Bool} :
    v ∈ layer n k ↔ wordRank v = k := by
  simp [layer]

private lemma wordRank_prepend {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    wordRank (prepend b v) = (if b then 1 else 0) + wordRank v := by
  unfold wordRank
  rw [Fin.sum_univ_succ]
  simp only [prepend_zero, prepend_succ]

private lemma wordRank_filter {n : ℕ} (v : Fin n → Bool) :
    wordRank v = (Finset.univ.filter fun i => v i = true).card := by
  unfold wordRank
  rw [← Finset.sum_filter]
  simp

private lemma layer_card (n k : ℕ) : (layer n k).card = n.choose k := by
  classical
  let f : (Fin n → Bool) → Finset (Fin n) :=
    fun v => Finset.univ.filter fun i => v i = true
  have hf : Function.Injective f := by
    intro v w h
    ext i
    have hi : i ∈ f v ↔ i ∈ f w := by rw [h]
    simp [f] at hi
    cases hv : v i <;> cases hw : w i <;> simp [hv, hw] at hi ⊢
  have he : (layer n k).image f = Finset.univ.powersetCard k := by
    ext s
    constructor
    · intro hs
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        (wordRank_filter v).symm.trans (mem_layer.mp hv)⟩
    · intro hs
      let v : Fin n → Bool := fun i => decide (i ∈ s)
      have hv : f v = s := by
        ext i
        simp [f, v]
      refine Finset.mem_image.mpr ⟨v, mem_layer.mpr ?_, hv⟩
      rw [wordRank_filter]
      change (f v).card = k
      rw [hv]
      exact (Finset.mem_powersetCard.mp hs).2
  rw [← Finset.card_image_of_injective _ hf, he, Finset.card_powersetCard]
  simp

private def rises {n : ℕ} (v w : Fin n → Bool) : Prop :=
  ∃ i, v i = false ∧ w = Function.update v i true

private lemma rises_rank {n : ℕ} {v w : Fin n → Bool} (h : rises v w) :
    wordRank w = wordRank v + 1 := by
  classical
  obtain ⟨i, hi, rfl⟩ := h
  have he : ∀ j : Fin n,
      (if Function.update v i true j then 1 else 0 : ℕ) =
        (if v j then 1 else 0) + (if j = i then 1 else 0) := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [Function.update_of_ne hj, hj]
  unfold wordRank
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

private lemma rises_prepend {n : ℕ} {v w : Fin n → Bool} (b : Bool)
    (h : rises v w) : rises (prepend b v) (prepend b w) := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i.succ, by simpa using hi, ?_⟩
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero i))]
    simp
  · by_cases hk : k = i
    · subst k
      simp
    · simp [Function.update_of_ne hk, hk]

private lemma rises_head {n : ℕ} (v : Fin n → Bool) :
    rises (prepend false v) (prepend true v) := by
  refine ⟨0, by simp, ?_⟩
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private def chainTail {n : ℕ} (v : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i => v i.succ

@[simp] private lemma chainTail_prepend {n : ℕ} (b : Bool) (v : Fin n → Bool) :
    chainTail (prepend b v) = v := by
  ext i
  simp [chainTail]

private def chainRemaining {n : ℕ} (q : (Fin n → Bool) → ℕ)
    (v : Fin (n + 1) → Bool) : ℕ :=
  if v 0 then q (chainTail v) - 1 else q (chainTail v) + 1

private def chainRaise {n : ℕ} (q : (Fin n → Bool) → ℕ)
    (up : (Fin n → Bool) → (Fin n → Bool))
    (v : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  if q (chainTail v) = 0 then prepend true (chainTail v)
  else prepend (v 0) (up (chainTail v))

private lemma chain_raise_step {n : ℕ} (q : (Fin n → Bool) → ℕ)
    (up : (Fin n → Bool) → (Fin n → Bool))
    (hup : ∀ v, 0 < q v → q (up v) + 1 = q v ∧ rises v (up v))
    (v : Fin (n + 1) → Bool) (hv : 0 < chainRemaining q v) :
    chainRemaining q (chainRaise q up v) + 1 = chainRemaining q v ∧
    rises v (chainRaise q up v) := by
  obtain ⟨b, w, rfl⟩ := prepend_surjective v
  cases b with
  | false =>
    by_cases hq : q w = 0
    · simp [chainRaise, chainRemaining, hq, rises_head]
    · obtain ⟨he, hr⟩ := hup w (Nat.pos_of_ne_zero hq)
      simp only [chainRaise, chainTail_prepend, hq, if_false, prepend_zero]
      refine ⟨?_, rises_prepend false hr⟩
      simp [chainRemaining]
      <;> omega
  | true =>
    simp [chainRemaining] at hv
    have hq : q w ≠ 0 := by omega
    obtain ⟨he, hr⟩ := hup w (by omega)
    simp only [chainRaise, chainTail_prepend, hq, if_false, prepend_zero]
    refine ⟨?_, rises_prepend true hr⟩
    simp [chainRemaining]
    <;> omega

private lemma chain_raise_injective {n : ℕ} (q : (Fin n → Bool) → ℕ)
    (up : (Fin n → Bool) → (Fin n → Bool))
    (hup : ∀ v, 0 < q v → q (up v) + 1 = q v ∧ rises v (up v))
    (hinj : Set.InjOn up {v | 0 < q v}) :
    Set.InjOn (chainRaise q up) {v | 0 < chainRemaining q v} := by
  intro v hv w hw he
  obtain ⟨b, x, rfl⟩ := prepend_surjective v
  obtain ⟨c, y, rfl⟩ := prepend_surjective w
  change 0 < chainRemaining q (prepend b x) at hv
  change 0 < chainRemaining q (prepend c y) at hw
  by_cases hx : q x = 0
  · have hb : b = false := by
      cases b <;> simp [chainRemaining, hx] at hv ⊢
    subst b
    by_cases hy : q y = 0
    · have hc : c = false := by
        cases c <;> simp [chainRemaining, hy] at hw ⊢
      subst c
      simp [chainRaise, hx, hy] at he
      have hxy := prepend_injective true he
      rw [hxy]
    · simp [chainRaise, hx, hy] at he
      have hc : true = c := by simpa using congrFun he 0
      subst c
      have hxy : x = up y := prepend_injective true he
      have hq := (hup y (Nat.pos_of_ne_zero hy)).1
      rw [hxy] at hx
      simp [chainRemaining] at hw
      omega
  · by_cases hy : q y = 0
    · have hc : c = false := by
        cases c <;> simp [chainRemaining, hy] at hw ⊢
      subst c
      simp [chainRaise, hx, hy] at he
      have hb : b = true := by simpa using congrFun he 0
      subst b
      have hxy : up x = y := prepend_injective true he
      have hq := (hup x (Nat.pos_of_ne_zero hx)).1
      rw [← hxy] at hy
      simp [chainRemaining] at hv
      omega
    · simp [chainRaise, hx, hy] at he
      have hbc : b = c := by simpa using congrFun he 0
      subst c
      have hxy : up x = up y := prepend_injective b he
      have h := hinj (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy) hxy
      rw [h]

private lemma symmetric_chain_successor (n : ℕ) :
    ∃ (q : (Fin n → Bool) → ℕ) (up : (Fin n → Bool) → (Fin n → Bool)),
      (∀ v, n ≤ 2 * wordRank v + q v) ∧
      (∀ v, 0 < q v → q (up v) + 1 = q v ∧ rises v (up v)) ∧
      Set.InjOn up {v | 0 < q v} := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, id, fun _ => Nat.zero_le _, by simp, Set.injOn_id _⟩
  | succ n ih =>
    obtain ⟨q, up, hq, hup, hinj⟩ := ih
    refine ⟨chainRemaining q, chainRaise q up, ?_,
      chain_raise_step q up hup, chain_raise_injective q up hup hinj⟩
    intro v
    obtain ⟨b, w, rfl⟩ := prepend_surjective v
    have h := hq w
    cases b <;> simp [chainRemaining, wordRank_prepend] <;> omega

private lemma choose_adjacent (n k : ℕ) :
    (k + 1) * n.choose (k + 1) + k * n.choose k = n * n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h := ih k
      have h' := ih (k + 1)
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ]
      nlinarith

private lemma middle_layer_identity {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) * ((layer (2 * m) (m - 1)).card : ℝ) =
      (m : ℝ) * ((layer (2 * m) m).card : ℝ) := by
  rw [layer_card, layer_card]
  have h := choose_adjacent (2 * m) (m - 1)
  rw [Nat.sub_add_cancel hm] at h
  have he : (m + 1) * (2 * m).choose (m - 1) = m * (2 * m).choose m := by
    have hm' : m - 1 + 1 = m := by omega
    nlinarith [congrArg (fun k => k * (2 * m).choose (m - 1)) hm']
  exact_mod_cast he

private lemma middle_layer_pos (m : ℕ) :
    0 < (layer (2 * m) m).card := by
  rw [layer_card]
  exact Nat.choose_pos (by omega)

end BooleanChains

section EvenMatching

private def evenWeights (m : ℕ) (lam : ℝ) : Fin (2 * m + 1) → ℝ :=
  prepend lam (fun _ => 1)

private def evenLevel (m : ℕ) (lam : ℝ) : ℝ := (m : ℝ) + lam / 2

private def evenSection (m : ℕ) (lam : ℝ) : Set (Fin (2 * m + 1) → ℝ) :=
  hyperplaneSection (evenWeights m lam) (evenLevel m lam)

private lemma evenWeight_prepend {m : ℕ} (lam : ℝ) (b : Bool)
    (v : Fin (2 * m) → Bool) :
    cubeCornerWeight (evenWeights m lam) (prepend b v) =
      (if b then lam else 0) + (wordRank v : ℝ) := by
  unfold cubeCornerWeight evenWeights
  rw [Fin.sum_univ_succ]
  simp [wordRank, Nat.cast_sum]
  <;> split <;> simp_all

private lemma even_positive {m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) :
    ∀ i, 0 < evenWeights m lam i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [evenWeights]
    <;> linarith
  · simp [evenWeights]

private lemma even_attains {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    AttainsEndpoints (evenSection m lam) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : (∑ i, evenWeights m lam i) = lam + 2 * (m : ℝ) := by
    rw [Fin.sum_univ_succ]
    simp [evenWeights]
  apply section_attains _ _ (even_positive h1)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [evenWeights, prepend_zero, prepend_succ, evenLevel] <;> linarith
  · intro i
    rw [hs]
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [evenWeights, prepend_zero, prepend_succ, evenLevel] <;> linarith

private lemma even_admissible {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    IsSectionOrSegment (evenSection m lam) := by
  exact Or.inr ⟨by omega, evenWeights m lam, evenLevel m lam,
    even_positive h1, rfl, even_attains hm h1 h2⟩

private lemma even_no_binary {m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    binaryPointsOn (evenWeights m lam) (evenLevel m lam) = ∅ := by
  ext v
  obtain ⟨b, w, rfl⟩ := prepend_surjective v
  simp only [binaryPointsOn, Set.mem_setOf_eq, evenWeight_prepend, evenLevel,
    Set.notMem_empty, iff_false]
  cases b with
  | false =>
    simp only [Bool.false_eq_true, if_false, zero_add]
    intro he
    have hlo : m < wordRank w := by
      exact_mod_cast (show (m : ℝ) < (wordRank w : ℝ) by linarith)
    have hhi : wordRank w < m + 1 := by
      exact_mod_cast (show (wordRank w : ℝ) < (m : ℝ) + 1 by linarith)
    omega
  | true =>
    simp only [if_true]
    intro he
    have hlo : wordRank w < m := by
      exact_mod_cast (show (wordRank w : ℝ) < (m : ℝ) by linarith)
    have hhi : m < wordRank w + 1 := by
      exact_mod_cast (show (m : ℝ) < (wordRank w : ℝ) + 1 by linarith)
    omega

private lemma even_vertical {m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam)
    {v : Fin (2 * m) → Bool} (hv : wordRank v = m) :
    IsCrossingEdge (evenWeights m lam) (evenLevel m lam)
      (prepend false v) (prepend true v) := by
  refine ⟨rises_head v, ?_, ?_⟩ <;>
    simp [evenWeight_prepend, hv, evenLevel] <;> linarith

private lemma even_upper_edge {m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2)
    {v w : Fin (2 * m) → Bool} (hv : wordRank v = m) (hr : rises v w) :
    IsCrossingEdge (evenWeights m lam) (evenLevel m lam)
      (prepend false v) (prepend false w) := by
  have hw := rises_rank hr
  refine ⟨rises_prepend false hr, ?_, ?_⟩ <;>
    simp [evenWeight_prepend, hv, hw, evenLevel] <;> linarith

private lemma even_lower_edge {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2)
    {v w : Fin (2 * m) → Bool} (hv : wordRank v = m - 1) (hr : rises v w) :
    IsCrossingEdge (evenWeights m lam) (evenLevel m lam)
      (prepend true v) (prepend true w) := by
  have hw : wordRank w = m := by rw [rises_rank hr, hv]; omega
  have hv' : (wordRank v : ℝ) + 1 = m := by
    exact_mod_cast (show wordRank v + 1 = m by omega)
  refine ⟨rises_prepend true hr, ?_, ?_⟩ <;>
    simp only [evenWeight_prepend, if_true, evenLevel, hw] <;> linarith

private def evenSources (m : ℕ) : Finset (Fin (2 * m + 1) → Bool) :=
  ((layer (2 * m) m).image (prepend false)) ∪
    ((layer (2 * m) (m - 1)).image (prepend true))

private lemma evenSources_card (m : ℕ) :
    (evenSources m).card =
      (layer (2 * m) m).card + (layer (2 * m) (m - 1)).card := by
  have hd : Disjoint ((layer (2 * m) m).image (prepend false))
      ((layer (2 * m) (m - 1)).image (prepend true)) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y, _, he⟩ := Finset.mem_image.mp hz'
    have h := congrFun he 0
    simp at h
  unfold evenSources
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (prepend_injective false),
    Finset.card_image_of_injective _ (prepend_injective true)]

private def evenTarget {m : ℕ}
    (q : (Fin (2 * m) → Bool) → ℕ)
    (up : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool))
    (v : Fin (2 * m + 1) → Bool) : Fin (2 * m + 1) → Bool :=
  if v 0 then prepend true (up (chainTail v))
  else if q (chainTail v) = 0 then prepend true (chainTail v)
  else prepend false (up (chainTail v))

private lemma evenTarget_crosses {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2)
    (q : (Fin (2 * m) → Bool) → ℕ)
    (up : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool))
    (hq : ∀ v, 2 * m ≤ 2 * wordRank v + q v)
    (hup : ∀ v, 0 < q v → q (up v) + 1 = q v ∧ rises v (up v))
    (v : Fin (2 * m + 1) → Bool) (hv : v ∈ evenSources m) :
    IsCrossingEdge (evenWeights m lam) (evenLevel m lam) v (evenTarget q up v) := by
  rcases Finset.mem_union.mp hv with hv | hv
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hr := mem_layer.mp hx
    by_cases h : q x = 0
    · simpa [evenTarget, h] using even_vertical h1 hr
    · simpa [evenTarget, h] using even_upper_edge h1 h2 hr
        (hup x (Nat.pos_of_ne_zero h)).2
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hr := mem_layer.mp hx
    have hpos : 0 < q x := by have := hq x; omega
    simpa [evenTarget] using even_lower_edge hm h1 h2 hr (hup x hpos).2

private lemma evenTarget_injective {m : ℕ} (hm : 1 ≤ m)
    (q : (Fin (2 * m) → Bool) → ℕ)
    (up : (Fin (2 * m) → Bool) → (Fin (2 * m) → Bool))
    (hq : ∀ v, 2 * m ≤ 2 * wordRank v + q v)
    (hup : ∀ v, 0 < q v → q (up v) + 1 = q v ∧ rises v (up v))
    (hinj : Set.InjOn up {v | 0 < q v}) :
    Set.InjOn (evenTarget q up) (↑(evenSources m) : Set (Fin (2 * m + 1) → Bool)) := by
  intro v hv w hw he
  have lower : ∀ x ∈ layer (2 * m) (m - 1), 2 ≤ q x := by
    intro x hx
    have h := hq x
    have hr := mem_layer.mp hx
    omega
  rcases Finset.mem_union.mp hv with hv | hv <;>
    rcases Finset.mem_union.mp hw with hw | hw <;>
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv <;>
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
  · by_cases hqx : q x = 0 <;> by_cases hqy : q y = 0
    · simp [evenTarget, hqx, hqy] at he
      rw [prepend_injective true he]
    · have h := congrFun he 0
      simp [evenTarget, hqx, hqy] at h
    · have h := congrFun he 0
      simp [evenTarget, hqx, hqy] at h
    · simp [evenTarget, hqx, hqy] at he
      have hxy := hinj (Nat.pos_of_ne_zero hqx) (Nat.pos_of_ne_zero hqy)
        (prepend_injective false he)
      rw [hxy]
  · by_cases hqx : q x = 0
    · simp [evenTarget, hqx] at he
      have hxy := prepend_injective true he
      have hqy := lower y hy
      have h := (hup y (by omega)).1
      rw [hxy] at hqx
      omega
    · have h := congrFun he 0
      simp [evenTarget, hqx] at h
  · by_cases hqy : q y = 0
    · simp [evenTarget, hqy] at he
      have hxy := prepend_injective true he
      have hqx := lower x hx
      have h := (hup x (by omega)).1
      rw [← hxy] at hqy
      omega
    · have h := congrFun he 0
      simp [evenTarget, hqy] at h
  · simp [evenTarget] at he
    have hqx := lower x hx
    have hqy := lower y hy
    have hxy := hinj (show 0 < q x by omega) (show 0 < q y by omega)
      (prepend_injective true he)
    rw [hxy]

private lemma matching_of_injective_target {n : ℕ} (a : Fin n → ℝ) (c : ℝ)
    (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → (Fin n → Bool))
    (hf : ∀ v ∈ S, IsCrossingEdge a c v (f v))
    (hinj : Set.InjOn f (↑S : Set (Fin n → Bool))) :
    S.card ≤ maxCrossingMatching a c := by
  classical
  let M := S.image fun v => (v, f v)
  have hM : IsCrossingMatching a c M := by
    constructor
    · intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact hf v hv
    · intro e he e' he' hne
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he'
      have hvw : v ≠ w := fun h => hne (by rw [h])
      have h₁ := (hf v hv).2
      have h₂ := (hf w hw).2
      refine ⟨hvw, ?_, ?_, fun h => hvw (hinj hv hw h)⟩
      · intro h
        change v = f w at h
        rw [h] at h₁
        linarith
      · intro h
        change f v = w at h
        rw [h] at h₁
        linarith
  have hcard : M.card = S.card :=
    Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
  unfold maxCrossingMatching
  apply le_csSup
  · refine ⟨Fintype.card ((Fin n → Bool) × (Fin n → Bool)), ?_⟩
    rintro k ⟨N, _, rfl⟩
    exact Finset.card_le_univ N
  · exact ⟨M, hM, hcard⟩

private lemma even_matching_lower {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    (layer (2 * m) m).card + (layer (2 * m) (m - 1)).card ≤
      maxCrossingMatching (evenWeights m lam) (evenLevel m lam) := by
  obtain ⟨q, up, hq, hup, hinj⟩ := symmetric_chain_successor (2 * m)
  rw [← evenSources_card]
  exact matching_of_injective_target _ _ _ (evenTarget q up)
    (evenTarget_crosses hm h1 h2 q up hq hup)
    (evenTarget_injective hm q up hq hup hinj)

private lemma crossing_weight_update {n : ℕ} (a : Fin n → ℝ)
    (v : Fin n → Bool) {i : Fin n} (hi : v i = false) :
    cubeCornerWeight a (Function.update v i true) = cubeCornerWeight a v + a i := by
  classical
  have he : ∀ j : Fin n,
      a j * (if Function.update v i true j then 1 else 0) =
        a j * (if v j then 1 else 0) + (if j = i then a i else 0) := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [Function.update_of_ne hj, hj]
  unfold cubeCornerWeight
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp

private lemma even_crossing_source {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2)
    {v w : Fin (2 * m + 1) → Bool}
    (h : IsCrossingEdge (evenWeights m lam) (evenLevel m lam) v w) :
    v ∈ evenSources m := by
  obtain ⟨⟨i, hi, rfl⟩, hl, hu⟩ := h
  rw [crossing_weight_update _ _ hi] at hu
  obtain ⟨b, x, rfl⟩ := prepend_surjective v
  rw [evenWeight_prepend] at hl hu
  unfold evenLevel at hl hu
  cases b with
  | false =>
    have hstep : evenWeights m lam i ≤ lam := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [evenWeights]
      · simpa [evenWeights] using h1
    simp only [Bool.false_eq_true, if_false, zero_add] at hl hu
    have hlo : m < wordRank x + 1 := by
      exact_mod_cast (show (m : ℝ) < (wordRank x : ℝ) + 1 by linarith)
    have hhi : wordRank x < m + 1 := by
      exact_mod_cast (show (wordRank x : ℝ) < (m : ℝ) + 1 by linarith)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨x, mem_layer.mpr (by omega), rfl⟩))
  | true =>
    have hstep : evenWeights m lam i = 1 := by
      revert hi
      refine Fin.cases ?_ (fun j _ => ?_) i
      · simp
      · simp [evenWeights]
    simp only [if_true, hstep] at hl hu
    have hlo : m < wordRank x + 2 := by
      exact_mod_cast (show (m : ℝ) < (wordRank x : ℝ) + 2 by linarith)
    have hhi : wordRank x < m := by
      exact_mod_cast (show (wordRank x : ℝ) < (m : ℝ) by linarith)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨x, mem_layer.mpr (by omega), rfl⟩))

private lemma even_matching_upper {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    maxCrossingMatching (evenWeights m lam) (evenLevel m lam) ≤
      (layer (2 * m) m).card + (layer (2 * m) (m - 1)).card := by
  classical
  rw [← evenSources_card]
  unfold maxCrossingMatching
  apply csSup_le
  · exact ⟨0, ∅, ⟨by simp, by simp⟩, by simp⟩
  · rintro k ⟨M, hM, rfl⟩
    have hinj : Set.InjOn Prod.fst (↑M : Set ((Fin (2 * m + 1) → Bool) ×
        (Fin (2 * m + 1) → Bool))) := by
      intro e he e' he' heq
      by_contra hne
      exact (hM.2 e he e' he' hne).1 heq
    rw [← Finset.card_image_iff.mpr hinj]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    exact even_crossing_source hm h1 h2 (hM.1 e he)

private lemma even_section_count {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    illuminationNumber (evenSection m lam) =
      (layer (2 * m) m).card + (layer (2 * m) (m - 1)).card := by
  have he := (theorem_1_3_proof (by omega : 2 ≤ 2 * m + 1)
    (evenWeights m lam) (even_positive h1) (evenLevel m lam)
    (even_attains hm h1 h2)).1
  unfold evenSection
  rw [he, even_no_binary h1 h2, Set.ncard_empty, zero_add]
  exact le_antisymm (even_matching_upper hm h1 h2) (even_matching_lower hm h1 h2)

end EvenMatching

section EvenGeometry

private def evenBody (m : ℕ) (lam : ℝ) : Set (Fin (2 * m) → ℝ) :=
  carrierBody (sumRow (2 * m)) (box 1 (-(lam / 2)) (lam / 2))

private def evenLiftLinear (m : ℕ) (lam : ℝ) :
    (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin (2 * m + 1) → ℝ) where
  toFun x := prepend (-(∑ i, x i) / lam) x
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Finset.sum_add_distrib]
      <;> ring
    · simp
  map_smul' t x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [← Finset.mul_sum]
      <;> ring
    · simp

private def evenLift (m : ℕ) (lam : ℝ) :
    (Fin (2 * m) → ℝ) →ᵃ[ℝ] (Fin (2 * m + 1) → ℝ) where
  toFun x := prepend (1 / 2 - (∑ i, x i) / lam) (fun i => x i + 1 / 2)
  linear := evenLiftLinear m lam
  map_vadd' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [evenLiftLinear, vadd_eq_add, Finset.sum_add_distrib]
      <;> ring
    · simp [evenLiftLinear, vadd_eq_add]
      <;> ring

@[simp] private lemma evenLift_zero {m : ℕ} {lam : ℝ} (x : Fin (2 * m) → ℝ) :
    evenLift m lam x 0 = 1 / 2 - (∑ i, x i) / lam := by
  simp [evenLift]

@[simp] private lemma evenLift_succ {m : ℕ} {lam : ℝ} (x : Fin (2 * m) → ℝ)
    (i : Fin (2 * m)) : evenLift m lam x i.succ = x i + 1 / 2 := by
  simp [evenLift]

private lemma evenLift_injective (m : ℕ) (lam : ℝ) :
    Function.Injective (evenLift m lam) := by
  intro x y he
  ext i
  have h := congrFun he i.succ
  simp at h
  exact h

private lemma evenLift_image {m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) :
    evenLift m lam '' evenBody m lam = evenSection m lam := by
  have hp : 0 < lam := by linarith
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hC, hl, hu⟩ := sumRow_mem.mp hx
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [evenLift_zero]
        have hlow : -(1 / 2 : ℝ) ≤ (∑ i, x i) / lam := by
          rw [le_div_iff₀ hp]
          linarith
        have hhigh : (∑ i, x i) / lam ≤ 1 / 2 := by
          rw [div_le_iff₀ hp]
          linarith
        exact ⟨by linarith, by linarith⟩
      · rw [evenLift_succ]
        have hj := hC j
        exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · rw [Fin.sum_univ_succ]
      simp only [evenWeights, prepend_zero, prepend_succ, evenLift_zero,
        evenLift_succ, one_mul, sum_translate, evenLevel]
      push_cast
      field_simp
      <;> ring
  · rintro ⟨hC, he⟩
    let x : Fin (2 * m) → ℝ := fun i => y i.succ - 1 / 2
    have hx : ∀ i, y i.succ = x i + 1 / 2 := by
      intro i
      dsimp [x]
      ring
    rw [Fin.sum_univ_succ] at he
    simp only [evenWeights, prepend_zero, prepend_succ, one_mul, evenLevel] at he
    simp_rw [hx] at he
    rw [sum_translate] at he
    push_cast at he
    have he' : lam * y 0 + (∑ i, x i) = lam / 2 := by linarith
    have h0 := hC 0
    have hlow : 0 ≤ lam * y 0 := mul_nonneg hp.le h0.1
    have hhigh : lam * y 0 ≤ lam := by nlinarith [h0.2]
    refine ⟨x, sumRow_mem.mpr ⟨?_, by linarith, by linarith⟩, ?_⟩
    · intro i
      have hi := hC i.succ
      dsimp [x]
      exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
    · ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [evenLift_zero]
        have hdiv : (∑ i, x i) / lam = 1 / 2 - y 0 := by
          rw [div_eq_iff hp.ne']
          linarith
        rw [hdiv]
        ring
      · rw [evenLift_succ]
        exact (hx j).symm

private lemma even_body_count {m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    illuminationNumber (evenBody m lam) =
      (layer (2 * m) m).card + (layer (2 * m) (m - 1)).card := by
  have he := illuminationNumber_image_of_injOn (K := evenBody m lam)
    (evenLift m lam) (evenLift_injective m lam).injOn
  rw [evenLift_image h1, even_section_count hm h1 h2] at he
  exact he.symm

private lemma centeredCorner_sum {d : ℕ} (v : Fin d → Bool) :
    (∑ i, centeredCorner v i) = (wordRank v : ℝ) - (d : ℝ) / 2 := by
  have he : ∀ i, centeredCorner v i = (if v i then (1 : ℝ) else 0) - 1 / 2 := by
    intro i
    cases h : v i <;> norm_num [centeredCorner, h]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp [wordRank, Nat.cast_sum]
  <;> ring

private lemma even_retained {m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    retained (evenBody m lam) = layer (2 * m) m := by
  ext v
  rw [mem_retained, mem_layer]
  unfold evenBody
  rw [sumRow_mem, centeredCorner_sum]
  push_cast
  constructor
  · rintro ⟨_, hl, hu⟩
    have hlo : m < wordRank v + 1 := by
      exact_mod_cast (show (m : ℝ) < (wordRank v : ℝ) + 1 by linarith)
    have hhi : wordRank v < m + 1 := by
      exact_mod_cast (show (wordRank v : ℝ) < (m : ℝ) + 1 by linarith)
    omega
  · intro h
    rw [h]
    exact ⟨corner_mem_centeredCube v, by linarith, by linarith⟩

private lemma round_sum_face {d : ℕ} {l u : ℝ} (hw : 1 ≤ u - l)
    (fix : Fin d → Option Bool)
    (hne : (carrierBody (sumRow d) (box 1 l u) ∩ centeredCubeFace fix).Nonempty) :
    ∃ v : Fin d → Bool,
      centeredCorner v ∈ carrierBody (sumRow d) (box 1 l u) ∧ cornerOnFace fix v := by
  classical
  obtain ⟨x, hx, hface⟩ := hne
  let K := carrierBody (sumRow d) (box 1 l u)
  have aux : ∀ S : Finset (Fin d), ∃ y ∈ K ∩ centeredCubeFace fix,
      ∀ i ∈ S, y i = -(1 / 2 : ℝ) ∨ y i = 1 / 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨x, ⟨hx, hface⟩, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨y, hy, hS⟩ := ih
      by_cases he : y i = -(1 / 2 : ℝ) ∨ y i = 1 / 2
      · refine ⟨y, hy, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact he
        · exact hS _ hj
      have hfree : fix i = none := by
        cases hf : fix i with
        | none => rfl
        | some b =>
          have h := hy.2.2 i b hf
          exfalso
          apply he
          cases b with
          | false => exact Or.inl h
          | true => exact Or.inr h
      obtain ⟨hC, hl, hu⟩ := sumRow_mem.mp hy.1
      have hiC := hC i
      let s := ∑ j, y j
      have hb : ∃ b : ℝ, (b = -(1 / 2 : ℝ) ∨ b = 1 / 2) ∧
          l ≤ s + (b - y i) ∧ s + (b - y i) ≤ u := by
        by_cases h : l ≤ s + (-(1 / 2 : ℝ) - y i)
        · refine ⟨-(1 / 2), Or.inl rfl, h, ?_⟩
          dsimp [s]
          linarith [hiC.1]
        · refine ⟨1 / 2, Or.inr rfl, ?_, ?_⟩
          · dsimp [s] at *
            linarith [hiC.2]
          · linarith
      obtain ⟨b, hb, hbl, hbu⟩ := hb
      let z := y + Pi.single i (b - y i)
      have hzi : z i = b := by simp [z]
      have hzj : ∀ j, j ≠ i → z j = y j := by
        intro j hj
        simp [z, Pi.single_apply, hj]
      have hzC : z ∈ centeredCube d := by
        intro j
        by_cases hj : j = i
        · subst j
          rw [hzi]
          rcases hb with rfl | rfl <;> norm_num
        · rw [hzj j hj]
          exact hC j
      have hsum : (∑ j, z j) = s + (b - y i) := by
        simp [z, s, Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply]
      refine ⟨z, ⟨sumRow_mem.mpr ⟨hzC, by rw [hsum]; exact hbl,
        by rw [hsum]; exact hbu⟩, hzC, ?_⟩, ?_⟩
      · intro j c hc
        have hj : j ≠ i := by
          intro h
          subst j
          simp [hfree] at hc
        rw [hzj j hj]
        exact hy.2.2 j c hc
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [hzi]
          exact hb
        · rw [hzj j (fun h => hi (h ▸ hj))]
          exact hS j hj
  obtain ⟨y, hy, hb⟩ := aux Finset.univ
  let v : Fin d → Bool := fun i => decide (y i = 1 / 2)
  have hv : centeredCorner v = y := by
    ext i
    rcases hb i (Finset.mem_univ _) with h | h <;>
      norm_num [centeredCorner, v, h]
  refine ⟨v, by rw [hv]; exact hy.1, ?_⟩
  intro i b h
  have hi := hy.2.2 i b h
  cases b <;> norm_num [v, hi] at *

private lemma even_face_count {m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    faceHitNumber (evenBody m lam) = (layer (2 * m) m).card := by
  rw [← even_retained h1 h2]
  exact faceHit_eq_of_retained _ (round_sum_face (by linarith))

private lemma even_ratio {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    (illuminationNumber (evenBody m lam) : ℝ) / (faceHitNumber (evenBody m lam) : ℝ) =
      2 - 1 / ((m : ℝ) + 1) := by
  rw [even_body_count hm h1 h2, even_face_count h1 h2, Nat.cast_add]
  have hp : (0 : ℝ) < ((layer (2 * m) m).card : ℝ) := by
    exact_mod_cast middle_layer_pos m
  have hm' : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have he := middle_layer_identity hm
  rw [div_eq_iff hp.ne']
  field_simp
  <;> nlinarith

end EvenGeometry

section Products

private def blockRead {α : Type} {r d : ℕ} (x : Fin (r * d) → α)
    (j : Fin r) : Fin d → α :=
  fun i => x (finProdFinEquiv (j, i))

private def blockWrite {α : Type} {r d : ℕ} (x : Fin r → Fin d → α) :
    Fin (r * d) → α :=
  fun i => x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

@[simp] private lemma read_write {α : Type} {r d : ℕ} (x : Fin r → Fin d → α)
    (j : Fin r) : blockRead (blockWrite x) j = x j := by
  ext i
  simp [blockRead, blockWrite]

@[simp] private lemma write_read {α : Type} {r d : ℕ} (x : Fin (r * d) → α) :
    blockWrite (r := r) (d := d) (blockRead x) = x := by
  funext i
  exact congrArg x (finProdFinEquiv.apply_symm_apply i)

private def blockMap {d : ℕ} (r : ℕ)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) :
    (Fin (r * d) → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x j := A (blockRead x j) 0
  map_add' x y := by
    ext j
    have h : blockRead (x + y) j = blockRead x j + blockRead y j := rfl
    rw [h, map_add, Pi.add_apply, Pi.add_apply]
  map_smul' t x := by
    ext j
    have h : blockRead (t • x) j = t • blockRead x j := rfl
    rw [h, map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply]

private lemma blockMap_surjective {d : ℕ} (r : ℕ)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (hA : Function.Surjective A) :
    Function.Surjective (blockMap r A) := by
  intro y
  choose x hx using fun j : Fin r => hA (fun _ => y j)
  refine ⟨blockWrite x, ?_⟩
  ext j
  change A (blockRead (blockWrite x) j) 0 = y j
  rw [read_write, hx]

private lemma blockMap_mem {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (l u : ℝ) (x : Fin (r * d) → ℝ) :
    x ∈ carrierBody (blockMap r A) (box r l u) ↔
      ∀ j : Fin r, blockRead x j ∈ carrierBody A (box 1 l u) := by
  constructor
  · intro hx j
    refine ⟨fun i => hx.1 (finProdFinEquiv (j, i)), mem_box.mpr ?_⟩
    intro k
    have hk : k = 0 := Subsingleton.elim _ _
    rw [hk]
    exact mem_box.mp hx.2 j
  · intro hx
    constructor
    · intro i
      obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
      exact (hx j).1 k
    · exact mem_box.mpr fun j => mem_box.mp (hx j).2 0

private lemma blockMap_col {d r : ℕ} (j : Fin r) (i : Fin d) :
    linCol (blockMap r (sumRow d)) (finProdFinEquiv (j, i)) =
      Pi.single j (1 : ℝ) := by
  ext k
  change (∑ h : Fin d, (Pi.single (finProdFinEquiv (j, i)) (1 : ℝ) :
    Fin (r * d) → ℝ) (finProdFinEquiv (k, h))) =
      (Pi.single j (1 : ℝ) : Fin r → ℝ) k
  by_cases hk : k = j
  · subst k
    simp [Pi.single_apply, Equiv.apply_eq_iff_eq]
  · simp [Pi.single_apply, Equiv.apply_eq_iff_eq, hk]

private lemma blockMap_scaled {d r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ScaledBasisBoxContained (blockMap r (sumRow d))
      (box r (-(lam / 2)) (lam / 2)) 0 lam := by
  classical
  intro B hB z hz
  obtain ⟨t, ht, rfl⟩ := hz
  let A := blockMap r (sumRow d)
  have hcol : ∀ i : Fin (r * d), ∃ j : Fin r, linCol A i = Pi.single j (1 : ℝ) := by
    intro i
    obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact ⟨j, blockMap_col j k⟩
  choose f hf using hcol
  have hinj : ∀ i ∈ B, ∀ k ∈ B, f i = f k → i = k := by
    intro i hi k hk he
    have hc : linCol A i = linCol A k := by rw [hf i, hf k, he]
    have h : (⟨i, hi⟩ : B) = ⟨k, hk⟩ := hB.2.injective hc
    exact congrArg Subtype.val h
  apply mem_box.mpr
  intro j
  have hbound : |(∑ i ∈ B, t i • linCol A i) j| ≤ 1 / 2 := by
    rw [Finset.sum_apply]
    by_cases h : ∃ i ∈ B, f i = j
    · obtain ⟨i, hi, hfi⟩ := h
      rw [Finset.sum_eq_single i]
      · rw [hf i, hfi]
        simpa using ht i hi
      · intro k hk hki
        have hne : j ≠ f k := by
          intro he
          exact hki (hinj k hk i hi (he.symm.trans hfi.symm))
        simp [hf k, Pi.single_apply, hne]
      · exact fun hn => False.elim (hn hi)
    · have he : ∀ i ∈ B, (t i • linCol A i) j = 0 := by
        intro i hi
        have hne : j ≠ f i := fun he => h ⟨i, hi, he.symm⟩
        simp [hf i, Pi.single_apply, hne]
      rw [Finset.sum_eq_zero he]
      norm_num
  have hl := (abs_le.mp hbound).1
  have hu := (abs_le.mp hbound).2
  change -(lam / 2) ≤ (0 + lam • (∑ i ∈ B, t i • linCol A i)) j ∧
    (0 + lam • (∑ i ∈ B, t i • linCol A i)) j ≤ lam / 2
  simp only [zero_add, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

private lemma block_face_meets {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (l u : ℝ)
    (fix : Fin (r * d) → Option Bool)
    (hne : (carrierBody (blockMap r A) (box r l u) ∩ centeredCubeFace fix).Nonempty)
    (j : Fin r) :
    (carrierBody A (box 1 l u) ∩ centeredCubeFace (blockRead fix j)).Nonempty := by
  obtain ⟨x, hx, hf⟩ := hne
  have h := (blockMap_mem A l u x).mp hx j
  exact ⟨blockRead x j, h, h.1, fun i b hb => hf.2 (finProdFinEquiv (j, i)) b hb⟩

private lemma block_corner {d r : ℕ} (v : Fin (r * d) → Bool) (j : Fin r) :
    blockRead (centeredCorner v) j = centeredCorner (blockRead v j : Fin d → Bool) := rfl

private lemma block_hits {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (l u : ℝ)
    (hhit : ∀ fix : Fin d → Option Bool,
      (carrierBody A (box 1 l u) ∩ centeredCubeFace fix).Nonempty →
        ∃ v, centeredCorner v ∈ carrierBody A (box 1 l u) ∧ cornerOnFace fix v) :
    faceHitNumber (carrierBody (blockMap r A) (box r l u)) =
      (retained (carrierBody (blockMap r A) (box r l u))).card := by
  apply faceHit_eq_of_retained
  intro fix hne
  choose v hv hf using fun j : Fin r =>
    hhit (blockRead fix j) (block_face_meets A l u fix hne j)
  refine ⟨blockWrite v, (blockMap_mem A l u _).mpr ?_, ?_⟩
  · intro j
    rw [block_corner, read_write]
    exact hv j
  · intro i b hb
    obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    have h := hf j k b hb
    simpa [blockWrite] using h

private lemma block_retained_card {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (l u : ℝ) :
    (retained (carrierBody (blockMap r A) (box r l u))).card =
      (retained (carrierBody A (box 1 l u))).card ^ r := by
  classical
  let R := retained (carrierBody A (box 1 l u))
  let T := retained (carrierBody (blockMap r A) (box r l u))
  have hmem : ∀ v : Fin (r * d) → Bool,
      v ∈ T ↔ ∀ j : Fin r, (blockRead v j : Fin d → Bool) ∈ R := by
    intro v
    simp only [T, R, mem_retained, blockMap_mem, block_corner]
  let e : ↥T ≃ (Fin r → ↥R) :=
    { toFun := fun v j => ⟨blockRead v.val j, (hmem _).mp v.property j⟩
      invFun := fun v => ⟨blockWrite (fun j => (v j).val), (hmem _).mpr (by
        intro j
        rw [read_write]
        exact (v j).property)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        exact write_read v.val
      right_inv := by
        intro v
        funext j
        apply Subtype.ext
        exact read_write (fun k => (v k).val) j }
  have h := Fintype.card_congr e
  simpa [T, R, Fintype.card_fun] using h

private def blockLiftLinear (r m : ℕ) (lam : ℝ) :
    (Fin (r * (2 * m)) → ℝ) →ₗ[ℝ] (Fin r → Fin (2 * m + 1) → ℝ) where
  toFun x j := evenLiftLinear m lam (blockRead x j)
  map_add' x y := by
    funext j
    change evenLiftLinear m lam (blockRead x j + blockRead y j) = _
    exact map_add _ _ _
  map_smul' t x := by
    funext j
    change evenLiftLinear m lam (t • blockRead x j) = _
    exact map_smul _ _ _

private def blockLift (r m : ℕ) (lam : ℝ) :
    (Fin (r * (2 * m)) → ℝ) →ᵃ[ℝ] (Fin r → Fin (2 * m + 1) → ℝ) where
  toFun x j := evenLift m lam (blockRead x j)
  linear := blockLiftLinear r m lam
  map_vadd' x y := by
    funext j
    change evenLift m lam (blockRead y j +ᵥ blockRead x j) = _
    exact (evenLift m lam).map_vadd (blockRead x j) (blockRead y j)

private lemma blockLift_injective (r m : ℕ) (lam : ℝ) :
    Function.Injective (blockLift r m lam) := by
  intro x y h
  have he : (blockRead x : Fin r → Fin (2 * m) → ℝ) = blockRead y := by
    funext j
    exact evenLift_injective m lam (congrFun h j)
  have h' := congrArg blockWrite he
  simpa using h'

private lemma blockLift_image {r m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) :
    blockLift r m lam ''
      carrierBody (blockMap r (sumRow (2 * m))) (box r (-(lam / 2)) (lam / 2)) =
      Set.pi Set.univ (fun _ : Fin r => evenSection m lam) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    intro j _
    rw [← evenLift_image h1]
    exact ⟨blockRead x j, (blockMap_mem _ _ _ _).mp hx j, rfl⟩
  · intro hy
    have h : ∀ j : Fin r, ∃ x ∈ evenBody m lam, evenLift m lam x = y j := by
      intro j
      have hj := hy j (Set.mem_univ _)
      rw [← evenLift_image h1] at hj
      exact hj
    choose x hx he using h
    refine ⟨blockWrite x, (blockMap_mem _ _ _ _).mpr ?_, ?_⟩
    · intro j
      rw [read_write]
      exact hx j
    · funext j
      change evenLift m lam (blockRead (blockWrite x) j) = y j
      rw [read_write, he]

private lemma block_illumination {r m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    illuminationNumber
      (carrierBody (blockMap r (sumRow (2 * m))) (box r (-(lam / 2)) (lam / 2))) =
      illuminationNumber (evenBody m lam) ^ r := by
  let K := carrierBody (blockMap r (sumRow (2 * m))) (box r (-(lam / 2)) (lam / 2))
  have he := illuminationNumber_image_of_injOn (K := K) (blockLift r m lam)
    (blockLift_injective r m lam).injOn
  have hi : blockLift r m lam '' K =
      Set.pi Set.univ (fun _ : Fin r => evenSection m lam) := blockLift_image h1
  rw [hi] at he
  have hp := theorem_1_3_products_proof (fun _ : Fin r => 2 * m + 1)
    (fun _ => evenSection m lam) (fun _ => even_admissible hm h1 h2)
  rw [← he, hp, even_body_count hm h1 h2]
  simp [even_section_count hm h1 h2]

private lemma block_face_count {r m : ℕ} {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    faceHitNumber
      (carrierBody (blockMap r (sumRow (2 * m))) (box r (-(lam / 2)) (lam / 2))) =
      faceHitNumber (evenBody m lam) ^ r := by
  rw [block_hits _ _ _ (round_sum_face (by linarith)), block_retained_card]
  rw [even_face_count h1 h2]
  have h : retained (carrierBody (sumRow (2 * m))
      (box 1 (-(lam / 2)) (lam / 2))) = layer (2 * m) m := even_retained h1 h2
  rw [h]

private lemma block_ratio {r m : ℕ} (hm : 1 ≤ m) {lam : ℝ}
    (h1 : 1 ≤ lam) (h2 : lam < 2) :
    (illuminationNumber
      (carrierBody (blockMap r (sumRow (2 * m))) (box r (-(lam / 2)) (lam / 2))) : ℝ) /
    (faceHitNumber
      (carrierBody (blockMap r (sumRow (2 * m))) (box r (-(lam / 2)) (lam / 2))) : ℝ) =
      (2 - 1 / ((m : ℝ) + 1)) ^ r := by
  rw [block_illumination hm h1 h2, block_face_count h1 h2, Nat.cast_pow, Nat.cast_pow,
    ← div_pow, even_ratio hm h1 h2]

private lemma block_box_eq {r : ℕ} (l u : ℝ) :
    {y : Fin r → ℝ | ∀ j : Fin r, (fun _ : Fin 1 => y j) ∈ box 1 l u} =
      box r l u := by
  ext y
  constructor
  · intro h
    exact mem_box.mpr fun j => mem_box.mp (h j) 0
  · intro h j
    exact mem_box.mpr fun _ => mem_box.mp h j

end Products

/-- **Theorem 1.8 (sharpness & products, §10):** For every `1 ≤ λ < 2`:
(1) in every dimension `d ≥ 1`, the `(d + 1)` bound is attained under `c + λ Z_B ⊆ Y`;
(2) in every even dimension `2m` (`m ≥ 1`), there is a centered (`c = 0`) rank-one example `K_m`
    with `λ Z_B ⊆ Y` and ratio `I(K_m) / τ(K_m) = 2 - 1 / (m + 1)` whose `r`-fold product
    (rank `r`, dimension `2 m r`, block-diagonal map on `r` disjoint `2m`-blocks) satisfies
    `λ Z_B ⊆ Y^r` and attains the exact product ratio `(2 - 1 / (m + 1))^r` for every `r ≥ 1`,
    hence tending to `2^r` as `m → ∞`. -/
theorem theorem_1_8_sharp_proof {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    (∀ d : ℕ, 1 ≤ d →
      ∃ (A : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (Y : Set (Fin 1 → ℝ)) (c : Fin 1 → ℝ),
        Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
        c ∈ A '' interior (centeredCube d) ∧ ScaledBasisBoxContained A Y c lam ∧
        0 < faceHitNumber (carrierBody A Y) ∧
        illuminationNumber (carrierBody A Y) = (d + 1) * faceHitNumber (carrierBody A Y)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ (A : (Fin (2 * m) → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (Y : Set (Fin 1 → ℝ)),
        Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
        (0 : Fin 1 → ℝ) ∈ A '' interior (centeredCube (2 * m)) ∧
        ScaledBasisBoxContained A Y 0 lam ∧
        0 < faceHitNumber (carrierBody A Y) ∧
        (illuminationNumber (carrierBody A Y) : ℝ) / (faceHitNumber (carrierBody A Y) : ℝ) =
          2 - 1 / ((m : ℝ) + 1) ∧
        ∀ r : ℕ, 1 ≤ r →
          let Ar : (Fin (r * (2 * m)) → ℝ) →ₗ[ℝ] (Fin r → ℝ) :=
            { toFun := fun x j => A (fun k => x (finProdFinEquiv (j, k))) 0
              map_add' := fun x y => by
                ext j
                have : (fun k => (x + y) (finProdFinEquiv (j, k))) =
                    (fun k => x (finProdFinEquiv (j, k))) + (fun k => y (finProdFinEquiv (j, k))) := rfl
                rw [this, map_add, Pi.add_apply, Pi.add_apply]
              map_smul' := fun t x => by
                ext j
                have : (fun k => (t • x) (finProdFinEquiv (j, k))) =
                    t • (fun k => x (finProdFinEquiv (j, k))) := rfl
                rw [this, map_smul, Pi.smul_apply, Pi.smul_apply, RingHom.id_apply] }
          let Yr : Set (Fin r → ℝ) := {y | ∀ j : Fin r, (fun _ : Fin 1 => y j) ∈ Y}
          Function.Surjective Ar ∧ IsCompact Yr ∧ Convex ℝ Yr ∧ (interior Yr).Nonempty ∧
          (0 : Fin r → ℝ) ∈ Ar '' interior (centeredCube (r * (2 * m))) ∧
          ScaledBasisBoxContained Ar Yr 0 lam ∧
          0 < faceHitNumber (carrierBody Ar Yr) ∧
          (illuminationNumber (carrierBody Ar Yr) : ℝ) / (faceHitNumber (carrierBody Ar Yr) : ℝ) =
            (2 - 1 / ((m : ℝ) + 1)) ^ r) := by
  refine ⟨simplex_witness h1 h2, ?_⟩
  intro m hm
  have hd : 1 ≤ 2 * m := by omega
  have hp : 0 ≤ lam := by linarith
  have hlu : -(lam / 2) < lam / 2 := by linarith
  have hface : 0 < faceHitNumber (evenBody m lam) := by
    rw [even_face_count h1 h2]
    exact middle_layer_pos m
  refine ⟨sumRow (2 * m), box 1 (-(lam / 2)) (lam / 2),
    sumRow_surjective hd, box_compact _ _ _, box_convex _ _ _, box_int hlu,
    zero_mem_image_centered_interior _, sumRow_scaled_zero hp,
    hface, even_ratio hm h1 h2, ?_⟩
  intro r hr
  let B := blockMap r (sumRow (2 * m))
  let Z := {y : Fin r → ℝ | ∀ j : Fin r,
    (fun _ : Fin 1 => y j) ∈ box 1 (-(lam / 2)) (lam / 2)}
  change Function.Surjective B ∧ IsCompact Z ∧ Convex ℝ Z ∧ (interior Z).Nonempty ∧
    (0 : Fin r → ℝ) ∈ B '' interior (centeredCube (r * (2 * m))) ∧
    ScaledBasisBoxContained B Z 0 lam ∧
    0 < faceHitNumber (carrierBody B Z) ∧
    (illuminationNumber (carrierBody B Z) : ℝ) / (faceHitNumber (carrierBody B Z) : ℝ) =
      (2 - 1 / ((m : ℝ) + 1)) ^ r
  have hZ : Z = box r (-(lam / 2)) (lam / 2) := block_box_eq _ _
  rw [hZ]
  refine ⟨blockMap_surjective _ _ (sumRow_surjective hd), box_compact _ _ _,
    box_convex _ _ _, box_int hlu, zero_mem_image_centered_interior _,
    blockMap_scaled hp, ?_, block_ratio hm h1 h2⟩
  unfold B
  rw [block_face_count h1 h2]
  exact pow_pos hface r

end SlabsIllumination
