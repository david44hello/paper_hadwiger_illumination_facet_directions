-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.HyperplaneSection
public import SlabsIllumination.CarriersCore

@[expose] public section

noncomputable section
open scoped Classical
open Filter Topology

namespace SlabsIllumination

private def bit (b : Bool) : ℝ :=
  if b then 1 / 2 else -(1 / 2)

private def Fits {d : ℕ} (x : Fin d → ℝ) (v : Fin d → Bool) : Prop :=
  ∀ i b, x i = bit b → v i = b

private def freeCoords {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i => -(1 / 2 : ℝ) < x i ∧ x i < 1 / 2

private def roundCorner {d : ℕ} (x : Fin d → ℝ) : Fin d → Bool :=
  fun i => decide (x i = 1 / 2)

private def box {d : ℕ} (a : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (-a) a}

private lemma bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> norm_num [bit] at *

private lemma corner_mem {d : ℕ} (v : Fin d → Bool) :
    centeredCorner v ∈ centeredCube d := by
  intro i
  change bit (v i) ∈ Set.Icc _ _
  cases v i <;> norm_num [bit]

private lemma roundCorner_fits {d : ℕ} (x : Fin d → ℝ) :
    Fits x (roundCorner x) := by
  intro i b hb
  unfold roundCorner
  rw [hb]
  cases b <;> norm_num [bit]

private lemma fits_corner {d : ℕ} {u v : Fin d → Bool}
    (h : Fits (centeredCorner u) v) : v = u := by
  funext i
  exact h i (u i) rfl

private lemma fixed_of_not_free {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ centeredCube d) {i : Fin d} (hi : i ∉ freeCoords x) :
    ∃ b, x i = bit b := by
  have h := hx i
  simp only [freeCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  by_cases h' : x i = -(1 / 2 : ℝ)
  · exact ⟨false, h'⟩
  · refine ⟨true, ?_⟩
    change x i = 1 / 2
    by_contra h''
    exact hi ⟨lt_of_le_of_ne h.1 (Ne.symm h'), lt_of_le_of_ne h.2 h''⟩

private lemma not_free_of_fixed {d : ℕ} {x : Fin d → ℝ}
    {i : Fin d} {b : Bool} (h : x i = bit b) : i ∉ freeCoords x := by
  simp only [freeCoords, Finset.mem_filter, Finset.mem_univ, true_and, h]
  cases b <;> norm_num [bit]

private lemma fits_of_agree {d : ℕ} {x p : Fin d → ℝ} {v : Fin d → Bool}
    (hp : ∀ i ∉ freeCoords x, p i = x i) (hv : Fits p v) : Fits x v := by
  intro i b h
  exact hv i b ((hp i (not_free_of_fixed h)).trans h)

private lemma free_subset_of_agree {d : ℕ} {x p : Fin d → ℝ}
    (hp : ∀ i ∉ freeCoords x, p i = x i) :
    freeCoords p ⊆ freeCoords x := by
  intro i hi
  by_contra h
  apply h
  simpa only [freeCoords, Finset.mem_filter, hp i h] using hi

private lemma faceHit_le {d : ℕ} {K : Set (Fin d → ℝ)}
    (T : Finset (Fin d → Bool))
    (hT : ∀ x ∈ K, ∃ v ∈ T, Fits x v) :
    faceHitNumber K ≤ T.card := by
  apply Nat.sInf_le
  refine ⟨T, le_rfl, ?_⟩
  rintro fix ⟨x, hx, hface⟩
  obtain ⟨v, hv, hfit⟩ := hT x hx
  exact ⟨v, hv, fun i b hib => hfit i b (hface.2 i b hib)⟩

private lemma exists_hitting_set {d : ℕ} (K : Set (Fin d → ℝ))
    (hsub : K ⊆ centeredCube d) :
    ∃ T : Finset (Fin d → Bool), T.card ≤ faceHitNumber K ∧
      ∀ x ∈ K, ∃ v ∈ T, Fits x v := by
  let S := {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix : Fin d → Option Bool, (K ∩ centeredCubeFace fix).Nonempty →
      ∃ v ∈ T, cornerOnFace fix v}
  have hs : S.Nonempty := by
    refine ⟨(Finset.univ : Finset (Fin d → Bool)).card, Finset.univ, le_rfl, ?_⟩
    intro fix _
    refine ⟨fun i => (fix i).getD false, Finset.mem_univ _, ?_⟩
    intro i b hb
    simp [hb]
  obtain ⟨T, hT, ht⟩ := Nat.sInf_mem hs
  refine ⟨T, hT, ?_⟩
  intro x hx
  let f : Fin d → Option Bool := fun i =>
    if x i = 1 / 2 then some true
    else if x i = -(1 / 2 : ℝ) then some false else none
  have hf : x ∈ centeredCubeFace f := by
    refine ⟨hsub hx, ?_⟩
    intro i b hb
    unfold f at hb
    split at hb
    · rename_i h
      cases hb
      exact h
    · split at hb
      · rename_i h
        cases hb
        exact h
      · contradiction
  obtain ⟨v, hv, hfv⟩ := ht f ⟨x, hx, hf⟩
  refine ⟨v, hv, ?_⟩
  intro i b hb
  apply hfv
  unfold f
  rw [hb]
  cases b <;> norm_num [bit]

private lemma retained_le_faceHit {d : ℕ} {K : Set (Fin d → ℝ)}
    (hsub : K ⊆ centeredCube d) (R : Finset (Fin d → Bool))
    (hR : ∀ v ∈ R, centeredCorner v ∈ K) :
    R.card ≤ faceHitNumber K := by
  obtain ⟨T, hT, ht⟩ := exists_hitting_set K hsub
  apply le_trans _ hT
  apply Finset.card_le_card
  intro u hu
  obtain ⟨v, hv, hfit⟩ := ht _ (hR u hu)
  exact fits_corner hfit ▸ hv

private lemma box_eq_Icc {d : ℕ} (a : ℝ) :
    box (d := d) a = Set.Icc (fun _ => -a) (fun _ => a) := by
  ext x
  change (∀ i, -a ≤ x i ∧ x i ≤ a) ↔
    (∀ i, -a ≤ x i) ∧ ∀ i, x i ≤ a
  exact forall_and

private lemma box_compact {d : ℕ} (a : ℝ) : IsCompact (box (d := d) a) := by
  rw [box_eq_Icc]
  exact isCompact_Icc

private lemma box_convex {d : ℕ} (a : ℝ) : Convex ℝ (box (d := d) a) := by
  intro x hx y hy u v hu hv huv i
  exact (convex_Icc (-a) a) (hx i) (hy i) hu hv huv

private lemma box_interior {d : ℕ} {a : ℝ} {x : Fin d → ℝ}
    (hx : ∀ i, -a < x i ∧ x i < a) : x ∈ interior (box a) := by
  rw [mem_interior_iff_mem_nhds]
  change ∀ᶠ y in 𝓝 x, ∀ i, y i ∈ Set.Icc (-a) a
  apply Filter.eventually_all.mpr
  intro i
  have h : ContinuousAt (fun y : Fin d → ℝ => y i) x :=
    (continuous_apply i).continuousAt
  filter_upwards [h.eventually (Ioo_mem_nhds (hx i).1 (hx i).2)] with y hy
  exact ⟨hy.1.le, hy.2.le⟩

private lemma cube_zero_interior (d : ℕ) :
    (0 : Fin d → ℝ) ∈ interior (centeredCube d) := by
  apply box_interior (a := 1 / 2)
  intro i
  norm_num

private lemma strict_of_mem_cube_interior {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ interior (centeredCube d)) (i : Fin d) :
    -(1 / 2 : ℝ) < x i ∧ x i < 1 / 2 := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, x + t • (fun _ : Fin d => (1 : ℝ)) ∈
      centeredCube d := by
    have hc : Continuous (fun t : ℝ => x + t • (fun _ : Fin d => (1 : ℝ))) :=
      continuous_const.add (continuous_id.smul continuous_const)
    apply hc.continuousAt.eventually
    simpa using mem_interior_iff_mem_nhds.mp hx
  obtain ⟨t, ht, hpos⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  obtain ⟨s, hs, hneg⟩ :=
    ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ s : ℝ in 𝓝[<] 0, s < 0)).exists
  have h₁ := (ht i).2
  have h₂ := (hs i).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h₁ h₂
  constructor <;> linarith

private lemma full_span {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : (interior K).Nonempty) :
    affineSpan ℝ K = ⊤ ∧ affineDim K = d := by
  obtain ⟨x, hx⟩ := hK
  have hx' : x ∈ affineSpan ℝ K := subset_affineSpan ℝ K (interior_subset hx)
  have hv : ∀ v : Fin d → ℝ, v ∈ vectorSpan ℝ K := by
    intro v
    have hc : Continuous (fun t : ℝ => x + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ K := by
      apply hc.continuousAt.eventually
      simpa using mem_interior_iff_mem_nhds.mp hx
    obtain ⟨t, ht, hpos⟩ :=
      ((he.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
    have hm := sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K ht) hx'
    have hm' : t • v ∈ vectorSpan ℝ K := by
      simpa only [add_sub_cancel_left] using hm
    simpa [smul_smul, hpos.ne'] using (vectorSpan ℝ K).smul_mem t⁻¹ hm'
  constructor
  · apply top_unique
    intro y _
    simpa using add_mem_affineSpan_of_mem_vectorSpan hx' (hv (y - x))
  · have heq : vectorSpan ℝ K = ⊤ := top_unique fun v _ => hv v
    calc
      affineDim K = Module.finrank ℝ (⊤ : Submodule ℝ (Fin d → ℝ)) :=
        congrArg (fun S : Submodule ℝ (Fin d → ℝ) => Module.finrank ℝ S) heq
      _ = d := by simp

private lemma carrier_interior {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} {Y : Set (Fin r → ℝ)}
    {x : Fin d → ℝ} (hx : x ∈ interior (centeredCube d))
    (hy : A x ∈ interior Y) : x ∈ interior (carrierBody A Y) := by
  rw [mem_interior_iff_mem_nhds]
  exact inter_mem (mem_interior_iff_mem_nhds.mp hx)
    (A.continuous_of_finiteDimensional.continuousAt
      (mem_interior_iff_mem_nhds.mp hy))

private lemma carrier_body {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} {Y : Set (Fin r → ℝ)}
    (hc : IsCompact Y) (hv : Convex ℝ Y)
    (hne : (interior (carrierBody A Y)).Nonempty) :
    IsConvexBody (carrierBody A Y) := by
  refine ⟨?_, ?_, hne.mono interior_subset⟩
  · exact (box_convex (d := d) (1 / 2)).inter (hv.linear_preimage A)
  · exact (box_compact (d := d) (1 / 2)).inter_right
      (hc.isClosed.preimage A.continuous_of_finiteDimensional)

private lemma exists_positive_step {d : ℕ} {a : ℝ} {x v : Fin d → ℝ}
    (hx : x ∈ box a)
    (hl : ∀ i, x i = -a → 0 < v i)
    (hu : ∀ i, x i = a → v i < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior (box a) := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      -a < x i + t * v i ∧ x i + t * v i < a := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun t : ℝ => x i + t * v i) :=
      continuous_const.add (continuous_id.mul continuous_const)
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have hc0 : ContinuousAt (fun t : ℝ => x i + t * v i) 0 := hc.continuousAt
    apply Filter.Eventually.and
    · rcases (hx i).1.eq_or_lt with he | he
      · filter_upwards [hpos] with t ht
        have hp := mul_pos ht (hl i he.symm)
        linarith
      · have h0 : -a < x i + 0 * v i := by simpa using he
        have h' := hc0.eventually (lt_mem_nhds h0)
        exact h'.filter_mono nhdsWithin_le_nhds
    · rcases (hx i).2.eq_or_lt with he | he
      · filter_upwards [hpos] with t ht
        have hn := mul_neg_of_pos_of_neg ht (hu i he)
        linarith
      · have h0 : x i + 0 * v i < a := by simpa using he
        have h' := hc0.eventually (gt_mem_nhds h0)
        exact h'.filter_mono nhdsWithin_le_nhds
  filter_upwards [h] with t ht
  exact box_interior ht

private lemma convex_step_interior {r : ℕ} {Y : Set (Fin r → ℝ)}
    (hY : Convex ℝ Y) {x v : Fin r → ℝ} (hx : x ∈ Y)
    (hv : x + v ∈ interior Y) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    x + t • v ∈ interior Y := by
  let f : (Fin r → ℝ) → Fin r → ℝ := fun z => t⁻¹ • (z - (1 - t) • x)
  have hf : Continuous f := by
    have hid : Continuous (fun z : Fin r → ℝ => z) := continuous_id
    have hx' : Continuous (fun _ : Fin r → ℝ => (1 - t) • x) := continuous_const
    have ht' : Continuous (fun _ : Fin r → ℝ => t⁻¹) := continuous_const
    exact ht'.smul (hid.sub hx')
  have heq : f (x + t • v) = x + v := by
    ext i
    simp only [f, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    <;> ring
  rw [mem_interior_iff_mem_nhds]
  have hy : ∀ᶠ z in 𝓝 (x + t • v), f z ∈ Y := by
    apply hf.continuousAt.eventually
    rw [heq]
    exact mem_interior_iff_mem_nhds.mp hv
  filter_upwards [hy] with z hz
  have hm := hY hx hz (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
  have he : (1 - t) • x + t • f z = z := by
    unfold f
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    exact add_sub_cancel _ _
  rwa [he] at hm

private lemma lower_by_signs {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hsub : K ⊆ centeredCube d)
    (hint : (interior K).Nonempty) (hd : 1 ≤ d) :
    faceHitNumber K ≤ illuminationNumber K := by
  obtain ⟨htop, hdim⟩ := full_span hint
  have hdim' : 1 ≤ affineDim K := hdim.symm ▸ hd
  obtain ⟨V, hcard, hV⟩ :=
    exists_finset_illuminates_of_illuminationNumber hK hdim'
  let sign : (Fin d → ℝ) → Fin d → Bool := fun w i => decide (w i < 0)
  have hvne : V.Nonempty := by
    obtain ⟨x, hx⟩ := hK.intrinsicFrontier_nonempty hdim'
    obtain ⟨w, hw, _⟩ := hV x hx
    exact ⟨w, hw⟩
  rw [← hcard]
  apply le_trans _ (Finset.card_image_le (f := sign) (s := V))
  apply faceHit_le
  intro x hx
  by_cases hi : x ∈ intrinsicInterior ℝ K
  · obtain ⟨w, hw⟩ := hvne
    refine ⟨sign w, Finset.mem_image_of_mem sign hw, ?_⟩
    rw [intrinsicInterior_eq_interior_of_top htop] at hi
    intro i b hb
    have hs := strict_of_mem_cube_interior (interior_mono hsub hi) i
    rw [hb] at hs
    cases b <;> norm_num [bit] at hs
  · have hf : x ∈ intrinsicFrontier ℝ K := by
      rw [intrinsicFrontier_eq_sdiff hK.isClosed]
      exact ⟨hx, hi⟩
    obtain ⟨w, hw, t, ht, hw'⟩ := hV x hf
    rw [intrinsicInterior_eq_interior_of_top htop] at hw'
    refine ⟨sign w, Finset.mem_image_of_mem sign hw, ?_⟩
    intro i b hb
    have hs := strict_of_mem_cube_interior (interior_mono hsub hw') i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb] at hs
    cases b
    · have hp : 0 < t * w i := by
        norm_num [bit] at hs
        linarith
      have hp' := pos_of_mul_pos_right hp ht.le
      simp [sign, not_lt.mpr hp'.le]
    · have hn : t * w i < 0 := by
        norm_num [bit] at hs
        linarith
      have hn' := neg_of_mul_neg_right hn ht.le
      simp [sign, hn']

private lemma missing_corner_of_proper {d : ℕ} {K : Set (Fin d → ℝ)}
    (hsub : K ⊆ centeredCube d) (hconv : Convex ℝ K)
    (hne : K ≠ centeredCube d) :
    ∃ u : Fin d → Bool, centeredCorner u ∉ K := by
  by_contra! hall
  apply hne
  apply Set.Subset.antisymm hsub
  intro x hx
  suffices h : ∀ n : ℕ, ∀ y ∈ centeredCube d, (freeCoords y).card ≤ n → y ∈ K from
    h _ x hx le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy hn
    have he : y = centeredCorner (roundCorner y) := by
      funext i
      have hi : i ∉ freeCoords y := by
        intro h
        have := Finset.card_pos.mpr ⟨i, h⟩
        omega
      obtain ⟨b, hb⟩ := fixed_of_not_free hy hi
      change y i = bit (roundCorner y i)
      rw [roundCorner_fits y i b hb, hb]
    rw [he]
    exact hall _
  | succ n ih =>
    intro y hy hn
    by_cases h : (freeCoords y).card ≤ n
    · exact ih y hy h
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (freeCoords y).card)
    let p : Bool → Fin d → ℝ := fun b => Function.update y i (bit b)
    have hp : ∀ b, p b ∈ K := by
      intro b
      apply ih
      · intro j
        by_cases hj : j = i
        · subst j
          simp only [p, Function.update_self]
          cases b <;> norm_num [bit]
        · simpa [p, Function.update_of_ne hj] using hy j
      · have hs : freeCoords (p b) ⊂ freeCoords y := by
          constructor
          · apply free_subset_of_agree
            intro j hj
            have hji : j ≠ i := by
              intro he
              exact hj (he.symm ▸ hi)
            simp [p, hji]
          · intro h'
            have hb : p b i = bit b := by simp [p]
            exact not_free_of_fixed hb (h' hi)
        have := Finset.card_lt_card hs
        omega
    have h₁ := (hy i).1
    have h₂ := (hy i).2
    have hm := hconv (hp false) (hp true)
      (show 0 ≤ 1 / 2 - y i by linarith)
      (show 0 ≤ y i + 1 / 2 by linarith)
      (show 1 / 2 - y i + (y i + 1 / 2) = 1 by ring)
    have he : (1 / 2 - y i) • p false + (y i + 1 / 2) • p true = y := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [p, bit]
        <;> ring
      · simp [p, hj]
        <;> ring
    rwa [he] at hm

private lemma strict_faceHit {d : ℕ} {K : Set (Fin d → ℝ)}
    (hsub : K ⊆ centeredCube d) (hconv : Convex ℝ K)
    (hne : K ≠ centeredCube d) : faceHitNumber K < 2 ^ d := by
  obtain ⟨u, hu⟩ := missing_corner_of_proper hsub hconv hne
  let T := (Finset.univ : Finset (Fin d → Bool)).erase u
  have hT : faceHitNumber K ≤ T.card := by
    apply faceHit_le
    intro x hx
    by_cases hru : roundCorner x = u
    · have hf : (freeCoords x).Nonempty := by
        by_contra hn
        have he : x = centeredCorner (roundCorner x) := by
          funext i
          obtain ⟨b, hb⟩ := fixed_of_not_free (hsub hx)
            (show i ∉ freeCoords x from fun hi => hn ⟨i, hi⟩)
          change x i = bit (roundCorner x i)
          rw [roundCorner_fits x i b hb, hb]
        rw [he, hru] at hx
        exact hu hx
      obtain ⟨i, hi⟩ := hf
      let v := Function.update (roundCorner x) i (!u i)
      have hv : v ≠ u := by
        intro he
        have := congrFun he i
        simp [v] at this
      refine ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, ?_⟩
      intro j b hb
      have hji : j ≠ i := by
        intro he
        subst j
        exact not_free_of_fixed hb hi
      simpa [v, hji] using roundCorner_fits x j b hb
    · exact ⟨roundCorner x, Finset.mem_erase.mpr ⟨hru, Finset.mem_univ _⟩,
        roundCorner_fits x⟩
  have hlt : T.card < (Finset.univ : Finset (Fin d → Bool)).card :=
    Finset.card_erase_lt_of_mem (Finset.mem_univ u)
  simpa using lt_of_le_of_lt hT hlt

private def Supported {d : ℕ} (B : Finset (Fin d)) (x : Fin d → ℝ) : Prop :=
  ∀ i ∉ B, x i = 0

private def Good {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (B : Finset (Fin d)) : Prop :=
  ∀ x, Supported B x → A x = 0 → x = 0

private lemma sum_columns {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (x : Fin d → ℝ) :
    A x = ∑ i, x i • linCol A i := by
  have he : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    A x = A (∑ i, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := congrArg A he
    _ = _ := by simp [map_sum, linCol]

private lemma supported_sum {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {B : Finset (Fin d)} {x : Fin d → ℝ} (hx : Supported B x) :
    A x = ∑ i ∈ B, x i • linCol A i := by
  rw [sum_columns]
  symm
  apply Finset.sum_subset (Finset.subset_univ B)
  intro i _ hi
  simp [hx i hi]

private lemma maximal_good_surj {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hA : Function.Surjective A)
    {S : Finset (Fin d)} (hS : Good A S) :
    ∃ B : Finset (Fin d), S ⊆ B ∧ Good A B ∧
      ∀ y, ∃ x, Supported B x ∧ A x = y := by
  let C := Finset.univ.filter fun B : Finset (Fin d) => S ⊆ B ∧ Good A B
  have hC : C.Nonempty :=
    ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, hS⟩⟩
  obtain ⟨B, hB, hmax⟩ := C.exists_max_image Finset.card hC
  obtain ⟨hSB, hg⟩ := (Finset.mem_filter.mp hB).2
  refine ⟨B, hSB, hg, ?_⟩
  have hcol : ∀ i : Fin d, ∃ x, Supported B x ∧ A x = linCol A i := by
    intro i
    let e : Fin d → ℝ := Pi.single i 1
    by_cases hi : i ∈ B
    · refine ⟨e, ?_, rfl⟩
      intro j hj
      have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
      simp [e, Pi.single_apply, hji, Ne.symm hji]
    · have hn : ¬ Good A (insert i B) := by
        intro h
        have hm := hmax (insert i B) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hSB.trans (Finset.subset_insert _ _), h⟩)
        rw [Finset.card_insert_of_notMem hi] at hm
        omega
      unfold Good at hn
      push_neg at hn
      obtain ⟨w, hw, haw, hw0⟩ := hn
      have hwi : w i ≠ 0 := by
        intro h
        apply hw0
        apply hg w _ haw
        intro j hj
        by_cases hji : j = i
        · exact hji.symm ▸ h
        · exact hw j (by simp [hji, hj])
      refine ⟨e - (w i)⁻¹ • w, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          simp [e, hwi]
        · have hwj := hw j (by simp [hji, hj])
          simp [e, Pi.single_apply, hji, Ne.symm hji, hwj]
      · simp [map_sub, map_smul, haw, e, linCol]
  choose w hw haw using hcol
  intro y
  obtain ⟨x, rfl⟩ := hA y
  refine ⟨∑ i, x i • w i, ?_, ?_⟩
  · intro j hj
    simp [Finset.sum_apply, hw _ j hj]
  · rw [sum_columns A x, map_sum]
    simp only [map_smul, haw]

private def extendCoords {d : ℕ} (B : Finset (Fin d)) :
    (B → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun t i := if h : i ∈ B then t ⟨i, h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ B <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : i ∈ B <;> simp [h]

private lemma extend_supported {d : ℕ} (B : Finset (Fin d)) (t : B → ℝ) :
    Supported B (extendCoords B t) := by
  intro i hi
  simp [extendCoords, hi]

private lemma extend_restrict {d : ℕ} {B : Finset (Fin d)}
    {x : Fin d → ℝ} (hx : Supported B x) :
    extendCoords B (fun i : B => x i.1) = x := by
  funext i
  by_cases hi : i ∈ B
  · simp [extendCoords, hi]
  · simp [extendCoords, hi, hx i hi]

private lemma good_basis {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {B : Finset (Fin d)} (hg : Good A B)
    (hs : ∀ y, ∃ x, Supported B x ∧ A x = y) :
    IsColumnBasis A B ∧
      ∃ e : (B → ℝ) ≃ₗ[ℝ] (Fin r → ℝ), ∀ t, e t = A (extendCoords B t) := by
  let L := A.comp (extendCoords B)
  have hinj : Function.Injective L := by
    intro x y h
    have hzero : extendCoords B (x - y) = 0 := by
      apply hg _ (extend_supported B _)
      change L (x - y) = 0
      rw [map_sub, h, sub_self]
    funext i
    have hi := congrFun hzero i.1
    simpa [extendCoords, i.property, sub_eq_zero] using hi
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hs y
    refine ⟨fun i => x i.1, ?_⟩
    change A (extendCoords B (fun i : B => x i.1)) = y
    rw [extend_restrict hx, hxy]
  let e := LinearEquiv.ofBijective L ⟨hinj, hsurj⟩
  have he : ∀ t, e t = A (extendCoords B t) := fun _ => rfl
  refine ⟨⟨?_, ?_⟩, e, he⟩
  · simpa using e.finrank_eq
  · have hb : (fun i : B => linCol A i.1) =
        ⇑((Pi.basisFun ℝ B).map e) := by
      funext i
      rw [Module.Basis.map_apply, Pi.basisFun_apply, he]
      unfold linCol
      congr 1
      funext j
      by_cases hji : j = i.1
      · subst j
        simp [extendCoords, i.property]
      · by_cases hj : j ∈ B
        · have hsub : (⟨j, hj⟩ : B) ≠ i := fun h => hji (congrArg Subtype.val h)
          simp [extendCoords, hj, Pi.single_apply, hji, Ne.symm hji,
            hsub, Ne.symm hsub]
        · simp [extendCoords, hj, Pi.single_apply, hji, Ne.symm hji]
    rw [hb]
    exact ((Pi.basisFun ℝ B).map e).linearIndependent

private lemma doubled_mem {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)}
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hd : ScaledBasisBoxContained A Y c 2)
    {B : Finset (Fin d)} (hb : IsColumnBasis A B)
    {x : Fin d → ℝ} (hx : Supported B x)
    (hsmall : ∀ i ∈ B, |x i| ≤ 1) :
    c + A x ∈ Y := by
  have hm : A ((1 / 2 : ℝ) • x) ∈ basisBox A B := by
    have hs : Supported B ((1 / 2 : ℝ) • x) := by
      intro i hi
      simp [hx i hi]
    refine ⟨(1 / 2 : ℝ) • x, ?_, supported_sum A hs⟩
    intro i hi
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hsmall i hi]
  have h := hd B hb _ hm
  rw [map_smul, smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul] at h
  exact h

private lemma doubled_interior {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)}
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hd : ScaledBasisBoxContained A Y c 2)
    {B : Finset (Fin d)} (hb : IsColumnBasis A B)
    (e : (B → ℝ) ≃ₗ[ℝ] (Fin r → ℝ))
    (he : ∀ t, e t = A (extendCoords B t))
    {x : Fin d → ℝ} (hx : Supported B x)
    (hsmall : ∀ i ∈ B, |x i| < 1) :
    c + A x ∈ interior Y := by
  let f : (Fin r → ℝ) → Fin d → ℝ :=
    fun y => extendCoords B (e.symm (y - c))
  have hf : Continuous f :=
    (extendCoords B).continuous_of_finiteDimensional.comp
      (e.symm.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const))
  have heq : f (c + A x) = x := by
    have hrep : A x = e (fun i : B => x i.1) := by
      rw [he, extend_restrict hx]
    simp only [f, add_sub_cancel_left, hrep, e.symm_apply_apply, extend_restrict hx]
  have hsmall' : ∀ᶠ y in 𝓝 (c + A x), ∀ i : B, |f y i.1| < 1 := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun y => |f y i.1|) :=
      ((continuous_apply i.1).comp hf).abs
    have hc' : ContinuousAt (fun y => |f y i.1|) (c + A x) := hc.continuousAt
    have hi : |f (c + A x) i.1| < 1 := by
      rw [heq]
      exact hsmall i.1 i.2
    exact hc'.eventually (gt_mem_nhds hi)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hsmall'] with y hy
  have hm := doubled_mem hd hb (extend_supported B (e.symm (y - c)))
    (fun i hi => (hy ⟨i, hi⟩).le)
  rw [← he, e.apply_symm_apply, add_sub_cancel] at hm
  exact hm

private lemma center_interior {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hA : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hd : ScaledBasisBoxContained A Y c 2) : c ∈ interior Y := by
  have hg : Good A ∅ := by
    intro x hx _
    funext i
    exact hx i (Finset.notMem_empty i)
  obtain ⟨B, _, hgB, hs⟩ := maximal_good_surj A hA hg
  obtain ⟨hb, e, he⟩ := good_basis A hgB hs
  have h := doubled_interior hd hb e he
    (x := 0) (fun _ _ => rfl) (fun _ _ => by simp)
  simpa using h

private lemma carrier_full {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hA : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hc : c ∈ A '' interior (centeredCube d))
    (hd : ScaledBasisBoxContained A Y c 2) :
    (interior (carrierBody A Y)).Nonempty := by
  obtain ⟨z, hz, haz⟩ := hc
  exact ⟨z, carrier_interior hz (haz.symm ▸ center_interior hA hd)⟩

private lemma first_exit {d : ℕ} {p y : Fin d → ℝ}
    (hp : p ∈ centeredCube d)
    (hy : ∀ i ∉ freeCoords p, y i = p i)
    (hbad : ∃ i ∈ freeCoords p, ¬ (-(1 / 2 : ℝ) < y i ∧ y i < 1 / 2)) :
    ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 - t) • p + t • y ∈ centeredCube d ∧
      freeCoords ((1 - t) • p + t • y) ⊂ freeCoords p := by
  let f : ℝ → Fin d → ℝ := fun t => (1 - t) • p + t • y
  have hf : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' centeredCube d
  have hs : IsCompact S :=
    isCompact_Icc.inter_right
      ((box_compact (d := d) (1 / 2)).isClosed.preimage hf)
  have hs0 : (0 : ℝ) ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change f 0 ∈ centeredCube d
    simpa [f] using hp
  obtain ⟨t, ht, hmax⟩ := hs.exists_isMaxOn ⟨0, hs0⟩ continuous_id.continuousOn
  have hag : ∀ s : ℝ, ∀ i ∉ freeCoords p, f s i = p i := by
    intro s i hi
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy i hi]
    ring
  refine ⟨t, ht.1, ht.2, free_subset_of_agree (hag t), ?_⟩
  intro hsub
  have hlt : t < 1 := by
    apply lt_of_le_of_ne ht.1.2
    intro he
    subst t
    obtain ⟨i, hi, hbad⟩ := hbad
    have hi' : i ∈ freeCoords (f 1) := hsub hi
    apply hbad
    simpa [f, freeCoords] using hi'
  have hev : ∀ᶠ s in 𝓝 t, ∀ i, f s i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i ∈ freeCoords p
    · have hi' : i ∈ freeCoords (f t) := hsub hi
      have hh := (Finset.mem_filter.mp hi').2
      have hc := (continuous_apply i).comp hf
      filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds hh.1 hh.2)] with s hs'
      exact ⟨hs'.1.le, hs'.2.le⟩
    · exact Filter.Eventually.of_forall fun s => by rw [hag s i hi]; exact hp i
  have hev' : ∀ᶠ s in 𝓝[>] t, s < 1 ∧ f s ∈ centeredCube d :=
    ((gt_mem_nhds hlt : ∀ᶠ s in 𝓝 t, s < 1).and hev).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s, ⟨hs1, hsc⟩, hts⟩ :=
    (hev'.and (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] t, t < s)).exists
  have hs' : s ∈ S := ⟨⟨ht.1.1.trans hts.le, hs1.le⟩, hsc⟩
  exact hts.not_ge (hmax hs')

private lemma minimal_point {d r : ℕ}
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {Y : Set (Fin r → ℝ)} (hY : Convex ℝ Y)
    {x : Fin d → ℝ} (hx : x ∈ carrierBody A Y) :
    ∃ p ∈ carrierBody A Y, (∀ i ∉ freeCoords x, p i = x i) ∧
      ∀ y : Fin d → ℝ, (∀ i ∉ freeCoords p, y i = p i) → A y ∈ Y →
        ∀ i ∈ freeCoords p, -(1 / 2 : ℝ) < y i ∧ y i < 1 / 2 := by
  let P : ℕ → Prop := fun n =>
    ∃ p ∈ carrierBody A Y, (∀ i ∉ freeCoords x, p i = x i) ∧
      (freeCoords p).card = n
  have he : ∃ n, P n := ⟨_, x, hx, fun _ _ => rfl, rfl⟩
  obtain ⟨p, hp, hag, hcard⟩ := Nat.find_spec he
  refine ⟨p, hp, hag, ?_⟩
  intro y hy hay i hi
  by_contra hbad
  obtain ⟨t, ht, hq, hlt⟩ := first_exit hp.1 hy ⟨i, hi, hbad⟩
  have hq' : (1 - t) • p + t • y ∈ carrierBody A Y := by
    refine ⟨hq, ?_⟩
    change A ((1 - t) • p + t • y) ∈ Y
    rw [map_add, map_smul, map_smul]
    exact hY hp.2 hay (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hqag : ∀ j ∉ freeCoords x, ((1 - t) • p + t • y) j = x j := by
    intro j hj
    have hjp : j ∉ freeCoords p := fun h => hj (free_subset_of_agree hag h)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy j hjp, hag j hj]
    ring
  have hmin := Nat.find_min' he
    (show P (freeCoords ((1 - t) • p + t • y)).card from
      ⟨_, hq', hqag, rfl⟩)
  have := Finset.card_lt_card hlt
  omega

private lemma minimal_good {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)}
    {Y : Set (Fin r → ℝ)} {p : Fin d → ℝ} (hp : A p ∈ Y)
    (hmin : ∀ y : Fin d → ℝ, (∀ i ∉ freeCoords p, y i = p i) → A y ∈ Y →
      ∀ i ∈ freeCoords p, -(1 / 2 : ℝ) < y i ∧ y i < 1 / 2) :
    Good A (freeCoords p) := by
  intro w hw haw
  funext i
  by_cases hi : i ∈ freeCoords p
  · by_contra hwi
    change w i ≠ 0 at hwi
    let t := (1 - p i) / w i
    have hag : ∀ j ∉ freeCoords p, (p + t • w) j = p j := by
      intro j hj
      simp [hw j hj]
    have ha : A (p + t • w) ∈ Y := by
      simpa [map_add, map_smul, haw] using hp
    have hh := (hmin _ hag ha i hi).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t, div_mul_cancel₀ _ hwi] at hh
    linarith
  · exact hw i hi

private lemma rounded_displacement {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hA : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hd : ScaledBasisBoxContained A Y c 2)
    {x : Fin d → ℝ} (hx : x ∈ carrierBody A Y) :
    ∃ p ∈ carrierBody A Y, (∀ i ∉ freeCoords x, p i = x i) ∧
      ∀ v, Fits p v → c + (A x - A (centeredCorner v)) ∈ interior Y := by
  have hx' : x ∈ carrierBody A {A x} := ⟨hx.1, rfl⟩
  obtain ⟨p, hp, hag, hmin⟩ := minimal_point A (convex_singleton (A x)) hx'
  have hap : A p = A x := hp.2
  have hg := minimal_good (A := A) (Y := {A x}) (p := p) hp.2 hmin
  obtain ⟨B, hs, hgB, hsurj⟩ := maximal_good_surj A hA hg
  obtain ⟨hb, e, he⟩ := good_basis A hgB hsurj
  refine ⟨p, ⟨hp.1, ?_⟩, hag, ?_⟩
  · change A p ∈ Y
    rw [hap]
    exact hx.2
  intro v hv
  have hfix : ∀ i ∉ freeCoords p, p i = centeredCorner v i := by
    intro i hi
    obtain ⟨b, hb'⟩ := fixed_of_not_free hp.1 hi
    change p i = bit (v i)
    rw [hv i b hb', hb']
  have hsup : Supported B (p - centeredCorner v) := by
    intro i hi
    simp [hfix i (fun h => hi (hs h))]
  have hsmall : ∀ i ∈ B, |(p - centeredCorner v) i| < 1 := by
    intro i _
    by_cases hi : i ∈ freeCoords p
    · have hh := (Finset.mem_filter.mp hi).2
      change |p i - bit (v i)| < 1
      rw [abs_lt]
      cases v i <;> norm_num [bit] <;> constructor <;> linarith
    · simp [hfix i hi]
  rw [← hap, ← map_sub]
  exact doubled_interior hd hb e he hsup hsmall

private lemma upper_from_hits {d r : ℕ}
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hA : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hY : Convex ℝ Y)
    {c : Fin r → ℝ} (hc : c ∈ A '' interior (centeredCube d))
    (hd : ScaledBasisBoxContained A Y c 2)
    (hK : IsConvexBody (carrierBody A Y))
    (hint : (interior (carrierBody A Y)).Nonempty) :
    illuminationNumber (carrierBody A Y) ≤ faceHitNumber (carrierBody A Y) := by
  obtain ⟨z, hz, haz⟩ := hc
  obtain ⟨T, hcard, hT⟩ := exists_hitting_set (carrierBody A Y) (fun _ h => h.1)
  let w := fun v : Fin d → Bool => z - centeredCorner v
  have hne : T.Nonempty := by
    obtain ⟨x, hx⟩ := hK.2.2
    obtain ⟨v, hv, _⟩ := hT x hx
    exact ⟨v, hv⟩
  apply le_trans _ (Finset.card_image_le.trans hcard : (T.image w).card ≤ _)
  apply illuminationNumber_le_of_illuminates_body _ (hne.image w)
  intro x hx
  rw [intrinsicFrontier_eq_sdiff hK.isClosed] at hx
  obtain ⟨p, hp, hag, hdisp⟩ := rounded_displacement hA hd hx.1
  obtain ⟨v, hv, hfit⟩ := hT p hp
  have hfx := fits_of_agree hag hfit
  refine ⟨w v, Finset.mem_image_of_mem _ hv, ?_⟩
  have hl : ∀ i, x i = -(1 / 2 : ℝ) → 0 < w v i := by
    intro i hi
    have he := hfx i false hi
    have hh := (strict_of_mem_cube_interior hz i).1
    simp [w, centeredCorner, he]
    <;> linarith
  have hu : ∀ i, x i = 1 / 2 → w v i < 0 := by
    intro i hi
    have he := hfx i true hi
    have hh := (strict_of_mem_cube_interior hz i).2
    simp [w, centeredCorner, he]
    <;> linarith
  have hs := exists_positive_step (a := 1 / 2) (x := x) (v := w v) hx.1.1 hl hu
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := gt_mem_nhds zero_lt_one
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
    hpos.and (hlt.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, htx, ht0, ht1⟩ := (hs.and ht).exists
  refine ⟨t, ht0, ?_⟩
  rw [intrinsicInterior_eq_interior_of_top (full_span hint).1]
  apply carrier_interior htx
  rw [map_add, map_smul]
  apply convex_step_interior hY hx.1.2 _ ht0 ht1
  have he : A x + A (w v) = c + (A x - A (centeredCorner v)) := by
    unfold w
    rw [map_sub, haz]
    abel
  rw [he]
  exact hdisp v hfit

/-- **Theorem 1.7 (exact count under doubling, §9):** Under `ScaledBasisBoxContained A Y c 2`,
`I(K) = τ(K)`, and in particular `K ≠ centeredCube d → I(K) < 2^d`. -/
theorem theorem_1_7_exact_proof {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hdouble : ScaledBasisBoxContained A Y c 2) :
    illuminationNumber (carrierBody A Y) = faceHitNumber (carrierBody A Y) ∧
    (carrierBody A Y ≠ centeredCube d → illuminationNumber (carrierBody A Y) < 2 ^ d) := by
  have hint := carrier_full hSurj hc hdouble
  have hK := carrier_body hYcomp hYconv hint
  have hsub : carrierBody A Y ⊆ centeredCube d := fun _ h => h.1
  have heq := le_antisymm (upper_from_hits hSurj hYconv hc hdouble hK hint)
    (lower_by_signs hK hsub hint (hr.trans hrd))
  refine ⟨heq, ?_⟩
  intro hne
  rw [heq]
  exact strict_faceHit hsub hK.1 hne

private def pairMap {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r)) :
    (Fin (2 * r) → ℝ) →ₗ[ℝ] (Fin r → ℝ) where
  toFun x j := x (e (j, false)) + x (e (j, true))
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma pairMap_apply {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r))
    (x : Fin (2 * r) → ℝ) (j : Fin r) :
    pairMap e x j = x (e (j, false)) + x (e (j, true)) := rfl

private def pack {r : ℕ} {α : Type*} (e : Fin r × Bool ≃ Fin (2 * r))
    (f : Fin r → Bool → α) : Fin (2 * r) → α :=
  fun i => f (e.symm i).1 (e.symm i).2

private lemma pack_apply {r : ℕ} {α : Type*} (e : Fin r × Bool ≃ Fin (2 * r))
    (f : Fin r → Bool → α) (j : Fin r) (b : Bool) :
    pack e f (e (j, b)) = f j b := by
  simp [pack]

private lemma pair_surjective {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r)) :
    Function.Surjective (pairMap e) := by
  intro y
  refine ⟨pack e (fun j b => if b then 0 else y j), ?_⟩
  funext j
  simp [pairMap, pack_apply]

private lemma pair_column {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r))
    (j : Fin r) (b : Bool) :
    linCol (pairMap e) (e (j, b)) = Pi.single j 1 := by
  funext k
  by_cases h : j = k
  · subst k
    cases b <;> simp [linCol, pairMap, Pi.single_apply]
  · cases b <;> simp [linCol, pairMap, Pi.single_apply, h, Ne.symm h]

private lemma pair_scaled {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r))
    {lam : ℝ} (h1 : 1 ≤ lam) :
    ScaledBasisBoxContained (pairMap e) (box (lam / 2)) 0 lam := by
  intro B hB z hz
  obtain ⟨t, ht, rfl⟩ := hz
  intro j
  let i₀ := e (j, false)
  let i₁ := e (j, true)
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hn : ¬ (i₀ ∈ B ∧ i₁ ∈ B) := by
    rintro ⟨h₀, h₁⟩
    have he : linCol (pairMap e) i₀ = linCol (pairMap e) i₁ := by
      rw [show i₀ = e (j, false) from rfl, show i₁ = e (j, true) from rfl,
        pair_column, pair_column]
    have he' : (⟨i₀, h₀⟩ : B) = ⟨i₁, h₁⟩ := hB.2.injective he
    exact hne (congrArg Subtype.val he')
  have hsum :
      (∑ i ∈ B, t i • linCol (pairMap e) i) j =
        (if i₀ ∈ B then t i₀ else 0) + (if i₁ ∈ B then t i₁ else 0) := by
    let w : Fin (2 * r) → ℝ := fun i => if i ∈ B then t i else 0
    have hw : Supported B w := by
      intro i hi
      simp [w, hi]
    have heq : (∑ i ∈ B, t i • linCol (pairMap e) i) = pairMap e w := by
      rw [supported_sum (pairMap e) hw]
      apply Finset.sum_congr rfl
      intro i hi
      simp [w, hi]
    exact congrFun heq j
  have hsmall : |(∑ i ∈ B, t i • linCol (pairMap e) i) j| ≤ 1 / 2 := by
    rw [hsum]
    by_cases h₀ : i₀ ∈ B
    · have h₁ : i₁ ∉ B := fun h => hn ⟨h₀, h⟩
      simpa [h₀, h₁] using ht i₀ h₀
    · by_cases h₁ : i₁ ∈ B
      · simpa [h₀, h₁] using ht i₁ h₁
      · norm_num [h₀, h₁]
  simp only [zero_add, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
  rw [← abs_le]
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ lam)]
  exact (mul_le_mul_of_nonneg_left hsmall (by linarith : 0 ≤ lam)).trans
    (by ring_nf; exact le_rfl)

private def pairWord {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r))
    (v : Fin r → Bool) : Fin (2 * r) → Bool :=
  pack e (fun j b => if b then !v j else v j)

private lemma pair_word_injective {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r)) :
    Function.Injective (pairWord e) := by
  intro u v h
  funext j
  have := congrFun h (e (j, false))
  simpa [pairWord, pack_apply] using this

private lemma pair_face_number {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r))
    {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) :
    faceHitNumber (carrierBody (pairMap e) (box (lam / 2))) = 2 ^ r := by
  let K := carrierBody (pairMap e) (box (lam / 2))
  let R := Finset.univ.image (pairWord e)
  have hcard : R.card = 2 ^ r := by
    rw [show R = Finset.univ.image (pairWord e) from rfl,
      Finset.card_image_of_injective _ (pair_word_injective e)]
    simp
  have hR : ∀ v ∈ R, centeredCorner v ∈ K := by
    intro v hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
    refine ⟨corner_mem _, ?_⟩
    intro j
    change (pairMap e (centeredCorner (pairWord e u))) j ∈ Set.Icc _ _
    cases h : u j <;>
      simp [pairMap_apply, centeredCorner, pairWord, pack_apply, h] <;>
      linarith
  rw [← hcard]
  refine le_antisymm (faceHit_le R ?_)
    (retained_le_faceHit (K := K) (fun _ h => h.1) R hR)
  intro x hx
  let v : Fin r → Bool := fun j =>
    if x (e (j, false)) = 1 / 2 then true
    else if x (e (j, false)) = -(1 / 2 : ℝ) then false
    else decide (x (e (j, true)) = -(1 / 2 : ℝ))
  refine ⟨pairWord e v, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  intro i b hb
  obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective i
  have hy : x (e (j, false)) + x (e (j, true)) ∈
      Set.Icc (-(lam / 2)) (lam / 2) := hx.2 j
  simp only [pairWord, pack_apply]
  cases a
  · cases b <;> norm_num [v, bit] at hb ⊢ <;> simp [hb] <;> norm_num
  · cases b
    · change x (e (j, true)) = -(1 / 2 : ℝ) at hb
      have hne : x (e (j, false)) ≠ -(1 / 2 : ℝ) := by
        intro he
        linarith [hy.1]
      have hvj : v j = true := by
        unfold v
        rw [if_neg hne, hb]
        simp
      simp [hvj]
    · change x (e (j, true)) = 1 / 2 at hb
      have hne : x (e (j, false)) ≠ 1 / 2 := by
        intro he
        linarith [hy.2]
      norm_num [v, hb, hne]

private def hexLight (k : Fin 3) (b : Bool) : ℝ :=
  if k = 0 then (if b then 1 else -2)
  else if k = 1 then (if b then -2 else 1)
  else 1

private lemma hex_light_exists {x y lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2)
    (hx : x ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hy : y ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hs : x + y ∈ Set.Icc (-(lam / 2)) (lam / 2)) :
    ∃ k : Fin 3,
      (x = -(1 / 2 : ℝ) → 0 < hexLight k false) ∧
      (x = 1 / 2 → hexLight k false < 0) ∧
      (y = -(1 / 2 : ℝ) → 0 < hexLight k true) ∧
      (y = 1 / 2 → hexLight k true < 0) ∧
      (x + y = -(lam / 2) → 0 < hexLight k false + hexLight k true) ∧
      (x + y = lam / 2 → hexLight k false + hexLight k true < 0) := by
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hy
  obtain ⟨hsl, hsu⟩ := hs
  by_cases hx' : x = 1 / 2
  · refine ⟨0, ?_⟩
    norm_num [hexLight]
    <;> grind
  by_cases hy' : y = 1 / 2
  · refine ⟨1, ?_⟩
    norm_num [hexLight]
    <;> grind
  by_cases hs' : x + y = lam / 2
  · refine ⟨0, ?_⟩
    norm_num [hexLight]
    <;> grind
  · refine ⟨2, ?_⟩
    norm_num [hexLight]
    <;> grind

private lemma hex_upper {r : ℕ} (e : Fin r × Bool ≃ Fin (2 * r))
    {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2)
    (hK : IsConvexBody (carrierBody (pairMap e) (box (lam / 2))))
    (hint : (interior (carrierBody (pairMap e) (box (lam / 2)))).Nonempty) :
    illuminationNumber (carrierBody (pairMap e) (box (lam / 2))) ≤ 3 ^ r := by
  let W : (Fin r → Fin 3) → Fin (2 * r) → ℝ :=
    fun k => pack e (fun j => hexLight (k j))
  let V := Finset.univ.image W
  have hcard : V.card ≤ 3 ^ r := by
    simpa using (Finset.card_image_le (f := W)
      (s := (Finset.univ : Finset (Fin r → Fin 3))))
  apply le_trans _ hcard
  apply illuminationNumber_le_of_illuminates_body _ (Finset.univ_nonempty.image W)
  intro x hx
  rw [intrinsicFrontier_eq_sdiff hK.isClosed] at hx
  have hchoice := fun j : Fin r =>
    hex_light_exists h1 h2 (hx.1.1 (e (j, false))) (hx.1.1 (e (j, true)))
      (hx.1.2 j)
  choose k hk using hchoice
  refine ⟨W k, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  have hl : ∀ i, x i = -(1 / 2 : ℝ) → 0 < W k i := by
    intro i
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective i
    simp only [W, pack_apply]
    cases b
    · exact (hk j).1
    · exact (hk j).2.2.1
  have hu : ∀ i, x i = 1 / 2 → W k i < 0 := by
    intro i
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective i
    simp only [W, pack_apply]
    cases b
    · exact (hk j).2.1
    · exact (hk j).2.2.2.1
  have hsl : ∀ j, pairMap e x j = -(lam / 2) → 0 < pairMap e (W k) j := by
    intro j
    simp only [pairMap_apply, W, pack_apply]
    exact (hk j).2.2.2.2.1
  have hsu : ∀ j, pairMap e x j = lam / 2 → pairMap e (W k) j < 0 := by
    intro j
    simp only [pairMap_apply, W, pack_apply]
    exact (hk j).2.2.2.2.2
  have hstep₁ := exists_positive_step (a := 1 / 2) hx.1.1 hl hu
  have hstep₂ := exists_positive_step (a := lam / 2) (x := pairMap e x)
    (v := pairMap e (W k)) hx.1.2 hsl hsu
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ :=
    ((hstep₁.and hstep₂).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t)).exists
  refine ⟨t, ht, ?_⟩
  rw [intrinsicInterior_eq_interior_of_top (full_span hint).1]
  apply carrier_interior ht₁
  rw [map_add, map_smul]
  exact ht₂

private def hexPoint (lam : ℝ) (k : Fin 3) (b : Bool) : ℝ :=
  if k = 0 then (if b then -(1 / 2) else 1 / 2)
  else if k = 1 then (if b then 1 / 2 else (lam - 1) / 2)
  else (if b then -((lam - 1) / 2) else -(1 / 2))

private lemma hex_point_mem {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2)
    (k : Fin 3) :
    (∀ b, hexPoint lam k b ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ∧
      hexPoint lam k false + hexPoint lam k true ∈
        Set.Icc (-(lam / 2)) (lam / 2) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl <;> constructor
  all_goals
    first
    | intro b; cases b <;> constructor <;> norm_num [hexPoint] <;> linarith
    | constructor <;> norm_num [hexPoint] <;> linarith

private lemma antipodal_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x y : E} (h : AreAntipodal K x y) :
    AreAntipodal K y x := by
  obtain ⟨hx, hy, l, hl, hlt⟩ := h
  refine ⟨hy, hx, -l, ?_, ?_⟩
  · intro z hz
    exact ⟨neg_le_neg (hl z hz).2, neg_le_neg (hl z hz).1⟩
  · exact neg_lt_neg hlt

private lemma antipodal_of_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (l : E →ₗ[ℝ] ℝ) {a : ℝ} (ha : 0 < a)
    (hl : ∀ z ∈ K, l z ∈ Set.Icc (-a) a)
    (hxy : (l x = -a ∧ l y = a) ∨ (l x = a ∧ l y = -a)) :
    AreAntipodal K x y := by
  rcases hxy with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
  · refine ⟨hx, hy, l, ?_, ?_⟩
    · intro z hz
      rw [hx', hy']
      exact hl z hz
    · rw [hx', hy']
      linarith
  · apply antipodal_reverse
    refine ⟨hy, hx, l, ?_, ?_⟩
    · intro z hz
      rw [hx', hy']
      exact hl z hz
    · rw [hx', hy']
      linarith

private def coordinate {d : ℕ} (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma antipodal_of_opposite {d : ℕ} {K : Set (Fin d → ℝ)}
    (hsub : K ⊆ centeredCube d) {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (i : Fin d)
    (hxy : (x i = -(1 / 2 : ℝ) ∧ y i = 1 / 2) ∨
      (x i = 1 / 2 ∧ y i = -(1 / 2 : ℝ))) :
    AreAntipodal K x y :=
  antipodal_of_bounds hx hy (coordinate i) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun z hz => hsub hz i) hxy

private lemma antipodal_family_lower {d : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (Fin d → ℝ)} (hK : IsConvexBody K) (hd : 1 ≤ affineDim K)
    (p : ι → Fin d → ℝ)
    (ha : ∀ i j, i ≠ j → AreAntipodal K (p i) (p j)) :
    Fintype.card ι ≤ illuminationNumber K := by
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hne
    obtain ⟨_, _, l, _, hlt⟩ := ha i j hne
    rw [he] at hlt
    exact lt_irrefl _ hlt
  have h := card_le_illuminationNumber_of_pairwise_antipodal hK hd
    (Finset.univ.image p) (by
      intro x hx y hy hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact ha i j (fun h => hne (congrArg p h)))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ] at h
  exact h

private lemma hex_lower {r : ℕ} (hr : 1 ≤ r)
    (e : Fin r × Bool ≃ Fin (2 * r))
    {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2)
    (hK : IsConvexBody (carrierBody (pairMap e) (box (lam / 2))))
    (hint : (interior (carrierBody (pairMap e) (box (lam / 2)))).Nonempty) :
    3 ^ r ≤ illuminationNumber (carrierBody (pairMap e) (box (lam / 2))) := by
  let K := carrierBody (pairMap e) (box (lam / 2))
  let p : (Fin r → Fin 3) → Fin (2 * r) → ℝ :=
    fun k => pack e (fun j => hexPoint lam (k j))
  have hp : ∀ k, p k ∈ K := by
    intro k
    constructor
    · intro i
      obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective i
      simpa only [p, pack_apply] using (hex_point_mem h1 h2 (k j)).1 b
    · intro j
      change pairMap e (p k) j ∈ Set.Icc _ _
      simpa only [p, pairMap_apply, pack_apply] using (hex_point_mem h1 h2 (k j)).2
  have hd : 1 ≤ affineDim K := by
    rw [(full_span hint).2]
    omega
  have ha : ∀ u v : Fin r → Fin 3, u ≠ v → AreAntipodal K (p u) (p v) := by
    intro u v huv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp huv
    have hu : u j = 0 ∨ u j = 1 ∨ u j = 2 := by omega
    have hv : v j = 0 ∨ v j = 1 ∨ v j = 2 := by omega
    have hsub : K ⊆ centeredCube (2 * r) := fun _ h => h.1
    have hcoord := fun b => antipodal_of_opposite hsub (hp u) (hp v) (e (j, b))
    let l := (coordinate j).comp (pairMap e)
    have hsum := antipodal_of_bounds (hp u) (hp v) l
      (show 0 < lam / 2 by linarith)
      (fun z hz => show l z ∈ Set.Icc (-(lam / 2)) (lam / 2) from hz.2 j)
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
    · exact (hj (hu.trans hv.symm)).elim
    · apply hcoord true
      norm_num [p, pack_apply, hexPoint, hu, hv]
    · apply hcoord false
      norm_num [p, pack_apply, hexPoint, hu, hv]
    · apply hcoord true
      norm_num [p, pack_apply, hexPoint, hu, hv]
    · exact (hj (hu.trans hv.symm)).elim
    · apply hsum
      right
      simp [l, coordinate, pairMap, p, pack_apply, hexPoint, hu, hv]
      <;> constructor <;> ring
    · apply hcoord false
      norm_num [p, pack_apply, hexPoint, hu, hv]
    · apply hsum
      left
      simp [l, coordinate, pairMap, p, pack_apply, hexPoint, hu, hv]
      <;> constructor <;> ring
    · exact (hj (hu.trans hv.symm)).elim
  simpa using antipodal_family_lower hK hd p ha

/-- **Theorem 1.7 (exponential sharpness below factor 2, §9):** For every `1 ≤ λ < 2` and `r ≥ 1`,
there is a centered (`c = 0`) body in dimension `d = 2r` of rank `r` with `λ Z_B ⊆ Y` for all
column bases `B` such that `I(K) = 3^r` and `τ(K) = 2^r`. -/
theorem theorem_1_7_sharp_proof {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam < 2) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (A : (Fin (2 * r) → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ)),
      Function.Surjective A ∧ IsCompact Y ∧ Convex ℝ Y ∧ (interior Y).Nonempty ∧
      (0 : Fin r → ℝ) ∈ A '' interior (centeredCube (2 * r)) ∧
      ScaledBasisBoxContained A Y 0 lam ∧
      illuminationNumber (carrierBody A Y) = 3 ^ r ∧
      faceHitNumber (carrierBody A Y) = 2 ^ r := by
  let e : Fin r × Bool ≃ Fin (2 * r) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have hy : (0 : Fin r → ℝ) ∈ interior (box (lam / 2)) := by
    apply box_interior
    intro i
    simp only [Pi.zero_apply]
    constructor <;> linarith
  have hint : (interior (carrierBody (pairMap e) (box (lam / 2)))).Nonempty := by
    refine ⟨0, carrier_interior (cube_zero_interior _) ?_⟩
    rw [map_zero]
    exact hy
  have hK := carrier_body (box_compact _) (box_convex _) hint
  refine ⟨pairMap e, box (lam / 2), pair_surjective e, box_compact _, box_convex _,
    ⟨0, hy⟩, ⟨0, cube_zero_interior _, map_zero _⟩, pair_scaled e h1, ?_,
    pair_face_number e h1 h2⟩
  exact le_antisymm (hex_upper e h1 h2 hK hint) (hex_lower hr e h1 h2 hK hint)

private lemma low_rank_reduction {d r : ℕ} (hr : 1 ≤ r)
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hA : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hY : Convex ℝ Y)
    {c : Fin r → ℝ} (hd : ScaledBasisBoxContained A Y c 2)
    {x : Fin d → ℝ} (hx : x ∈ carrierBody A Y) :
    ∃ p ∈ carrierBody A Y, (∀ i ∉ freeCoords x, p i = x i) ∧
      (freeCoords p).card < r := by
  obtain ⟨p, hp, hag, hmin⟩ := minimal_point A hY hx
  have hg := minimal_good (A := A) (Y := Y) (p := p) hp.2 hmin
  obtain ⟨B, hs, hgB, hsurj⟩ := maximal_good_surj A hA hg
  obtain ⟨hb, _⟩ := good_basis A hgB hsurj
  refine ⟨p, hp, hag, ?_⟩
  have hle : (freeCoords p).card ≤ r := (Finset.card_le_card hs).trans_eq hb.1
  by_contra h
  have heq : freeCoords p = B :=
    Finset.eq_of_subset_of_card_le hs (by rw [hb.1]; omega)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < B.card by rw [hb.1]; omega)
  obtain ⟨w, hw, haw⟩ := hsurj (c - A p)
  let u : Fin d → ℝ := Pi.single i 1
  have hu : Supported B u := by
    intro j hj
    have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
    simp [u, Pi.single_apply, hji, Ne.symm hji]
  have hsmall : ∀ j ∈ B, |u j| ≤ 1 := by
    intro j _
    by_cases hji : j = i
    · subst j
      simp [u]
    · simp [u, Pi.single_apply, hji, Ne.symm hji]
  have hplus : A (p + w + u) ∈ Y := by
    rw [map_add, map_add, haw, add_sub_cancel]
    exact doubled_mem hd hb hu hsmall
  have hminus : A (p + w + -u) ∈ Y := by
    rw [map_add, map_add, haw, add_sub_cancel]
    apply doubled_mem hd hb
    · intro j hj
      simp [hu j hj]
    · intro j hj
      simpa using hsmall j hj
  have hag₁ : ∀ j ∉ freeCoords p, (p + w + u) j = p j := by
    rw [heq]
    intro j hj
    simp [hw j hj, hu j hj]
  have hag₂ : ∀ j ∉ freeCoords p, (p + w + -u) j = p j := by
    rw [heq]
    intro j hj
    simp [hw j hj, hu j hj]
  have hip : i ∈ freeCoords p := heq.symm ▸ hi
  have h₁ := (hmin _ hag₁ hplus i hip).2
  have h₂ := (hmin _ hag₂ hminus i hip).1
  simp [u] at h₁ h₂
  linarith

private def Separated {α : Type*} (e f : α × α) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

private def Covered {α : Type*} (T : Finset α) (e : α × α) : Prop :=
  e.1 ∈ T ∨ e.2 ∈ T

private lemma separated_symm {α : Type*} {e f : α × α} (h : Separated e f) :
    Separated f e :=
  ⟨Ne.symm h.1, Ne.symm h.2.2.1, Ne.symm h.2.1, Ne.symm h.2.2.2⟩

private lemma common_endpoint {α : Type*} {e f : α × α} (h : ¬ Separated e f) :
    ∃ x, (x = e.1 ∨ x = e.2) ∧ (x = f.1 ∨ x = f.2) := by
  unfold Separated at h
  by_cases h₁ : e.1 = f.1
  · exact ⟨e.1, Or.inl rfl, Or.inl h₁⟩
  by_cases h₂ : e.1 = f.2
  · exact ⟨e.1, Or.inl rfl, Or.inr h₂⟩
  by_cases h₃ : e.2 = f.1
  · exact ⟨e.2, Or.inr rfl, Or.inl h₃⟩
  have h₄ : e.2 = f.2 := by
    by_contra h₄
    exact h ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨e.2, Or.inr rfl, Or.inr h₄⟩

private lemma bool_color_cases (a b c : Bool) (h : a ≠ b) :
    (a = c ∧ b ≠ c) ∨ (a ≠ c ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> simp at h ⊢

set_option maxHeartbeats 800000 in
private lemma cover_merge {α : Type*} [DecidableEq α]
    (E : Finset (α × α)) (color : α → Bool)
    (hbip : ∀ g ∈ E, color g.1 ≠ color g.2)
    {e f : α × α} (he : e ∈ E) (hf : f ∈ E) (hef : e ≠ f)
    {x : α} (hxe : x = e.1 ∨ x = e.2) (hxf : x = f.1 ∨ x = f.2)
    (U V : Finset α)
    (hU : ∀ g ∈ E, g ≠ e → Covered U g)
    (hV : ∀ g ∈ E, g ≠ f → Covered V g) :
    ∃ T : Finset α, (∀ g ∈ E, Covered T g) ∧ T.card ≤ max U.card V.card := by
  by_cases hUe : Covered U e
  · refine ⟨U, ?_, le_max_left _ _⟩
    intro g hg
    by_cases h : g = e
    · exact h.symm ▸ hUe
    · exact hU g hg h
  by_cases hVf : Covered V f
  · refine ⟨V, ?_, le_max_right _ _⟩
    intro g hg
    by_cases h : g = f
    · exact h.symm ▸ hVf
    · exact hV g hg h
  have hxU : x ∉ U := by
    intro hx
    apply hUe
    rcases hxe with h | h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (h ▸ hx)
  have hxV : x ∉ V := by
    intro hx
    apply hVf
    rcases hxf with h | h
    · exact Or.inl (h ▸ hx)
    · exact Or.inr (h ▸ hx)
  let J := (U ∩ V) ∪ ((U ∪ V).filter fun a => color a ≠ color x)
  let L := (U ∩ V) ∪ ((U ∪ V).filter fun a => color a = color x)
  have hJmem : ∀ a, a ∈ J ↔
      (a ∈ U ∧ a ∈ V) ∨ ((a ∈ U ∨ a ∈ V) ∧ color a ≠ color x) := by
    intro a
    simp [J]
  have hLmem : ∀ a, a ∈ L ↔
      (a ∈ U ∧ a ∈ V) ∨ ((a ∈ U ∨ a ∈ V) ∧ color a = color x) := by
    intro a
    simp [L]
  have hcard : J.card + L.card = U.card + V.card := by
    have hun : J ∪ L = U ∪ V := by
      ext a
      simp only [Finset.mem_union, hJmem, hLmem]
      by_cases h : color a = color x <;> by_cases hu : a ∈ U <;>
        by_cases hv : a ∈ V <;> simp [h, hu, hv]
    have hint : J ∩ L = U ∩ V := by
      ext a
      simp only [Finset.mem_inter, hJmem, hLmem]
      by_cases h : color a = color x <;> by_cases hu : a ∈ U <;>
        by_cases hv : a ∈ V <;> simp [h, hu, hv]
    rw [← Finset.card_union_add_card_inter, hun, hint,
      Finset.card_union_add_card_inter]
  have hboth : ∀ g ∈ E, Covered U g → Covered V g → Covered J g ∧ Covered L g := by
    intro g hg hu hv
    have hcross (ha : g.1 ∈ U ∨ g.1 ∈ V) (hb : g.2 ∈ U ∨ g.2 ∈ V) :
        Covered J g ∧ Covered L g := by
      rcases bool_color_cases _ _ (color x) (hbip g hg) with
        ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · exact ⟨Or.inr ((hJmem _).mpr (Or.inr ⟨hb, hb'⟩)),
          Or.inl ((hLmem _).mpr (Or.inr ⟨ha, ha'⟩))⟩
      · exact ⟨Or.inl ((hJmem _).mpr (Or.inr ⟨ha, ha'⟩)),
          Or.inr ((hLmem _).mpr (Or.inr ⟨hb, hb'⟩))⟩
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact ⟨Or.inl ((hJmem _).mpr (Or.inl ⟨hu, hv⟩)),
        Or.inl ((hLmem _).mpr (Or.inl ⟨hu, hv⟩))⟩
    · exact hcross (Or.inl hu) (Or.inr hv)
    · exact hcross (Or.inr hv) (Or.inl hu)
    · exact ⟨Or.inr ((hJmem _).mpr (Or.inl ⟨hu, hv⟩)),
        Or.inr ((hLmem _).mpr (Or.inl ⟨hu, hv⟩))⟩
  have hex : ∀ g ∈ E, (x = g.1 ∨ x = g.2) →
      (Covered U g ∨ Covered V g) → Covered J g := by
    intro g hg hxg hcv
    have hc := hbip g hg
    unfold Covered at hcv
    rcases hxg with hxg | hxg
    · have hn : color g.2 ≠ color x := by rw [hxg]; exact Ne.symm hc
      have hnU : g.1 ∉ U := hxg ▸ hxU
      have hnV : g.1 ∉ V := hxg ▸ hxV
      have hm : g.2 ∈ U ∨ g.2 ∈ V :=
        hcv.imp (fun h => h.resolve_left hnU) (fun h => h.resolve_left hnV)
      exact Or.inr ((hJmem _).mpr (Or.inr ⟨hm, hn⟩))
    · have hn : color g.1 ≠ color x := by rw [hxg]; exact hc
      have hnU : g.2 ∉ U := hxg ▸ hxU
      have hnV : g.2 ∉ V := hxg ▸ hxV
      have hm : g.1 ∈ U ∨ g.1 ∈ V :=
        hcv.imp (fun h => h.resolve_right hnU) (fun h => h.resolve_right hnV)
      exact Or.inl ((hJmem _).mpr (Or.inr ⟨hm, hn⟩))
  have hJ : ∀ g ∈ E, Covered J g := by
    intro g hg
    by_cases hge : g = e
    · subst g
      exact hex e he hxe (Or.inr (hV e he hef))
    by_cases hgf : g = f
    · subst g
      exact hex f hf hxf (Or.inl (hU f hf (Ne.symm hef)))
    exact (hboth g hg (hU g hg hge) (hV g hg hgf)).1
  have hL : ∀ g ∈ E, Covered (insert x L) g := by
    intro g hg
    by_cases hge : g = e
    · subst g
      unfold Covered
      simp only [Finset.mem_insert]
      rcases hxe with h | h
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr (Or.inl h.symm)
    by_cases hgf : g = f
    · subst g
      unfold Covered
      simp only [Finset.mem_insert]
      rcases hxf with h | h
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr (Or.inl h.symm)
    rcases (hboth g hg (hU g hg hge) (hV g hg hgf)).2 with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · exact Or.inr (Finset.mem_insert_of_mem h)
  by_cases hj : J.card ≤ max U.card V.card
  · exact ⟨J, hJ, hj⟩
  · refine ⟨insert x L, hL, ?_⟩
    have hle := Finset.card_insert_le x L
    omega

private lemma finite_konig {α : Type*} [DecidableEq α]
    (color : α → Bool) (E : Finset (α × α))
    (hbip : ∀ g ∈ E, color g.1 ≠ color g.2) :
    ∃ (T : Finset α) (M : Finset (α × α)),
      (∀ g ∈ E, Covered T g) ∧ M ⊆ E ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Separated e f) ∧ T.card ≤ M.card := by
  revert hbip
  induction E using Finset.strongInductionOn
  · rename_i E ih
    intro hbip
    by_cases hsep : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Separated e f
    · refine ⟨E.image Prod.fst, E, ?_, Finset.Subset.refl _, hsep, Finset.card_image_le⟩
      intro g hg
      exact Or.inl (Finset.mem_image_of_mem _ hg)
    push_neg at hsep
    obtain ⟨e, he, f, hf, hef, hn⟩ := hsep
    obtain ⟨x, hxe, hxf⟩ := common_endpoint hn
    obtain ⟨U, M, hU, hM, hsepM, hcM⟩ :=
      ih (E.erase e) (Finset.erase_ssubset he)
        (fun g hg => hbip g (Finset.mem_of_mem_erase hg))
    obtain ⟨V, N, hV, hN, hsepN, hcN⟩ :=
      ih (E.erase f) (Finset.erase_ssubset hf)
        (fun g hg => hbip g (Finset.mem_of_mem_erase hg))
    obtain ⟨T, hT, hc⟩ := cover_merge E color hbip he hf hef hxe hxf U V
      (fun g hg hne => hU g (Finset.mem_erase.mpr ⟨hne, hg⟩))
      (fun g hg hne => hV g (Finset.mem_erase.mpr ⟨hne, hg⟩))
    rcases le_total U.card V.card with huv | hvu
    · rw [max_eq_right huv] at hc
      exact ⟨T, N, hT, hN.trans (Finset.erase_subset _ _), hsepN, hc.trans hcN⟩
    · rw [max_eq_left hvu] at hc
      exact ⟨T, M, hT, hM.trans (Finset.erase_subset _ _), hsepM, hc.trans hcM⟩

private def cubeColor {d : ℕ} (v : Fin d → Bool) : Bool :=
  decide ((Finset.univ.filter fun i => v i = true).card % 2 = 0)

private lemma edge_color {d : ℕ} {K : Set (Fin d → ℝ)}
    {u v : Fin d → Bool} (h : IsMissingMeetingEdge K u v) :
    cubeColor u ≠ cubeColor v := by
  obtain ⟨i, hi, rfl⟩ := h.1
  let S := Finset.univ.filter fun j => u j = true
  have hn : i ∉ S := by simp [S, hi]
  have he : (Finset.univ.filter fun j => Function.update u i true j = true) =
      insert i S := by
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [S, hj]
  unfold cubeColor
  rw [he, Finset.card_insert_of_notMem hn]
  change decide (S.card % 2 = 0) ≠ decide ((S.card + 1) % 2 = 0)
  by_cases h' : S.card % 2 = 0
  · have h'' : (S.card + 1) % 2 ≠ 0 := by omega
    simp [h', h'']
  · have h'' : (S.card + 1) % 2 = 0 := by omega
    simp [h', h'']

private lemma max_matching_exists {d : ℕ} (K : Set (Fin d → ℝ)) :
    ∃ M, IsMissingEdgeMatching K M ∧ M.card = maxMissingEdgeMatching K ∧
      ∀ N, IsMissingEdgeMatching K N → N.card ≤ M.card := by
  let C := Finset.univ.filter fun M => IsMissingEdgeMatching K M
  have hzero : IsMissingEdgeMatching K ∅ := by
    constructor <;> simp
  have hne : C.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  obtain ⟨M, hm, hmax⟩ := C.exists_max_image Finset.card hne
  have hM := (Finset.mem_filter.mp hm).2
  have hbound : ∀ N, IsMissingEdgeMatching K N → N.card ≤ M.card := by
    intro N hN
    exact hmax N (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩)
  refine ⟨M, hM, ?_, hbound⟩
  let S := {k : ℕ | ∃ N, IsMissingEdgeMatching K N ∧ N.card = k}
  have hmem : M.card ∈ S := ⟨M, hM, rfl⟩
  have hupper : ∀ k ∈ S, k ≤ M.card := by
    rintro k ⟨N, hN, rfl⟩
    exact hbound N hN
  exact le_antisymm (le_csSup ⟨M.card, hupper⟩ hmem)
    (csSup_le ⟨M.card, hmem⟩ hupper)

private lemma missing_edge_cover {d : ℕ} (K : Set (Fin d → ℝ)) :
    ∃ T : Finset (Fin d → Bool), T.card ≤ maxMissingEdgeMatching K ∧
      ∀ u v, IsMissingMeetingEdge K u v → u ∈ T ∨ v ∈ T := by
  let E := Finset.univ.filter fun e : (Fin d → Bool) × (Fin d → Bool) =>
    IsMissingMeetingEdge K e.1 e.2
  obtain ⟨T, M, hT, hM, hs, hc⟩ := finite_konig (@cubeColor d) E
    (fun _ hg => edge_color (Finset.mem_filter.mp hg).2)
  have hm : IsMissingEdgeMatching K M :=
    ⟨fun e he => (Finset.mem_filter.mp (hM he)).2, hs⟩
  obtain ⟨N, _, hn, hmax⟩ := max_matching_exists K
  refine ⟨T, hc.trans ((hmax M hm).trans_eq hn), ?_⟩
  intro u v huv
  exact hT (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)

private lemma fits_edge_endpoints {d : ℕ}
    {u v : Fin d → Bool} {i : Fin d} (hu : u i = false)
    (hv : v = Function.update u i true)
    {t : ℝ} {w : Fin d → Bool}
    (hw : Fits ((1 - t) • centeredCorner u + t • centeredCorner v) w) :
    w = u ∨ w = v := by
  subst v
  have hag : ∀ j, j ≠ i → w j = u j := by
    intro j hj
    apply hw j (u j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, centeredCorner,
      Function.update_of_ne hj, bit]
    ring
  cases hwi : w i
  · left
    funext j
    by_cases hj : j = i
    · subst j
      exact hwi.trans hu.symm
    · exact hag j hj
  · right
    funext j
    by_cases hj : j = i
    · subst j
      simp [hwi]
    · simpa [hj] using hag j hj

private lemma one_free_edge {d : ℕ} {p : Fin d → ℝ}
    (hp : p ∈ centeredCube d) (hcard : (freeCoords p).card = 1) :
    ∃ u v : Fin d → Bool, Fits p u ∧ Fits p v ∧
      (∃ i, u i = false ∧ v = Function.update u i true) ∧
      ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - t) • centeredCorner u + t • centeredCorner v = p := by
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  let u := Function.update (roundCorner p) i false
  let v := Function.update u i true
  have hfit : Fits p u := by
    intro j b hb
    have hji : j ≠ i := by
      intro h
      subst j
      exact not_free_of_fixed hb (by simp [hi])
    simpa [u, hji] using roundCorner_fits p j b hb
  have hfit' : Fits p v := by
    intro j b hb
    have hji : j ≠ i := by
      intro h
      subst j
      exact not_free_of_fixed hb (by simp [hi])
    simpa [v, hji] using hfit j b hb
  refine ⟨u, v, hfit, hfit', ⟨i, by simp [u], rfl⟩, p i + 1 / 2, ?_, ?_⟩
  · constructor <;> linarith [(hp i).1, (hp i).2]
  · funext j
    by_cases hj : j = i
    · subst j
      simp [centeredCorner, u, v]
      <;> ring
    · obtain ⟨b, hb⟩ := fixed_of_not_free hp
        (show j ∉ freeCoords p by simp [hi, hj])
      have hu : centeredCorner u j = p j := by
        change bit (u j) = p j
        rw [hfit j b hb, hb]
      have hv : centeredCorner v j = p j := by
        change bit (v j) = p j
        rw [hfit' j b hb, hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, hv]
      ring

private lemma no_free_corner {d : ℕ} {p : Fin d → ℝ}
    (hp : p ∈ centeredCube d) (hcard : (freeCoords p).card = 0) :
    centeredCorner (roundCorner p) = p := by
  have he := Finset.card_eq_zero.mp hcard
  funext i
  obtain ⟨b, hb⟩ := fixed_of_not_free hp (show i ∉ freeCoords p by simp [he])
  change bit (roundCorner p i) = p i
  rw [roundCorner_fits p i b hb, hb]

private lemma low_rank_cover_bound {d r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2)
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hA : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hY : Convex ℝ Y)
    {c : Fin r → ℝ} (hd : ScaledBasisBoxContained A Y c 2) :
    let K := carrierBody A Y
    faceHitNumber K ≤
      (Finset.univ.filter fun v : Fin d → Bool => centeredCorner v ∈ K).card +
        maxMissingEdgeMatching K := by
  let K := carrierBody A Y
  let R := Finset.univ.filter fun v : Fin d → Bool => centeredCorner v ∈ K
  obtain ⟨T, hcard, hT⟩ := missing_edge_cover K
  have hc : (R ∪ T).card ≤ R.card + maxMissingEdgeMatching K :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left hcard _)
  apply le_trans _ hc
  apply faceHit_le
  intro x hx
  obtain ⟨p, hp, hag, hsmall⟩ := low_rank_reduction hr hA hY hd hx
  have hret : ∀ v, Fits p v → centeredCorner v ∈ K →
      ∃ w ∈ R ∪ T, Fits x w := by
    intro v hfit hv
    exact ⟨v, Finset.mem_union.mpr (Or.inl
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)), fits_of_agree hag hfit⟩
  by_cases hzero : (freeCoords p).card = 0
  · apply hret _ (roundCorner_fits p)
    rw [no_free_corner hp.1 hzero]
    exact hp
  obtain ⟨u, v, hu, hv, he, t, ht, heq⟩ :=
    one_free_edge hp.1 (by omega)
  by_cases huK : centeredCorner u ∈ K
  · exact hret u hu huK
  by_cases hvK : centeredCorner v ∈ K
  · exact hret v hv hvK
  have hmissing : IsMissingMeetingEdge K u v :=
    ⟨he, huK, hvK, t, ht, heq.symm ▸ hp⟩
  rcases hT u v hmissing with h | h
  · exact ⟨u, Finset.mem_union.mpr (Or.inr h), fits_of_agree hag hu⟩
  · exact ⟨v, Finset.mem_union.mpr (Or.inr h), fits_of_agree hag hv⟩

private lemma rank_one_no_edges {d r : ℕ} (hr : 1 ≤ r) (hr1 : r = 1)
    {A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)} (hA : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hY : Convex ℝ Y)
    {c : Fin r → ℝ} (hd : ScaledBasisBoxContained A Y c 2) :
    maxMissingEdgeMatching (carrierBody A Y) = 0 := by
  obtain ⟨M, hM, hc, _⟩ := max_matching_exists (carrierBody A Y)
  rw [← hc]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨⟨i, hu, hv⟩, h₁, h₂, t, _, hx⟩ := hM.1 e he
  obtain ⟨p, hp, hag, hsmall⟩ := low_rank_reduction hr hA hY hd hx
  have heq := no_free_corner hp.1 (show (freeCoords p).card = 0 by omega)
  have hm : centeredCorner (roundCorner p) ∈ carrierBody A Y := by
    rw [heq]
    exact hp
  have hfit := fits_of_agree hag (roundCorner_fits p)
  rcases fits_edge_endpoints hu hv hfit with h | h
  · rw [h] at hm
    exact h₁ hm
  · rw [h] at hm
    exact h₂ hm

private lemma antipodal_of_no_common_fit {d : ℕ} {K : Set (Fin d → ℝ)}
    (hsub : K ⊆ centeredCube d) {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (h : ¬ ∃ v, Fits x v ∧ Fits y v) : AreAntipodal K x y := by
  by_contra hant
  apply h
  let v : Fin d → Bool := fun i =>
    if x i = 1 / 2 ∨ y i = 1 / 2 then true else false
  refine ⟨v, ?_, ?_⟩
  · intro i b hb
    cases b
    · change x i = -(1 / 2 : ℝ) at hb
      have hn : y i ≠ 1 / 2 := fun he =>
        hant (antipodal_of_opposite hsub hx hy i (Or.inl ⟨hb, he⟩))
      norm_num [v, hb, hn]
    · change x i = 1 / 2 at hb
      simp [v, hb]
  · intro i b hb
    cases b
    · change y i = -(1 / 2 : ℝ) at hb
      have hn : x i ≠ 1 / 2 := fun he =>
        hant (antipodal_of_opposite hsub hx hy i (Or.inr ⟨he, hb⟩))
      norm_num [v, hb, hn]
    · change y i = 1 / 2 at hb
      simp [v, hb]

private lemma matching_antipodal {d : ℕ} {K : Set (Fin d → ℝ)}
    (hsub : K ⊆ centeredCube d) :
    let R := Finset.univ.filter fun v : Fin d → Bool => centeredCorner v ∈ K
    ∃ P : Finset (Fin d → ℝ), P.card = R.card + maxMissingEdgeMatching K ∧
      (∀ x ∈ P, x ∈ K) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → AreAntipodal K x y) := by
  let R := Finset.univ.filter fun v : Fin d → Bool => centeredCorner v ∈ K
  obtain ⟨M, hM, hc, _⟩ := max_matching_exists K
  have hpoint : ∀ e : M, ∃ x ∈ K, ∀ v, Fits x v → v = e.1.1 ∨ v = e.1.2 := by
    intro e
    obtain ⟨⟨i, hu, hv⟩, _, _, t, _, hx⟩ := hM.1 e.1 e.2
    exact ⟨_, hx, fun _ h => fits_edge_endpoints hu hv h⟩
  choose q hq hfit using hpoint
  let p : (↥R ⊕ ↥M) → Fin d → ℝ := Sum.elim (fun v => centeredCorner v.1) q
  have hp : ∀ i, p i ∈ K := by
    rintro (v | e)
    · exact (Finset.mem_filter.mp v.2).2
    · exact hq e
  have hanti : ∀ i j, i ≠ j → AreAntipodal K (p i) (p j) := by
    intro i j hne
    apply antipodal_of_no_common_fit hsub (hp i) (hp j)
    rintro ⟨v, hi, hj⟩
    cases i with
    | inl u =>
      have hu : v = u.1 := fits_corner hi
      cases j with
      | inl w =>
        have hw : v = w.1 := fits_corner hj
        exact hne (congrArg Sum.inl (Subtype.ext (hu.symm.trans hw)))
      | inr e =>
        have hm : centeredCorner v ∈ K := by
          rw [hu]
          exact (Finset.mem_filter.mp u.2).2
        have he := hM.1 e.1 e.2
        rcases hfit e v hj with heq | heq
        · rw [heq] at hm
          exact he.2.1 hm
        · rw [heq] at hm
          exact he.2.2.1 hm
    | inr e =>
      cases j with
      | inl w =>
        have hw : v = w.1 := fits_corner hj
        have hm : centeredCorner v ∈ K := by
          rw [hw]
          exact (Finset.mem_filter.mp w.2).2
        have he := hM.1 e.1 e.2
        rcases hfit e v hi with heq | heq
        · rw [heq] at hm
          exact he.2.1 hm
        · rw [heq] at hm
          exact he.2.2.1 hm
      | inr f =>
        have hef : e.1 ≠ f.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hM.2 e.1 e.2 f.1 f.2 hef
        rcases hfit e v hi with he | he <;> rcases hfit f v hj with hf | hf
        · exact h₁ (he.symm.trans hf)
        · exact h₂ (he.symm.trans hf)
        · exact h₃ (he.symm.trans hf)
        · exact h₄ (he.symm.trans hf)
  have hinj : Function.Injective p := by
    intro i j he
    by_contra hn
    obtain ⟨_, _, l, _, hlt⟩ := hanti i j hn
    rw [he] at hlt
    exact lt_irrefl _ hlt
  refine ⟨Finset.univ.image p, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, hc]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hp i
  · intro x hx y hy hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hanti i j (fun he => hne (congrArg p he))

/-- **Corollary 1.9 (exact count & antipodality for `r ≤ 2`, §9):** Under the doubled hypothesis
with `r ≤ 2`, `I(K) = N + ν_edge` (`ν_edge = 0` for `r = 1`), and `K` contains `N + ν_edge`
pairwise antipodal points. -/
theorem corollary_1_9_count_proof {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) (hr2 : r ≤ 2)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hdouble : ScaledBasisBoxContained A Y c 2) :
    let K := carrierBody A Y
    let N := (Finset.univ.filter fun v : Fin d → Bool => centeredCorner v ∈ K).card
    let ν := maxMissingEdgeMatching K
    illuminationNumber K = N + ν ∧
    (r = 1 → ν = 0) ∧
    ∃ P : Finset (Fin d → ℝ), P.card = N + ν ∧
      (∀ x ∈ P, x ∈ K) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → AreAntipodal K x y) := by
  let K := carrierBody A Y
  have hint := carrier_full hSurj hc hdouble
  have hK := carrier_body hYcomp hYconv hint
  have hdim : 1 ≤ affineDim K := by
    rw [(full_span hint).2]
    exact hr.trans hrd
  have hsub : K ⊆ centeredCube d := fun _ h => h.1
  obtain ⟨P, hcard, hmem, hant⟩ := matching_antipodal hsub
  have hlow := card_le_illuminationNumber_of_pairwise_antipodal hK hdim P hant
  rw [hcard] at hlow
  have heq := (theorem_1_7_exact_proof hr hrd A hSurj Y hYcomp hYconv hYint
    c hc hdouble).1
  have hu := low_rank_cover_bound hr hr2 hSurj hYconv hdouble
  refine ⟨le_antisymm (heq.le.trans hu) hlow, ?_, P, hcard, hmem, hant⟩
  intro hr1
  exact rank_one_no_edges hr hr1 hSurj hYconv hdouble

/-- **Corollary 1.9 (product multiplicativity, §9):** Illumination numbers multiply for finite
products of bodies satisfying the doubled small-rank hypotheses (`r ≤ 2`). -/
theorem corollary_1_9_products_proof {k : ℕ} (d : Fin k → ℕ)
    (K : ∀ j : Fin k, Set (Fin (d j) → ℝ))
    (hK : ∀ j, IsDoubledSmallRankCarrier (K j)) :
    illuminationNumber (Set.pi Set.univ K) = ∏ j : Fin k, illuminationNumber (K j) := by
  apply illuminationNumber_univ_pi_eq_of_antipodal
  · intro j
    obtain ⟨r, A, Y, c, _, _, _, hsurj, hcomp, hconv, _, hc, hd, heq⟩ := hK j
    rw [heq]
    exact carrier_body hcomp hconv (carrier_full hsurj hc hd)
  · intro j
    obtain ⟨r, A, Y, c, hr, hrd, hr2, hsurj, hcomp, hconv, hint, hc, hd, heq⟩ := hK j
    rw [heq]
    obtain ⟨hcount, _, P, hcard, hmem, hant⟩ :=
      corollary_1_9_count_proof hr hrd hr2 A hsurj Y hcomp hconv hint c hc hd
    exact ⟨P, hcard.trans hcount.symm, hmem, hant⟩

end SlabsIllumination
