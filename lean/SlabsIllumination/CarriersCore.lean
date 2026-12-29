-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
import Mathlib.Tactic

/-!
# Family U Core (`§§6–7`): Generic Rounding and Face Departure

Provides:
- `lemma_6_1_generic` (`\label{lem:generic}`, §6): arbitrarily small perturbation `w` avoiding
  boundary ties for a full-dimensional polytope `Z ⊆ Y` and finite displacement set `L`.
- `lemma_7_1_depart` (`\label{lem:depart}`, §7): departing a nonempty face `H` of `C` to illuminate
  any compact `X ⊆ K` disjoint from `H` using one inward light per corner outside `H`.
- `theorem_1_6_upper` (`\label{thm:omit}` upper bound): one inward light per corner illuminates `K`.
- `theorem_1_6_omit` (`\label{thm:omit}` one-face saving): omitting any face `H` disjoint from `K`
  when `c ± a_i/2 ∈ A(C)` for every coordinate `i` fixed on `H` (automatic if `c = 0` or `Y ⊆ A(C)`).
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open Filter Topology

private theorem positive_eventually {P : ℝ → Prop}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < t → P t) :
    ∃ t : ℝ, 0 < t ∧ P t := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp h
  have ht : 0 < δ / 2 := by linarith
  refine ⟨δ / 2, ht, hsub ?_ ht⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
  linarith

private theorem mix_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y : E} (hx : x ∈ S)
    (hy : y ∈ interior S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a + b = 1) :
    a • x + b • y ∈ interior S := by
  let f : E → E := fun p => b⁻¹ • (p - a • x)
  have hf : Continuous f := by
    unfold f
    fun_prop
  have he : f (a • x + b • y) = y := by
    simp [f, inv_smul_smul₀ hb.ne']
  have hn : ∀ᶠ p in 𝓝 (a • x + b • y), f p ∈ S :=
    hf.continuousAt (mem_interior_iff_mem_nhds.mp (he.symm ▸ hy))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hn] with p hp
  have hm := hS hx hp ha hb.le hab
  simpa [f, smul_inv_smul₀ hb.ne'] using hm

private theorem finite_open_avoid {E ι : Type*} [TopologicalSpace E]
    (s : Finset ι) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (V : Set E) (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ w ∈ V, ∀ i ∈ s, w ∈ closure (U i) → w ∈ U i := by
  classical
  induction s using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨w, hw⟩ := hne
    exact ⟨w, hw, by simp⟩
  | @insert i s hi ih =>
    by_cases h : (V ∩ U i).Nonempty
    · obtain ⟨w, hw, hgood⟩ := ih (V ∩ U i) (hV.inter (hU i)) h
      refine ⟨w, hw.1, ?_⟩
      intro j hj hcl
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hw.2
      · exact hgood j hj hcl
    · obtain ⟨w, hw, hgood⟩ := ih V hV hne
      refine ⟨w, hw, ?_⟩
      intro j hj hcl
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact False.elim (h (mem_closure_iff.mp hcl V hV hw))
      · exact hgood j hj hcl

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def accessible (S : Set E) (m u : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ m + t • u ∈ S

private theorem accessible_of_mem {S : Set E} {m p : E} (hp : p ∈ S) :
    accessible S m (p - m) := by
  exact ⟨1, one_pos, by simpa using hp⟩

private theorem accessible_zero {S : Set E} {m : E} (hm : m ∈ S) :
    accessible S m 0 := by
  exact ⟨1, one_pos, by simpa using hm⟩

private theorem accessible_smul {S : Set E} {m u : E} (hm : m ∈ S)
    (hu : accessible S m u) {a : ℝ} (ha : 0 ≤ a) :
    accessible S m (a • u) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_smul]
    exact accessible_zero hm
  obtain ⟨t, ht, htu⟩ := hu
  refine ⟨t / a, div_pos ht h, ?_⟩
  rwa [smul_smul, div_mul_cancel₀ _ h.ne']

private theorem accessible_shorten {S : Set E} (hS : Convex ℝ S)
    {m u : E} (hm : m ∈ S) {a t : ℝ} (ha : 0 < a)
    (hu : m + a • u ∈ S) (ht : 0 ≤ t) (hta : t ≤ a) :
    m + t • u ∈ S := by
  have hta' : t / a ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hta)
  have h := hS hm hu (sub_nonneg.mpr hta') (div_nonneg ht ha.le)
    (show 1 - t / a + t / a = 1 by ring)
  rw [smul_add, smul_smul, div_mul_cancel₀ _ ha.ne'] at h
  convert h using 1
  module

private theorem accessible_add {S : Set E} (hS : Convex ℝ S)
    {m u v : E} (hm : m ∈ S) (hu : accessible S m u) (hv : accessible S m v) :
    accessible S m (u + v) := by
  obtain ⟨a, ha, hua⟩ := hu
  obtain ⟨b, hb, hvb⟩ := hv
  let t := min a b
  have ht : 0 < t := lt_min ha hb
  have h₁ := accessible_shorten hS hm ha hua ht.le (min_le_left a b)
  have h₂ := accessible_shorten hS hm hb hvb ht.le (min_le_right a b)
  refine ⟨t / 2, by positivity, ?_⟩
  have h := hS h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  convert h using 1
  dsimp [t]
  module

private theorem accessible_cancel {S : Set E} {m u : E}
    (hm : m ∈ S) {a : ℝ} (ha : 0 < a) (h : accessible S m (a • u)) :
    accessible S m u := by
  have h' := accessible_smul hm h (inv_nonneg.mpr ha.le)
  rwa [inv_smul_smul₀ ha.ne'] at h'

private theorem accessible_face_convex {S : Set E} (hS : Convex ℝ S)
    {m : E} (hm : m ∈ S) :
    Convex ℝ {q : E | accessible S m (m - q)} := by
  intro x hx y hy a b ha hb hab
  change accessible S m (m - x) at hx
  change accessible S m (m - y) at hy
  change accessible S m (m - (a • x + b • y))
  have he : m - (a • x + b • y) = a • (m - x) + b • (m - y) := by
    rw [show b = 1 - a by linarith]
    module
  rw [he]
  exact accessible_add hS hm (accessible_smul hm hx ha) (accessible_smul hm hy hb)

private theorem accessible_face_left {S : Set E} (hS : Convex ℝ S)
    {m x y : E} (hm : m ∈ S) (hy : y ∈ S)
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h : accessible S m (m - (a • x + b • y))) :
    accessible S m (m - x) := by
  have h' := accessible_add hS hm h
    (accessible_smul hm (accessible_of_mem (m := m) hy) hb)
  have he : m - (a • x + b • y) + b • (y - m) = a • (m - x) := by
    rw [show b = 1 - a by linarith]
    module
  rw [he] at h'
  exact accessible_cancel hm ha h'

private theorem hull_accessible_face {S : Set E} (hS : Convex ℝ S)
    {m : E} (hm : m ∈ S) (P : Set E) (hP : P ⊆ S)
    {z : E} (hz : z ∈ convexHull ℝ P) (hz' : accessible S m (m - z)) :
    z ∈ convexHull ℝ {q ∈ P | accessible S m (m - q)} := by
  let T := convexHull ℝ {q ∈ P | accessible S m (m - q)}
  let R := {q ∈ S | accessible S m (m - q) → q ∈ T}
  have hPR : P ⊆ R := by
    intro q hq
    exact ⟨hP hq, fun h => subset_convexHull ℝ _ ⟨hq, h⟩⟩
  have hR : Convex ℝ R := by
    intro x hx y hy a b ha hb hab
    refine ⟨hS hx.1 hy.1 ha hb hab, ?_⟩
    intro h
    rcases ha.eq_or_lt with ha | ha
    · have hb' : b = 1 := by linarith
      rw [← ha, hb', zero_smul, one_smul, zero_add] at h ⊢
      exact hy.2 h
    rcases hb.eq_or_lt with hb | hb
    · have ha' : a = 1 := by linarith
      rw [← hb, ha', zero_smul, one_smul, add_zero] at h ⊢
      exact hx.2 h
    have hx' := accessible_face_left hS hm hy.1 ha hb.le hab h
    have hy' := accessible_face_left hS hm hx.1 hb ha.le
      (show b + a = 1 by linarith)
      (show accessible S m (m - (b • y + a • x)) by
        rwa [add_comm (b • y)])
    exact convex_convexHull ℝ _ (hx.2 hx') (hy.2 hy') ha.le hb.le hab
  exact (convexHull_min hPR hR hz).2 hz'

private theorem interior_of_accessible_reverse {S : Set E} (hS : Convex ℝ S)
    {m p : E} (hp : p ∈ interior S) (h : accessible S m (m - p)) :
    m ∈ interior S := by
  obtain ⟨t, ht, hq⟩ := h
  have hden : 0 < 1 + t := by linarith
  let a := 1 / (1 + t)
  let b := t / (1 + t)
  have ha : 0 ≤ a := (div_pos one_pos hden).le
  have hb : 0 < b := div_pos ht hden
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, div_self hden.ne']
  have hat : a * t = b := by
    dsimp [a, b]
    ring
  have he : a • (m + t • (m - p)) + b • p = m := by
    rw [smul_add, smul_smul, hat]
    calc
      _ = (a + b) • m := by module
      _ = m := by rw [hab, one_smul]
  rw [← he]
  exact mix_interior hS hq hp ha hb hab

private def goodShift (Y : Set E) (T : Finset E) (ℓ : E) : Set E :=
  {w | ∃ q ∈ convexHull ℝ (T : Set E), q - (ℓ + w) ∈ interior Y}

private theorem goodShift_open (Y : Set E) (T : Finset E) (ℓ : E) :
    IsOpen (goodShift Y T ℓ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro w ⟨q, hq, hw⟩
  have hf : Continuous (fun u : E => q - (ℓ + u)) := by fun_prop
  have hn : ∀ᶠ u in 𝓝 w, q - (ℓ + u) ∈ interior Y :=
    hf.continuousAt (isOpen_interior.mem_nhds hw)
  filter_upwards [hn] with u hu
  exact ⟨q, hq, hu⟩

private theorem goodShift_closure {Y : Set E} (hY : Convex ℝ Y)
    (hYi : (interior Y).Nonempty) (T : Finset E) {ℓ w y : E}
    (hy : y ∈ Y) (hz : y + ℓ + w ∈ convexHull ℝ (T : Set E)) :
    w ∈ closure (goodShift Y T ℓ) := by
  obtain ⟨p, hp⟩ := hYi
  apply mem_closure_iff.mpr
  intro V hV hw
  have hf : Continuous (fun t : ℝ => w + t • (y - p)) := by fun_prop
  have hn : ∀ᶠ t : ℝ in 𝓝 0, w + t • (y - p) ∈ V :=
    hf.continuousAt (hV.mem_nhds (by simpa using hw))
  obtain ⟨t, ht, htv, ht1⟩ := positive_eventually
    (P := fun t => w + t • (y - p) ∈ V ∧ t < 1) (by
      filter_upwards [hn, gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t h₁ h₂
      exact fun _ => ⟨h₁, h₂⟩)
  refine ⟨w + t • (y - p), htv, y + ℓ + w, hz, ?_⟩
  have he : y + ℓ + w - (ℓ + (w + t • (y - p))) =
      (1 - t) • y + t • p := by module
  rw [he]
  exact mix_interior hY hy hp (by linarith) ht (by ring)

private theorem generic_finite_hull {Y : Set E} (hY : Convex ℝ Y)
    (hYi : (interior Y).Nonempty) (P : Finset E) (hP : (P : Set E) ⊆ Y)
    (L : Finset E) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : E, ‖w‖ < ε ∧
      ∀ y ∈ Y, ∀ ℓ ∈ L, y + ℓ + w ∈ convexHull ℝ (P : Set E) →
        ∀ t : ℝ, 0 < t → t < 1 → y + t • (ℓ + w) ∈ interior Y := by
  classical
  let U : Finset E × E → Set E := fun j => goodShift Y j.1 j.2
  obtain ⟨w, hw, hgood⟩ := finite_open_avoid (P.powerset ×ˢ L) U
    (fun j => goodShift_open Y j.1 j.2) (Metric.ball (0 : E) ε)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε⟩
  refine ⟨w, by simpa [Metric.mem_ball] using hw, ?_⟩
  intro y hy ℓ hℓ hz t ht ht1
  let z := y + ℓ + w
  let m := y + t • (ℓ + w)
  have hzY : z ∈ Y := convexHull_min hP hY hz
  have he : m = (1 - t) • y + t • z := by
    dsimp [m, z]
    module
  have hm : m ∈ Y := by
    rw [he]
    exact hY hy hzY (by linarith) ht.le (by ring)
  have hself : accessible Y m (m - ((1 - t) • y + t • z)) := by
    rw [← he, sub_self]
    exact accessible_zero hm
  have hmy : accessible Y m (m - y) :=
    accessible_face_left hY hm hzY (by linarith : 0 < 1 - t) ht.le
      (by ring) hself
  have hmz : accessible Y m (m - z) :=
    accessible_face_left hY hm hy ht (by linarith : 0 ≤ 1 - t)
      (by ring) (by rwa [add_comm (t • z)])
  let T := P.filter fun q => accessible Y m (m - q)
  have hT : (T : Set E) = {q ∈ (P : Set E) | accessible Y m (m - q)} := by
    ext q
    simp [T]
  have hzT : z ∈ convexHull ℝ (T : Set E) := by
    rw [hT]
    exact hull_accessible_face hY hm _ hP hz hmz
  have hj : (T, ℓ) ∈ P.powerset ×ˢ L :=
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), hℓ⟩
  have hwU : w ∈ goodShift Y T ℓ :=
    hgood (T, ℓ) hj (goodShift_closure hY hYi T hy hzT)
  obtain ⟨q, hq, hqi⟩ := hwU
  have hmq : accessible Y m (m - q) := by
    apply convexHull_min (s := (T : Set E)) _ (accessible_face_convex hY hm) hq
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  have hrev : accessible Y m (m - (q - (ℓ + w))) := by
    have h₁ := accessible_add hY hm hmq (accessible_of_mem (m := m) hzY)
    have h₂ := accessible_add hY hm h₁ hmy
    have he' : m - (q - (ℓ + w)) = m - q + (z - m) + (m - y) := by
      dsimp [z]
      abel
    rw [he']
    exact h₂
  exact interior_of_accessible_reverse hY hqi hrev

end Generic

/-- **Lemma 6.1 (`\label{lem:generic}`):** Let `Z ⊆ Y` be a full-dimensional polytope in `ℝ^r`
and `L` a finite set of vectors in `ℝ^r`. For every `ε > 0`, there exists `w` with `‖w‖ < ε`
such that whenever `y ∈ Y`, `ℓ ∈ L`, and `y + ℓ + w ∈ Z`, we have `y + t • (ℓ + w) ∈ interior Y`
for all `0 < t < 1`. -/
theorem lemma_6_1_generic {r : ℕ} {Y Z : Set (Fin r → ℝ)}
    (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (hZpoly : IsPolytope Z) (hZsub : Z ⊆ Y) (hZint : (interior Z).Nonempty)
    (L : Finset (Fin r → ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Fin r → ℝ, ‖w‖ < ε ∧
      ∀ y ∈ Y, ∀ ℓ ∈ L, y + ℓ + w ∈ Z →
        ∀ t : ℝ, 0 < t → t < 1 → y + t • (ℓ + w) ∈ interior Y := by
  obtain ⟨P, rfl⟩ := hZpoly
  exact generic_finite_hull hYconv hYint P
    ((subset_convexHull ℝ (P : Set (Fin r → ℝ))).trans hZsub) L ε hε

section CubeHelpers

variable {d r : ℕ}

private theorem centeredCube_compact (d : ℕ) : IsCompact (centeredCube d) := by
  have he : centeredCube d =
      Set.pi Set.univ (fun _ : Fin d => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (Set.mem_univ _)⟩
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private theorem centeredCube_convex (d : ℕ) : Convex ℝ (centeredCube d) := by
  intro x hx y hy a b ha hb hab i
  have h := convex_Icc (-(1 / 2 : ℝ)) (1 / 2) (hx i) (hy i) ha hb hab
  simpa [Pi.add_apply, Pi.smul_apply] using h

private theorem cube_abs {x : Fin d → ℝ} (hx : x ∈ centeredCube d) (i : Fin d) :
    |x i| ≤ (1 / 2 : ℝ) := abs_le.mpr (hx i)

private theorem cube_interior_of_strict {x : Fin d → ℝ}
    (hx : ∀ i, |x i| < (1 / 2 : ℝ)) : x ∈ interior (centeredCube d) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, |y i| < (1 / 2 : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).abs.continuousAt (gt_mem_nhds (hx i))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [h] with y hy i
  exact abs_le.mp (hy i).le

private theorem cube_strict_of_interior {x : Fin d → ℝ}
    (hx : x ∈ interior (centeredCube d)) (i : Fin d) :
    |x i| < (1 / 2 : ℝ) := by
  let e : Fin d → ℝ := Pi.single i 1
  have hp : Continuous (fun t : ℝ => x + t • e) := by fun_prop
  have hm : Continuous (fun t : ℝ => x - t • e) := by fun_prop
  have hp' : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • e ∈ centeredCube d :=
    hp.continuousAt (mem_interior_iff_mem_nhds.mp (by simpa using hx))
  have hm' : ∀ᶠ t in 𝓝 (0 : ℝ), x - t • e ∈ centeredCube d :=
    hm.continuousAt (mem_interior_iff_mem_nhds.mp (by simpa using hx))
  obtain ⟨t, ht, h₁, h₂⟩ := positive_eventually
    (P := fun t => x + t • e ∈ centeredCube d ∧ x - t • e ∈ centeredCube d) (by
      filter_upwards [hp', hm'] with t h₁ h₂
      exact fun _ => ⟨h₁, h₂⟩)
  have hu := (h₁ i).2
  have hl := (h₂ i).1
  simp [e] at hu hl
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem carrier_compact (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {Y : Set (Fin r → ℝ)} (hY : IsCompact Y) :
    IsCompact (carrierBody A Y) := by
  exact (centeredCube_compact d).inter_right
    (hY.isClosed.preimage A.continuous_of_finiteDimensional)

private theorem interior_to_intrinsic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x : E} (hx : x ∈ interior K) :
    x ∈ intrinsicInterior ℝ K := by
  let p : affineSpan ℝ K := ⟨x, subset_affineSpan ℝ K (interior_subset hx)⟩
  refine ⟨p, ?_, rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact continuous_subtype_val.continuousAt (mem_interior_iff_mem_nhds.mp hx)

private def serves {d : ℕ} (K : Set (Fin d → ℝ)) (D x : Fin d → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ x + t • D ∈ interior K

private theorem serves_illuminates {K : Set (Fin d → ℝ)} {D x : Fin d → ℝ}
    (h : serves K D x) : IlluminatesBy K D x := by
  obtain ⟨t, ht, hx⟩ := h
  exact ⟨t, ht, interior_to_intrinsic hx⟩

private theorem serves_open (K : Set (Fin d → ℝ)) (D : Fin d → ℝ) :
    IsOpen {x | serves K D x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨t, ht, hx⟩
  have hf : Continuous (fun y : Fin d → ℝ => y + t • D) := by fun_prop
  have hn : ∀ᶠ y in 𝓝 x, y + t • D ∈ interior K :=
    hf.continuousAt (isOpen_interior.mem_nhds hx)
  filter_upwards [hn] with y hy
  exact ⟨t, ht, hy⟩

private theorem serves_of_image_segment
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (Y : Set (Fin r → ℝ))
    {x D : Fin d → ℝ} {v : Fin d → Bool}
    (hx : x ∈ centeredCube d) (hD : IsStrictlyInwardAtCorner v D)
    (hmatch : ∀ i, |x i| = (1 / 2 : ℝ) → centeredCorner v i = x i)
    (hseg : ∀ t : ℝ, 0 < t → t < 1 → A x + t • A D ∈ interior Y) :
    serves (carrierBody A Y) D x := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i : Fin d,
      0 < t → |x i + t * D i| < (1 / 2 : ℝ) := by
    apply Filter.eventually_all.mpr
    intro i
    have hf : Continuous (fun t : ℝ => x i + t * D i) := by fun_prop
    have hxi := cube_abs hx i
    rcases hxi.eq_or_lt with he | hl
    · have hm := hmatch i he
      have hs := hD i
      cases hv : v i
      · simp [centeredCorner, hv] at hm hs
        have hn : ∀ᶠ t in 𝓝 (0 : ℝ), x i + t * D i < (1 / 2 : ℝ) :=
          hf.continuousAt (gt_mem_nhds (by simp; linarith))
        filter_upwards [hn] with t ht ht0
        exact abs_lt.mpr ⟨by linarith [mul_pos ht0 hs], ht⟩
      · simp [centeredCorner, hv] at hm hs
        have hn : ∀ᶠ t in 𝓝 (0 : ℝ), -(1 / 2 : ℝ) < x i + t * D i :=
          hf.continuousAt (lt_mem_nhds (by simp; linarith))
        filter_upwards [hn] with t ht ht0
        exact abs_lt.mpr ⟨ht, by linarith [mul_neg_of_pos_of_neg ht0 hs]⟩
    · have hn : ∀ᶠ t in 𝓝 (0 : ℝ), |x i + t * D i| < (1 / 2 : ℝ) :=
        hf.abs.continuousAt (gt_mem_nhds (by simpa using hl))
      filter_upwards [hn] with t ht
      exact fun _ => ht
  obtain ⟨t, ht, ht1, htC⟩ := positive_eventually
    (P := fun t => t < 1 ∧ ∀ i, |x i + t * D i| < (1 / 2 : ℝ)) (by
      filter_upwards [hev, gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t h h'
      exact fun ht => ⟨h', fun i => h i ht⟩)
  have hC : x + t • D ∈ interior (centeredCube d) := by
    apply cube_interior_of_strict
    intro i
    simpa using htC i
  have hA : A (x + t • D) ∈ interior Y := by
    rw [map_add, map_smul]
    exact hseg t ht ht1
  refine ⟨t, ht, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact inter_mem (mem_interior_iff_mem_nhds.mp hC)
    (A.continuous_of_finiteDimensional.continuousAt
      (mem_interior_iff_mem_nhds.mp hA))

private theorem centeredCorner_abs (v : Fin d → Bool) (i : Fin d) :
    |centeredCorner v i| = (1 / 2 : ℝ) := by
  cases h : v i <;> norm_num [centeredCorner, h]

private theorem centeredCorner_mem (v : Fin d → Bool) :
    centeredCorner v ∈ centeredCube d := by
  intro i
  exact abs_le.mp (centeredCorner_abs v i).le

private theorem inward_sub_corner {z : Fin d → ℝ} (hz : z ∈ interior (centeredCube d))
    (v : Fin d → Bool) : IsStrictlyInwardAtCorner v (z - centeredCorner v) := by
  intro i
  have h := abs_lt.mp (cube_strict_of_interior hz i)
  cases hi : v i <;> simp [centeredCorner, hi] <;> linarith

private theorem inward_neg_corner (v : Fin d → Bool) :
    IsStrictlyInwardAtCorner v (-centeredCorner v) := by
  intro i
  cases hi : v i <;> norm_num [centeredCorner, hi]

private theorem bound_of_family {ι : Type*} [Fintype ι] [Nonempty ι]
    {K : Set (Fin d → ℝ)} (w : ι → Fin d → ℝ)
    (hw : Illuminates K (Set.range w)) :
    illuminationNumber K ≤ Fintype.card ι := by
  classical
  let V := Finset.univ.image w
  have hV : (V : Set (Fin d → ℝ)) = Set.range w := by
    ext x
    simp [V]
  have hne : V.Nonempty := Finset.univ_nonempty.image w
  have hi : Illuminates K (V : Set (Fin d → ℝ)) := by rwa [hV]
  exact (illuminationNumber_le_of_illuminates_body hi hne).trans
    (Finset.card_image_le.trans (by simp))

end CubeHelpers

section Columns

variable {d r : ℕ}

private def supportedOn (B : Finset (Fin d)) (x : Fin d → ℝ) : Prop :=
  ∀ i, i ∉ B → x i = 0

private def independentOn (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (B : Finset (Fin d)) : Prop :=
  ∀ x, supportedOn B x → A x = 0 → x = 0

private def restrictCoords (B : Finset (Fin d)) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if i ∈ B then x i else 0

private theorem restrictCoords_supported (B : Finset (Fin d)) (x : Fin d → ℝ) :
    supportedOn B (restrictCoords B x) := by
  intro i hi
  simp [restrictCoords, hi]

private theorem supported_sum_cols (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {B : Finset (Fin d)} {x : Fin d → ℝ} (hx : supportedOn B x) :
    A x = ∑ i ∈ B, x i • linCol A i := by
  have he : x = ∑ i ∈ B, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
    ext j
    rw [Finset.sum_apply]
    by_cases hj : j ∈ B
    · rw [Finset.sum_eq_single_of_mem j hj]
      · simp
      · intro i hi hij
        simp [Pi.single_apply, Ne.symm hij]
    · rw [hx j hj, Finset.sum_eq_zero]
      intro i hi
      have hji : j ≠ i := by
        intro h
        exact hj (h.symm ▸ hi)
      simp [Pi.single_apply, hji]
  calc
    A x = A (∑ i ∈ B, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) :=
      congrArg A he
    _ = _ := by simp [map_sum, linCol]

private theorem indep_empty (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) :
    independentOn A ∅ := by
  intro x hx _
  ext i
  exact hx i (by simp)

private theorem indep_singleton (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (i : Fin d) (hi : linCol A i ≠ 0) :
    independentOn A {i} := by
  intro x hx hA
  rw [supported_sum_cols A hx, Finset.sum_singleton] at hA
  have hxi : x i = 0 := (smul_eq_zero.mp hA).resolve_right hi
  ext j
  by_cases h : j = i
  · subst j
    exact hxi
  exact hx j (by simpa using h)

private theorem maximal_independent_spans
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {B : Finset (Fin d)} (hB : independentOn A B)
    (hmax : ∀ i, i ∉ B → ¬ independentOn A (insert i B)) :
    ∀ y, ∃ x, supportedOn B x ∧ A x = y := by
  classical
  have hcol : ∀ i, ∃ x, supportedOn B x ∧ A x = linCol A i := by
    intro i
    let e : Fin d → ℝ := Pi.single i 1
    by_cases hi : i ∈ B
    · refine ⟨e, ?_, rfl⟩
      intro j hj
      have hji : j ≠ i := by
        intro h
        exact hj (h.symm ▸ hi)
      simp [e, Pi.single_apply, hji]
    · have h := hmax i hi
      unfold independentOn at h
      push_neg at h
      obtain ⟨v, hv, hAv, hv0⟩ := h
      have hvi : v i ≠ 0 := by
        intro hvi
        apply hv0
        apply hB v _ hAv
        intro j hj
        by_cases hji : j = i
        · subst j
          exact hvi
        · exact hv j (by simp [hji, hj])
      refine ⟨e - (v i)⁻¹ • v, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst j
          simp [e, hvi]
        · have hvj := hv j (by simp [hji, hj])
          simp [e, Pi.single_apply, hji, hvj]
      · simp [map_sub, map_smul, hAv, e, linCol]
  choose u hu hAu using hcol
  intro y
  obtain ⟨x, rfl⟩ := hSurj y
  refine ⟨∑ i, x i • u i, ?_, ?_⟩
  · intro j hj
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [hu i j hj]
  · have hx : supportedOn Finset.univ x := by simp [supportedOn]
    rw [supported_sum_cols A hx]
    simp [map_sum, hAu]

private theorem supported_unique (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {B : Finset (Fin d)} (hB : independentOn A B) {x y : Fin d → ℝ}
    (hx : supportedOn B x) (hy : supportedOn B y) (he : A x = A y) :
    x = y := by
  apply sub_eq_zero.mp
  apply hB
  · intro i hi
    simp [hx i hi, hy i hi]
  · rw [map_sub, he, sub_self]

private theorem supported_inverse (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {B : Finset (Fin d)} (hB : independentOn A B)
    (hspan : ∀ y, ∃ x, supportedOn B x ∧ A x = y) :
    ∃ R : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ),
      (∀ y, supportedOn B (R y)) ∧ ∀ y, A (R y) = y := by
  choose f hf hAf using hspan
  let R : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := f
      map_add' := by
        intro x y
        apply supported_unique A hB (hf _)
        · intro i hi
          simp [hf x i hi, hf y i hi]
        · rw [map_add, hAf, hAf, hAf]
      map_smul' := by
        intro a x
        change f (a • x) = a • f x
        apply supported_unique A hB (hf _)
        · intro i hi
          simp [hf x i hi]
        · rw [map_smul, hAf, hAf] }
  exact ⟨R, hf, hAf⟩

private theorem column_basis_of_supported_inverse
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {B : Finset (Fin d)} (hB : independentOn A B)
    (R : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hR : ∀ y, supportedOn B (R y)) (hAR : ∀ y, A (R y) = y) :
    IsColumnBasis A B := by
  classical
  let extend : (B → ℝ) → Fin d → ℝ :=
    fun f i => if h : i ∈ B then f ⟨i, h⟩ else 0
  have hext : ∀ f, supportedOn B (extend f) := by
    intro f i hi
    simp [extend, hi]
  have hext' : ∀ (f : B → ℝ) (i : B), extend f i.1 = f i := by
    intro f i
    simp [extend, i.2]
  let F : (Fin r → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun y i => R y i.1
      map_add' := by
        intro x y
        ext i
        simp
      map_smul' := by
        intro a x
        ext i
        simp }
  have hinj : Function.Injective F := by
    intro x y h
    have he : R x = R y := by
      ext i
      by_cases hi : i ∈ B
      · exact congrFun h ⟨i, hi⟩
      · rw [hR x i hi, hR y i hi]
    rw [← hAR x, ← hAR y, he]
  have hsurj : Function.Surjective F := by
    intro f
    refine ⟨A (extend f), ?_⟩
    have he := supported_unique A hB (hR (A (extend f))) (hext f) (hAR _)
    ext i
    change R (A (extend f)) i.1 = f i
    rw [he, hext']
  refine ⟨?_, ?_⟩
  · have hdim := (LinearEquiv.ofBijective F ⟨hinj, hsurj⟩).finrank_eq
    simpa using hdim.symm
  · apply Fintype.linearIndependent_iff.mpr
    intro f hf i
    have hsum : ∑ j ∈ B, extend f j • linCol A j =
        ∑ j : B, f j • linCol A j.1 := by
      rw [← Finset.sum_attach]
      simp only [Finset.attach_eq_univ, hext']
    have hzero : extend f = 0 := by
      apply hB _ (hext f)
      rw [supported_sum_cols A (hext f), hsum]
      exact hf
    rw [← hext' f i, hzero]
    rfl

private theorem extend_column_basis
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (S : Finset (Fin d)) (hS : independentOn A S) :
    ∃ B : Finset (Fin d), S ⊆ B ∧ IsColumnBasis A B ∧
      ∃ R : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ),
        (∀ y, supportedOn B (R y)) ∧ ∀ y, A (R y) = y := by
  classical
  let F := Finset.univ.filter fun B : Finset (Fin d) => S ⊆ B ∧ independentOn A B
  have hSF : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hS⟩
  obtain ⟨B, hBF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨S, hSF⟩
  obtain ⟨hSB, hB⟩ := (Finset.mem_filter.mp hBF).2
  have hmax' : ∀ i, i ∉ B → ¬ independentOn A (insert i B) := by
    intro i hi hind
    have hmem : insert i B ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hSB.trans (Finset.subset_insert _ _), hind⟩
    have hle := hmax _ hmem
    rw [Finset.card_insert_of_notMem hi] at hle
    omega
  obtain ⟨R, hR, hAR⟩ := supported_inverse A hB
    (maximal_independent_spans A hSurj hB hmax')
  exact ⟨B, hSB, column_basis_of_supported_inverse A hB R hR hAR, R, hR, hAR⟩

private theorem base_center_mem
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c) :
    c ∈ Y := by
  obtain ⟨B, _, hB, _⟩ := extend_column_basis A hSurj ∅ (indep_empty A)
  have hz : (0 : Fin r → ℝ) ∈ basisBox A B := by
    refine ⟨0, ?_, ?_⟩
    · intro i _
      norm_num
    · simp
  simpa using hbase B hB 0 hz

private theorem carrier_nonempty
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ}
    (hc : c ∈ A '' interior (centeredCube d)) (hbase : BasisBoxContained A Y c) :
    (carrierBody A Y).Nonempty := by
  obtain ⟨z, hz, hAz⟩ := hc
  refine ⟨z, interior_subset hz, ?_⟩
  change A z ∈ Y
  rw [hAz]
  exact base_center_mem A hSurj hbase

private theorem col_segment_in_base
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c)
    (i : Fin d) (t : ℝ) (ht : |t| ≤ (1 / 2 : ℝ)) :
    c + t • linCol A i ∈ Y := by
  classical
  by_cases hi : linCol A i = 0
  · simpa [hi] using base_center_mem A hSurj hbase
  obtain ⟨B, hsub, hB, _⟩ :=
    extend_column_basis A hSurj {i} (indep_singleton A i hi)
  have hiB : i ∈ B := hsub (by simp)
  have hz : t • linCol A i ∈ basisBox A B := by
    refine ⟨Pi.single i t, ?_, ?_⟩
    · intro j _
      by_cases h : j = i
      · subst j
        simpa using ht
      · norm_num [Pi.single_apply, h]
    · rw [Finset.sum_eq_single_of_mem i hiB]
      · simp
      · intro j _ hji
        simp [Pi.single_apply, hji]
  simpa using hbase B hB _ hz

end Columns

section Rounding

variable {d r : ℕ}

private def agreesOff (T : Finset (Fin d)) (b v : Fin d → Bool) : Prop :=
  ∀ j, j ∉ T → v j = b j

private def adjustable (T : Finset (Fin d)) (q : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j =>
    if j ∈ T then |q j| < (1 / 2 : ℝ) else q j ≠ 0

private theorem mem_adjustable (T : Finset (Fin d)) (q : Fin d → ℝ) (j : Fin d) :
    j ∈ adjustable T q ↔
      if j ∈ T then |q j| < (1 / 2 : ℝ) else q j ≠ 0 := by
  simp [adjustable]

private def admissible (T : Finset (Fin d)) (i : Fin d) (δ : ℝ)
    (q : Fin d → ℝ) : Prop :=
  (∀ j, |q j| ≤ (1 / 2 : ℝ)) ∧
  (∀ j, j ∉ T → |q j| ≤ (1 / 2 : ℝ) - δ) ∧
  (∀ j, j ∉ T → j ≠ i → q j = 0)

private theorem adjustment_time {x v : ℝ} (P : Prop) [Decidable P]
    (hv : v ≠ 0)
    (hx : if P then |x| < (1 / 2 : ℝ) else x ≠ 0)
    (hdir : ¬ P → x * v ≤ 0) :
    ∃ t : ℝ, 0 < t ∧
      (if P then |x + t * v| = (1 / 2 : ℝ) else x + t * v = 0) := by
  by_cases hP : P
  · rw [if_pos hP] at hx
    obtain ⟨hl, hu⟩ := abs_lt.mp hx
    rcases lt_or_gt_of_ne hv with hn | hp
    · refine ⟨(-(1 / 2 : ℝ) - x) / v,
        div_pos_of_neg_of_neg (sub_neg.mpr hl) hn, ?_⟩
      rw [if_pos hP, div_mul_cancel₀ _ hv, add_comm x, sub_add_cancel]
      norm_num
    · refine ⟨((1 / 2 : ℝ) - x) / v, div_pos (sub_pos.mpr hu) hp, ?_⟩
      rw [if_pos hP, div_mul_cancel₀ _ hv, add_comm x, sub_add_cancel]
      norm_num
  · rw [if_neg hP] at hx
    have hneg : x * v < 0 := lt_of_le_of_ne (hdir hP) (mul_ne_zero hx hv)
    refine ⟨-x / v, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hv with hn | hp
      · have hx' : 0 < x := by
          by_contra! h
          exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h hn.le)) hneg
        exact div_pos_of_neg_of_neg (neg_neg_of_pos hx') hn
      · have hx' : x < 0 := by
          by_contra! h
          exact (not_lt_of_ge (mul_nonneg h hp.le)) hneg
        exact div_pos (neg_pos.mpr hx') hp
    · rw [if_neg hP, div_mul_cancel₀ _ hv, add_neg_cancel]

private theorem adjustment_bound {x v s t M : ℝ}
    (hx : |x| ≤ M) (ht : |x + t * v| ≤ M)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    |x + s * v| ≤ M := by
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨htl, htu⟩ := abs_le.mp ht
  rcases le_total 0 v with hv | hv
  · have h₁ := mul_nonneg hs hv
    have h₂ := mul_le_mul_of_nonneg_right hst hv
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos hs hv
    have h₂ := mul_le_mul_of_nonpos_right hst hv
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem oriented_kernel
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (S : Finset (Fin d)) (i : Fin d) (x : ℝ)
    (h : ¬ independentOn A S) :
    ∃ v, supportedOn S v ∧ A v = 0 ∧ v ≠ 0 ∧ x * v i ≤ 0 := by
  classical
  unfold independentOn at h
  push_neg at h
  obtain ⟨v, hv, hAv, hv0⟩ := h
  rcases le_total (x * v i) 0 with hn | hp
  · exact ⟨v, hv, hAv, hv0, hn⟩
  · refine ⟨-v, ?_, by simp [hAv], neg_ne_zero.mpr hv0, ?_⟩
    · intro j hj
      simp [hv j hj]
    · rw [Pi.neg_apply, mul_neg]
      exact neg_nonpos.mpr hp

private theorem reduce_adjustable
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (T : Finset (Fin d)) (i : Fin d) (δ : ℝ)
    (q : Fin d → ℝ) (hq : admissible T i δ q)
    (hdep : ¬ independentOn A (adjustable T q)) :
    ∃ p : Fin d → ℝ, admissible T i δ p ∧ A p = A q ∧
      (∀ j, j ∉ adjustable T q → p j = q j) ∧
      adjustable T p ⊆ adjustable T q ∧
      (adjustable T p).card < (adjustable T q).card := by
  classical
  obtain ⟨v, hv, hAv, hv0, hdir⟩ :=
    oriented_kernel A (adjustable T q) i (q i) hdep
  let S := Finset.univ.filter fun j => v j ≠ 0
  have hmem : ∀ j, j ∈ S ↔ v j ≠ 0 := by
    intro j
    simp [S]
  have hne : S.Nonempty := by
    by_contra hem
    apply hv0
    ext j
    change v j = 0
    by_contra hj
    exact hem ⟨j, (hmem j).mpr hj⟩
  have hsubS : S ⊆ adjustable T q := by
    intro j hj
    by_contra hn
    exact (hmem j).mp hj (hv j hn)
  have htimes : ∀ j : Fin d, ∃ t : ℝ, j ∈ S → 0 < t ∧
      (if j ∈ T then |q j + t * v j| = (1 / 2 : ℝ)
       else q j + t * v j = 0) := by
    intro j
    by_cases hj : j ∈ S
    · have hor : j ∉ T → q j * v j ≤ 0 := by
        intro hjT
        by_cases hji : j = i
        · subst j
          exact hdir
        · rw [hq.2.2 j hjT hji, zero_mul]
      obtain ⟨t, ht⟩ := adjustment_time (x := q j) (v := v j) (j ∈ T)
        ((hmem j).mp hj) ((mem_adjustable T q j).mp (hsubS hj)) hor
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose t ht using htimes
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S t hne
  let p := q + t k • v
  have hpj : ∀ j, p j = q j + t k * v j := fun _ => rfl
  have hfix : ∀ j, j ∉ adjustable T q → p j = q j := by
    intro j hj
    rw [hpj, hv j hj, mul_zero, add_zero]
  have hb : ∀ j, |p j| ≤ (if j ∈ T then (1 / 2 : ℝ) else |q j|) := by
    intro j
    have hx : |q j| ≤ (if j ∈ T then (1 / 2 : ℝ) else |q j|) := by
      split
      · exact hq.1 j
      · exact le_rfl
    rw [hpj]
    by_cases hs : j ∈ S
    · have he := (ht j hs).2
      refine adjustment_bound hx ?_ (ht k hk).1.le (hmin j hs)
      by_cases hj : j ∈ T
      · rw [if_pos hj] at he ⊢
        exact he.le
      · rw [if_neg hj] at he ⊢
        rw [he, abs_zero]
        exact abs_nonneg _
    · have hz : v j = 0 := by simpa [S] using hs
      rwa [hz, mul_zero, add_zero]
  have hp : admissible T i δ p := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      apply (hb j).trans
      split
      · exact le_rfl
      · exact hq.1 j
    · intro j hj
      have h := hb j
      rw [if_neg hj] at h
      exact h.trans (hq.2.1 j hj)
    · intro j hj hji
      have he := hq.2.2 j hj hji
      have hn : j ∉ adjustable T q := by
        simp [mem_adjustable, hj, he]
      exact (hfix j hn).trans he
  have hsub : adjustable T p ⊆ adjustable T q := by
    intro j hj
    by_contra hn
    rw [mem_adjustable, hfix j hn] at hj
    exact hn ((mem_adjustable T q j).mpr hj)
  have hk' : k ∉ adjustable T p := by
    intro h
    have he := (ht k hk).2
    rw [mem_adjustable, hpj] at h
    by_cases hkt : k ∈ T
    · rw [if_pos hkt] at h he
      exact (ne_of_lt h) he
    · rw [if_neg hkt] at h he
      exact h he
  refine ⟨p, hp, by simp [p, hAv], hfix, hsub, ?_⟩
  exact Finset.card_lt_card ⟨hsub, fun h => hk' (h (hsubS hk))⟩

private theorem adjust_to_independent
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    (T : Finset (Fin d)) (i : Fin d) (δ : ℝ)
    (q : Fin d → ℝ) (hq : admissible T i δ q) :
    ∃ p : Fin d → ℝ, admissible T i δ p ∧ A p = A q ∧
      (∀ j, j ∉ adjustable T q → p j = q j) ∧
      independentOn A (adjustable T p) := by
  classical
  generalize hn : (adjustable T q).card = n
  induction n using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    by_cases hind : independentOn A (adjustable T q)
    · exact ⟨q, hq, rfl, fun _ _ => rfl, hind⟩
    obtain ⟨p, hp, hAp, hfix, hsub, hlt⟩ :=
      reduce_adjustable A T i δ q hq hind
    have hlt' : (adjustable T p).card < n := by
      rw [← hn]
      exact hlt
    obtain ⟨z, hz, hAz, hzfix, hzind⟩ :=
      ih (adjustable T p).card hlt' p hp rfl
    refine ⟨z, hz, hAz.trans hAp, ?_, hzind⟩
    intro j hj
    exact (hzfix j (fun h => hj (hsub h))).trans (hfix j hj)

private theorem scalar_round (x β : ℝ) (hx : |x| ≤ (1 / 2 : ℝ))
    (hβ : |β| < (1 / 2 : ℝ)) :
    ∃ b : Bool,
      |x + β - (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ))| ≤ (1 / 2 : ℝ) ∧
      (|x| = (1 / 2 : ℝ) →
        (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = x) := by
  have hx' := abs_le.mp hx
  have hβ' := abs_lt.mp hβ
  by_cases h : 0 ≤ x + β
  · refine ⟨true, ?_, ?_⟩
    · simp only [if_true]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro he
      have hxp : 0 ≤ x := by
        by_contra hn
        rw [abs_of_neg (lt_of_not_ge hn)] at he
        linarith
      rw [abs_of_nonneg hxp] at he
      simpa using he.symm
  · refine ⟨false, ?_, ?_⟩
    · simp only [Bool.false_eq_true, if_false]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro he
      have hxn : x ≤ 0 := by
        by_contra hn
        rw [abs_of_pos (lt_of_not_ge hn)] at he
        linarith
      rw [abs_of_nonpos hxn] at he
      simp only [Bool.false_eq_true, if_false]
      linarith

private theorem rounded_coordinates
    (T B : Finset (Fin d)) (b : Fin d → Bool) (i : Fin d) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ (1 / 2 : ℝ))
    (p β : Fin d → ℝ) (hp : admissible T i δ p)
    (hB : adjustable T p ⊆ B) (hβ : supportedOn B β)
    (hsmall : ∀ j, |β j| < δ) :
    ∃ v : Fin d → Bool, agreesOff T b v ∧
      (∀ j ∈ T, |p j| = (1 / 2 : ℝ) → centeredCorner v j = p j) ∧
      supportedOn B (p + β - restrictCoords T (centeredCorner v)) ∧
      ∀ j, |(p + β - restrictCoords T (centeredCorner v)) j| ≤ (1 / 2 : ℝ) := by
  classical
  have hround : ∀ j, ∃ a : Bool,
      |p j + β j - (if a then (1 / 2 : ℝ) else -(1 / 2 : ℝ))| ≤ (1 / 2 : ℝ) ∧
      (|p j| = (1 / 2 : ℝ) →
        (if a then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) = p j) :=
    fun j => scalar_round (p j) (β j) (hp.1 j) ((hsmall j).trans_le hδ')
  choose a ha ha' using hround
  let v : Fin d → Bool := fun j => if j ∈ T then a j else b j
  have hv : agreesOff T b v := by
    intro j hj
    simp [v, hj]
  have hfix : ∀ j ∈ T, |p j| = (1 / 2 : ℝ) → centeredCorner v j = p j := by
    intro j hj he
    simpa [centeredCorner, v, hj] using ha' j he
  refine ⟨v, hv, hfix, ?_, ?_⟩
  · intro j hj
    have hna : j ∉ adjustable T p := fun h => hj (hB h)
    have hzero := hβ j hj
    by_cases hjT : j ∈ T
    · have hge : (1 / 2 : ℝ) ≤ |p j| := by
        simpa [mem_adjustable, hjT] using hna
      have he := hfix j hjT (le_antisymm (hp.1 j) hge)
      simp [restrictCoords, hjT, hzero, he]
    · have hp0 : p j = 0 := by
        simpa [mem_adjustable, hjT] using hna
      simp [restrictCoords, hjT, hzero, hp0]
  · intro j
    by_cases hjT : j ∈ T
    · simpa [restrictCoords, centeredCorner, v, hjT] using ha j
    · simp only [Pi.sub_apply, Pi.add_apply, restrictCoords, if_neg hjT, sub_zero]
      exact (abs_add_le _ _).trans (by linarith [hp.2.1 j hjT, hsmall j])

private theorem cube_hull_corners (x : Fin d → ℝ) (hx : x ∈ centeredCube d) :
    x ∈ convexHull ℝ (Set.range (@centeredCorner d)) := by
  classical
  let S := convexHull ℝ (Set.range (@centeredCorner d))
  have h : ∀ T : Finset (Fin d), ∀ y ∈ centeredCube d,
      (∀ j, j ∉ T → |y j| = (1 / 2 : ℝ)) → y ∈ S := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro y hy hfix
      let v : Fin d → Bool := fun j => decide (0 ≤ y j)
      apply subset_convexHull ℝ _
      refine ⟨v, ?_⟩
      ext j
      have h := hfix j (by simp)
      by_cases hj : 0 ≤ y j
      · rw [abs_of_nonneg hj] at h
        simpa [centeredCorner, v, hj] using h.symm
      · rw [abs_of_neg (lt_of_not_ge hj)] at h
        simp [centeredCorner, v, hj]
        linarith
    | @insert i T hi ih =>
      intro y hy hfix
      let u := Function.update y i (-(1 / 2 : ℝ))
      let v := Function.update y i (1 / 2 : ℝ)
      have hu : u ∈ S := by
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            norm_num [u]
          · simpa [u, hj] using hy j
        · intro j hj
          by_cases hji : j = i
          · subst j
            norm_num [u]
          · simpa [u, hji] using hfix j (by simp [hji, hj])
      have hv : v ∈ S := by
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            norm_num [v]
          · simpa [v, hj] using hy j
        · intro j hj
          by_cases hji : j = i
          · subst j
            norm_num [v]
          · simpa [v, hji] using hfix j (by simp [hji, hj])
      have hyi := hy i
      have he : (1 / 2 - y i) • u + (1 / 2 + y i) • v = y := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [u, v]
          ring
        · simp [u, v, hj]
          ring
      rw [← he]
      exact convex_convexHull ℝ _ hu hv
        (by linarith [hyi.2]) (by linarith [hyi.1]) (by ring)
  exact h Finset.univ x hx (by simp)

private theorem finite_basis_hull
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ))
    {Y : Set (Fin r → ℝ)} {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c) :
    ∃ P : Finset (Fin r → ℝ), (P : Set (Fin r → ℝ)) ⊆ Y ∧
      ∀ B, IsColumnBasis A B → ∀ e : Fin d → ℝ, supportedOn B e →
        (∀ j, |e j| ≤ (1 / 2 : ℝ)) →
          c + A e ∈ convexHull ℝ (P : Set (Fin r → ℝ)) := by
  classical
  let F : {B : Finset (Fin d) // IsColumnBasis A B} × (Fin d → Bool) → Fin r → ℝ :=
    fun p => c + A (restrictCoords p.1.1 (centeredCorner p.2))
  let P := Finset.univ.image F
  refine ⟨P, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨B, v⟩, _, rfl⟩ := Finset.mem_image.mp hy
    let e := restrictCoords B.1 (centeredCorner v)
    have he : A e ∈ basisBox A B.1 := by
      refine ⟨e, ?_, supported_sum_cols A (restrictCoords_supported _ _)⟩
      intro i hi
      simpa [e, restrictCoords, hi] using (centeredCorner_abs v i).le
    change c + A e ∈ Y
    simpa using hbase B.1 B.2 _ he
  · intro B hB e he hbound
    let S := {x : Fin d → ℝ |
      c + A (restrictCoords B x) ∈ convexHull ℝ (P : Set (Fin r → ℝ))}
    have hS : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      change c + A (restrictCoords B (a • x + b • y)) ∈
        convexHull ℝ (P : Set (Fin r → ℝ))
      have hlin : restrictCoords B (a • x + b • y) =
          a • restrictCoords B x + b • restrictCoords B y := by
        ext j
        by_cases hj : j ∈ B <;> simp [restrictCoords, hj]
      have heq : c + A (restrictCoords B (a • x + b • y)) =
          a • (c + A (restrictCoords B x)) + b • (c + A (restrictCoords B y)) := by
        rw [hlin, map_add, map_smul, map_smul, show b = 1 - a by linarith]
        module
      rw [heq]
      exact convex_convexHull ℝ _ hx hy ha hb hab
    have hsub : Set.range (@centeredCorner d) ⊆ S := by
      rintro _ ⟨v, rfl⟩
      apply subset_convexHull ℝ _
      exact Finset.mem_image.mpr ⟨(⟨B, hB⟩, v), Finset.mem_univ _, rfl⟩
    have hcub : e ∈ centeredCube d := fun j => abs_le.mp (hbound j)
    have hmem : e ∈ S := convexHull_min hsub hS (cube_hull_corners e hcub)
    have heq : restrictCoords B e = e := by
      ext j
      by_cases hj : j ∈ B
      · simp [restrictCoords, hj]
      · simp [restrictCoords, hj, he j hj]
    change c + A (restrictCoords B e) ∈ convexHull ℝ (P : Set (Fin r → ℝ)) at hmem
    rwa [heq] at hmem

private theorem small_common_shift
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c)
    (D : (Fin d → Bool) → Fin d → ℝ)
    (hD : ∀ v, IsStrictlyInwardAtCorner v (D v))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ u : Fin d → ℝ,
      (∀ v, IsStrictlyInwardAtCorner v (D v + u)) ∧
      (∀ S, independentOn A S →
        ∃ B, S ⊆ B ∧ IsColumnBasis A B ∧
          ∃ β : Fin d → ℝ, supportedOn B β ∧ A β = A u ∧ ∀ j, |β j| < δ) ∧
      ∀ y ∈ Y, ∀ v, ∀ B, IsColumnBasis A B → ∀ e : Fin d → ℝ,
        supportedOn B e → (∀ j, |e j| ≤ (1 / 2 : ℝ)) →
        y + A (D v + u) = c + A e →
        ∀ t : ℝ, 0 < t → t < 1 → y + t • A (D v + u) ∈ interior Y := by
  classical
  obtain ⟨P, hP, hPhull⟩ := finite_basis_hull A hbase
  let I := {S : Finset (Fin d) // independentOn A S}
  have hext : ∀ S : I, ∃ B, S.1 ⊆ B ∧ IsColumnBasis A B ∧
      ∃ R : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ),
        (∀ y, supportedOn B (R y)) ∧ ∀ y, A (R y) = y :=
    fun S => extend_column_basis A hSurj S.1 S.2
  choose B hSB hB R hR hAR using hext
  let S₀ : I := ⟨∅, indep_empty A⟩
  let U := R S₀
  have hAU : ∀ w, A (U w) = w := hAR S₀
  have hsmall : ∀ᶠ w in 𝓝 (0 : Fin r → ℝ), ∀ S : I, ∀ j, |R S w j| < δ := by
    apply Filter.eventually_all.mpr
    intro S
    apply Filter.eventually_all.mpr
    intro j
    have hf : Continuous (fun w => |R S w j|) :=
      ((continuous_apply j).comp (R S).continuous_of_finiteDimensional).abs
    exact hf.continuousAt (gt_mem_nhds (by simpa using hδ))
  have hin : ∀ᶠ w in 𝓝 (0 : Fin r → ℝ),
      ∀ v, IsStrictlyInwardAtCorner v (D v + U w) := by
    apply Filter.eventually_all.mpr
    intro v
    unfold IsStrictlyInwardAtCorner
    apply Filter.eventually_all.mpr
    intro j
    have hf : Continuous (fun w => (D v + U w) j) :=
      (continuous_apply j).comp
        (continuous_const.add U.continuous_of_finiteDimensional)
    have hs := hD v j
    cases hv : v j
    · simp only [hv, Bool.false_eq_true, if_false] at hs ⊢
      exact hf.continuousAt (lt_mem_nhds (by simpa using hs))
    · simp only [hv, if_true] at hs ⊢
      exact hf.continuousAt (gt_mem_nhds (by simpa using hs))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hsmall.and hin)
  let L := Finset.univ.image fun v => A (D v)
  obtain ⟨w, hw, hgeneric⟩ := generic_finite_hull hYconv hYint P hP L ε hε
  obtain ⟨hwsmall, hwin⟩ := hball (show w ∈ Metric.ball (0 : Fin r → ℝ) ε by
    simpa [Metric.mem_ball] using hw)
  refine ⟨U w, hwin, ?_, ?_⟩
  · intro S hS
    let s : I := ⟨S, hS⟩
    exact ⟨B s, hSB s, hB s, R s w, hR s w, (hAR s w).trans (hAU w).symm,
      hwsmall s⟩
  · intro y hy v C hC e he hbound heq t ht ht1
    have hL : A (D v) ∈ L :=
      Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    have hz : y + A (D v) + w ∈ convexHull ℝ (P : Set (Fin r → ℝ)) := by
      rw [map_add, hAU, ← add_assoc] at heq
      rw [heq]
      exact hPhull C hC e he hbound
    rw [map_add, hAU]
    exact hgeneric y hy _ hL hz t ht ht1

private theorem round_group
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c)
    (T : Finset (Fin d)) (b : Fin d → Bool) (i : Fin d)
    (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ (1 / 2 : ℝ))
    (z p : Fin d → ℝ) (hz : A z = c)
    (hD : ∀ v, agreesOff T b v →
      IsStrictlyInwardAtCorner v (z + p - restrictCoords T (centeredCorner v)))
    (X : Set (Fin d → ℝ)) (hX : X ⊆ carrierBody A Y)
    (hq : ∀ x ∈ X, admissible T i δ (x + p))
    (htail : ∀ j ∈ T, p j = 0)
    (hhead : ∀ x ∈ X, ∀ j, j ∉ T → |x j| = (1 / 2 : ℝ) →
      centeredCorner b j = x j) :
    ∃ w : (Fin d → Bool) → Fin d → ℝ,
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      ∀ x ∈ X, ∃ v, agreesOff T b v ∧ serves (carrierBody A Y) (w v) x := by
  classical
  let D : (Fin d → Bool) → Fin d → ℝ := fun v =>
    if agreesOff T b v then z + p - restrictCoords T (centeredCorner v)
    else -centeredCorner v
  have hDin : ∀ v, IsStrictlyInwardAtCorner v (D v) := by
    intro v
    by_cases hv : agreesOff T b v
    · simpa [D, hv] using hD v hv
    · simpa [D, hv] using inward_neg_corner v
  obtain ⟨u, hu, hcoeff, hgeneric⟩ :=
    small_common_shift A hSurj hYconv hYint hbase D hDin δ hδ
  refine ⟨fun v => D v + u, hu, ?_⟩
  intro x hx
  obtain ⟨a, ha, hAa, hafix, hind⟩ :=
    adjust_to_independent A T i δ (x + p) (hq x hx)
  obtain ⟨B, hB, hbas, β, hβ, hAβ, hβsmall⟩ :=
    hcoeff (adjustable T a) hind
  obtain ⟨v, hv, hvfix, hsupp, hbound⟩ :=
    rounded_coordinates T B b i δ hδ hδ' a β ha hB hβ hβsmall
  refine ⟨v, hv, serves_of_image_segment A Y (hX hx).1 (hu v) ?_ ?_⟩
  · intro j hj
    by_cases hjT : j ∈ T
    · have he : (x + p) j = x j := by simp [htail j hjT]
      have hn : j ∉ adjustable T (x + p) := by
        simp [mem_adjustable, hjT, he, hj]
      have haj : a j = x j := (hafix j hn).trans he
      exact (hvfix j hjT (by rw [haj, hj])).trans haj
    · have h := hhead x hx j hjT hj
      simpa [centeredCorner, hv j hjT] using h
  · apply hgeneric (A x) (hX hx).2 v B hbas _ hsupp hbound
    have he : D v = z + p - restrictCoords T (centeredCorner v) := by
      simp [D, hv]
    rw [he, map_add, map_sub, map_add, hz, map_sub, map_add, hAa, hAβ, map_add]
    abel

end Rounding

section Departure

variable {d r : ℕ}

private def faceValue (a : Bool) : ℝ :=
  if a then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

private def faceGap (a : Bool) (s : ℝ) : ℝ :=
  if a then 1 / 2 - s else 1 / 2 + s

private theorem gap_positive {a : Bool} {s : ℝ}
    (hs : |s| ≤ (1 / 2 : ℝ)) (hne : s ≠ faceValue a) :
    0 < faceGap a s := by
  have h := abs_le.mp hs
  cases a
  · change s ≠ -(1 / 2 : ℝ) at hne
    change 0 < 1 / 2 + s
    linarith [lt_of_le_of_ne h.1 (Ne.symm hne)]
  · change s ≠ (1 / 2 : ℝ) at hne
    change 0 < 1 / 2 - s
    exact sub_pos.mpr (lt_of_le_of_ne h.2 hne)

private theorem uniform_gap (X : Set (Fin d → ℝ)) (hX : IsCompact X)
    (i : Fin d) (a : Bool) (hpos : ∀ x ∈ X, 0 < faceGap a (x i)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (1 / 4 : ℝ) ∧ ∀ x ∈ X, 2 * δ ≤ faceGap a (x i) := by
  by_cases hne : X.Nonempty
  · have hf : Continuous (fun x : Fin d → ℝ => faceGap a (x i)) := by
      cases a <;> simp [faceGap] <;> fun_prop
    obtain ⟨x, hx, hmin⟩ := hX.exists_isMinOn hne hf.continuousOn
    refine ⟨min (1 / 4) (faceGap a (x i) / 2),
      lt_min (by norm_num) (half_pos (hpos x hx)), min_le_left _ _, ?_⟩
    intro y hy
    have hle : faceGap a (x i) ≤ faceGap a (y i) := hmin hy
    linarith [min_le_right (1 / 4 : ℝ) (faceGap a (x i) / 2)]
  · exact ⟨1 / 4, by norm_num, le_rfl, fun x hx => (hne ⟨x, hx⟩).elim⟩

private theorem depart_one_group
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c)
    (T : Finset (Fin d)) (b : Fin d → Bool) (i : Fin d) (hi : i ∈ T) (a : Bool)
    (hpre : ∀ δ : ℝ, 0 < δ → ∃ z ∈ interior (centeredCube d),
      A z = c ∧ (if a then z i else -z i) > -δ)
    (X : Set (Fin d → ℝ)) (hXcomp : IsCompact X) (hX : X ⊆ carrierBody A Y)
    (hprev : ∀ x ∈ X, ∀ j, j ∉ T → x j = centeredCorner b j)
    (hgap : ∀ x ∈ X, x i ≠ faceValue a) :
    ∃ w : (Fin d → Bool) → Fin d → ℝ,
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      ∀ x ∈ X, ∃ v, agreesOff T b v ∧ v i = !a ∧
        serves (carrierBody A Y) (w v) x := by
  classical
  obtain ⟨δ, hδ, hδ', hsep⟩ := uniform_gap X hXcomp i a
    (fun x hx => gap_positive (cube_abs (hX hx).1 i) (hgap x hx))
  obtain ⟨z, hz, hAz, hzi⟩ := hpre δ hδ
  let S := T.erase i
  let b' := Function.update b i (!a)
  let p : Fin d → ℝ := fun j =>
    if j = i then (if a then δ else -δ)
    else if j ∈ T then 0 else -centeredCorner b j
  have htail : ∀ j ∈ S, p j = 0 := by
    intro j hj
    obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
    simp [p, hji, hjT]
  have hpi : p i = (if a then δ else -δ) := by simp [p]
  have hpout : ∀ j, j ∉ T → p j = -centeredCorner b j := by
    intro j hj
    have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
    simp [p, hji, hj]
  have hvi : ∀ v, agreesOff S b' v → v i = !a := by
    intro v hv
    simpa [b'] using hv i (by simp [S])
  have hvout : ∀ v, agreesOff S b' v → agreesOff T b v := by
    intro v hv j hj
    have hji : j ≠ i := fun he => hj (he.symm ▸ hi)
    simpa [b', hji] using hv j (by simp [S, hj])
  have hD : ∀ v, agreesOff S b' v →
      IsStrictlyInwardAtCorner v (z + p - restrictCoords S (centeredCorner v)) := by
    intro v hv j
    by_cases hji : j = i
    · subst j
      have h := hvi v hv
      cases a <;> simp [h, restrictCoords, S, hpi] at hzi ⊢ <;> linarith
    · have he : (z + p - restrictCoords S (centeredCorner v)) j =
          (z - centeredCorner v) j := by
        by_cases hj : j ∈ T
        · have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, hj⟩
          simp [restrictCoords, hjS, htail j hjS]
        · have hjS : j ∉ S := by simp [S, hj]
          simp [restrictCoords, hjS, hpout j hj, centeredCorner, hvout v hv j hj,
            sub_eq_add_neg]
      rw [he]
      exact inward_sub_corner hz v j
  have hzero : ∀ x ∈ X, ∀ j, j ∉ S → j ≠ i → (x + p) j = 0 := by
    intro x hx j hj hji
    have hjT : j ∉ T := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
    simp [hpout j hjT, hprev x hx j hjT]
  have hslack : ∀ x ∈ X, ∀ j, j ∉ S →
      |(x + p) j| ≤ (1 / 2 : ℝ) - δ := by
    intro x hx j hj
    by_cases hji : j = i
    · subst j
      have hxi := abs_le.mp (cube_abs (hX hx).1 i)
      have hg := hsep x hx
      rw [Pi.add_apply, hpi]
      cases a <;> simp [faceGap] at hg ⊢ <;>
        apply abs_le.mpr <;> constructor <;> linarith
    · rw [hzero x hx j hj hji, abs_zero]
      linarith
  have hq : ∀ x ∈ X, admissible S i δ (x + p) := by
    intro x hx
    refine ⟨?_, hslack x hx, hzero x hx⟩
    intro j
    by_cases hj : j ∈ S
    · simpa [htail j hj] using cube_abs (hX hx).1 j
    · linarith [hslack x hx j hj]
  have hhead : ∀ x ∈ X, ∀ j, j ∉ S → |x j| = (1 / 2 : ℝ) →
      centeredCorner b' j = x j := by
    intro x hx j hj he
    by_cases hji : j = i
    · subst j
      have hne := hgap x hx
      have hcases : x i = 1 / 2 ∨ x i = -(1 / 2 : ℝ) := by
        rcases le_total 0 (x i) with h | h
        · rw [abs_of_nonneg h] at he
          exact Or.inl he
        · rw [abs_of_nonpos h] at he
          exact Or.inr (by linarith)
      cases a
      · change x i ≠ -(1 / 2 : ℝ) at hne
        simpa [centeredCorner, b'] using (hcases.resolve_right hne).symm
      · change x i ≠ (1 / 2 : ℝ) at hne
        simpa [centeredCorner, b'] using (hcases.resolve_left hne).symm
    · have hjT : j ∉ T := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
      simpa [centeredCorner, b', hji] using (hprev x hx j hjT).symm
  obtain ⟨w, hw, hwX⟩ := round_group A hSurj hYconv hYint hbase S b' i δ hδ
    (by linarith) z p hAz hD X hX hq htail hhead
  refine ⟨w, hw, ?_⟩
  intro x hx
  obtain ⟨v, hv, hs⟩ := hwX x hx
  exact ⟨v, hvout v hv, hvi v hv, hs⟩

private theorem depart_induction
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c)
    (fix : Fin d → Option Bool)
    (hfix : ∀ i b, fix i = some b →
      ∀ δ : ℝ, 0 < δ → ∃ z ∈ interior (centeredCube d),
        A z = c ∧ (if b then z i else -z i) > -δ)
    (T : Finset (Fin d)) (b : Fin d → Bool)
    (hfixed : ∀ j, j ∉ T → fix j = some (b j))
    (X : Set (Fin d → ℝ)) (hXcomp : IsCompact X) (hX : X ⊆ carrierBody A Y)
    (hprev : ∀ x ∈ X, ∀ j, j ∉ T → x j = centeredCorner b j)
    (hdisj : Disjoint X (centeredCubeFace fix)) :
    ∃ w : (Fin d → Bool) → Fin d → ℝ,
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      ∀ x ∈ X, ∃ v, agreesOff T b v ∧ ¬ cornerOnFace fix v ∧
        serves (carrierBody A Y) (w v) x := by
  classical
  generalize hn : T.card = n
  induction n using Nat.strong_induction_on generalizing T b X with
  | ind n ih =>
    by_cases hex : ∃ i ∈ T, ∃ a, fix i = some a
    · obtain ⟨i, hi, a, hia⟩ := hex
      let S := T.erase i
      let b' := Function.update b i a
      let X' := X ∩ {x : Fin d → ℝ | x i = faceValue a}
      have hcard : S.card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hi
      have hfixed' : ∀ j, j ∉ S → fix j = some (b' j) := by
        intro j hj
        by_cases hji : j = i
        · subst j
          simpa [b'] using hia
        · have hjT : j ∉ T := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
          simpa [b', hji] using hfixed j hjT
      have hX'comp : IsCompact X' := hXcomp.inter_right
        (isClosed_eq (continuous_apply i) continuous_const)
      have hX' : X' ⊆ carrierBody A Y := fun _ hx => hX hx.1
      have hprev' : ∀ x ∈ X', ∀ j, j ∉ S → x j = centeredCorner b' j := by
        intro x hx j hj
        by_cases hji : j = i
        · subst j
          simpa [centeredCorner, b', faceValue] using hx.2
        · have hjT : j ∉ T := fun h => hj (Finset.mem_erase.mpr ⟨hji, h⟩)
          simpa [centeredCorner, b', hji] using hprev x hx.1 j hjT
      have hdisj' : Disjoint X' (centeredCubeFace fix) :=
        hdisj.mono_left Set.inter_subset_left
      obtain ⟨w₁, hw₁, hserve₁⟩ :=
        ih S.card hcard (T := S) (b := b') (X := X')
          hfixed' hX'comp hX' hprev' hdisj' rfl
      let V := {x | ∃ v, agreesOff S b' v ∧ ¬ cornerOnFace fix v ∧
        serves (carrierBody A Y) (w₁ v) x}
      have hV : IsOpen V := by
        apply isOpen_iff_mem_nhds.mpr
        rintro x ⟨v, hv, hn, hs⟩
        have hopen := serves_open (carrierBody A Y) (w₁ v)
        filter_upwards [hopen.mem_nhds hs] with y hy
        exact ⟨v, hv, hn, hy⟩
      let X₂ := X \ V
      have hX₂comp : IsCompact X₂ := hXcomp.inter_right hV.isClosed_compl
      have hX₂ : X₂ ⊆ carrierBody A Y := fun _ hx => hX hx.1
      have hprev₂ : ∀ x ∈ X₂, ∀ j, j ∉ T → x j = centeredCorner b j :=
        fun x hx => hprev x hx.1
      have hgap : ∀ x ∈ X₂, x i ≠ faceValue a := by
        intro x hx he
        exact hx.2 (hserve₁ x ⟨hx.1, he⟩)
      obtain ⟨w₂, hw₂, hserve₂⟩ := depart_one_group A hSurj hYconv hYint hbase
        T b i hi a (hfix i a hia) X₂ hX₂comp hX₂ hprev₂ hgap
      let w : (Fin d → Bool) → Fin d → ℝ :=
        fun v => if v i = a then w₁ v else w₂ v
      refine ⟨w, ?_, ?_⟩
      · intro v
        by_cases hv : v i = a
        · simpa [w, hv] using hw₁ v
        · simpa [w, hv] using hw₂ v
      · intro x hx
        by_cases hxV : x ∈ V
        · obtain ⟨v, hv, hnface, hs⟩ := hxV
          have hvi : v i = a := by simpa [b'] using hv i (by simp [S])
          have hvT : agreesOff T b v := by
            intro j hj
            have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
            simpa [b', hji] using hv j (by simp [S, hj])
          exact ⟨v, hvT, hnface, by simpa [w, hvi] using hs⟩
        · obtain ⟨v, hv, hvi, hs⟩ := hserve₂ x ⟨hx, hxV⟩
          have hne : v i ≠ a := by rw [hvi]; cases a <;> decide
          have hnface : ¬ cornerOnFace fix v := fun h => hne (h i a hia)
          exact ⟨v, hv, hnface, by simpa [w, hne] using hs⟩
    · refine ⟨fun v => -centeredCorner v, inward_neg_corner, ?_⟩
      intro x hx
      exfalso
      apply Set.disjoint_left.mp hdisj hx
      refine ⟨(hX hx).1, ?_⟩
      intro j a hja
      have hj : j ∉ T := fun hj => hex ⟨j, hj, a, hja⟩
      have he : b j = a := Option.some.inj ((hfixed j hj).symm.trans hja)
      simpa [centeredCorner, he] using hprev x hx j hj

private theorem depart_all
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    {Y : Set (Fin r → ℝ)} (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    {c : Fin r → ℝ} (hbase : BasisBoxContained A Y c)
    (fix : Fin d → Option Bool)
    (hfix : ∀ i b, fix i = some b →
      ∀ δ : ℝ, 0 < δ → ∃ z ∈ interior (centeredCube d),
        A z = c ∧ (if b then z i else -z i) > -δ)
    (X : Set (Fin d → ℝ)) (hXcomp : IsCompact X) (hX : X ⊆ carrierBody A Y)
    (hdisj : Disjoint X (centeredCubeFace fix)) :
    ∃ w : {v : Fin d → Bool // ¬ cornerOnFace fix v} → Fin d → ℝ,
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      ∀ x ∈ X, ∃ v, IlluminatesBy (carrierBody A Y) (w v) x := by
  obtain ⟨w, hw, hserve⟩ := depart_induction A hSurj hYconv hYint hbase fix hfix
    Finset.univ (fun _ => false) (by simp) X hXcomp hX (by simp) hdisj
  refine ⟨fun v => w v.1, fun v => hw v.1, ?_⟩
  intro x hx
  obtain ⟨v, _, hv, hs⟩ := hserve x hx
  exact ⟨⟨v, hv⟩, serves_illuminates hs⟩

end Departure

/-- **Lemma 7.1 (`\label{lem:depart}`):** Let `H = centeredCubeFace fix` be a nonempty face of
`C = [-1/2, 1/2]^d`. Suppose for every coordinate `i` fixed at `σ_i / 2` on `H`,
`sup {σ_i z_i : z ∈ interior C, A z = c} ≥ 0`. Then for every compact `X ⊆ K` disjoint from `H`,
one strictly inward light at each corner outside `H` suffices to illuminate every `x ∈ X`
(with `x ∈ intrinsicFrontier ℝ K` or `x ∈ K`). -/
theorem lemma_7_1_depart {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (fix : Fin d → Option Bool)
    (hfix : ∀ i b, fix i = some b →
      ∀ δ : ℝ, 0 < δ → ∃ z ∈ interior (centeredCube d),
        A z = c ∧ (if b then z i else -z i) > -δ)
    (X : Set (Fin d → ℝ)) (hXcomp : IsCompact X) (hXsub : X ⊆ carrierBody A Y)
    (hXdisj : Disjoint X (centeredCubeFace fix)) :
    ∃ w : {v : Fin d → Bool // ¬ cornerOnFace fix v} → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      ∀ x ∈ X ∩ intrinsicFrontier ℝ (carrierBody A Y),
        ∃ v : {v : Fin d → Bool // ¬ cornerOnFace fix v},
          IlluminatesBy (carrierBody A Y) (w v) x := by
  obtain ⟨w, hw, hserve⟩ :=
    depart_all A hSurj hYconv hYint hbase fix hfix X hXcomp hXsub hXdisj
  exact ⟨w, hw, fun x hx => hserve x hx.1⟩

/-- **Theorem 1.6 (upper bound):** Under `BasisBoxContained A Y c`, one strictly inward light at
each corner of `[-1/2, 1/2]^d` illuminates `K = C ∩ A⁻¹(Y)`, so `I(K) ≤ 2^d`. -/
theorem theorem_1_6_upper {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (carrierBody A Y) (Set.range w)) ∧
    illuminationNumber (carrierBody A Y) ≤ 2 ^ d := by
  classical
  obtain ⟨z, hz, hAz⟩ := hc
  let i : Fin d := ⟨0, by omega⟩
  let b : Fin d → Bool := fun _ => false
  have hD : ∀ v, agreesOff Finset.univ b v →
      IsStrictlyInwardAtCorner v
        (z + 0 - restrictCoords Finset.univ (centeredCorner v)) := by
    intro v _
    have he : restrictCoords Finset.univ (centeredCorner v) = centeredCorner v := by
      ext j
      simp [restrictCoords]
    rw [he, add_zero]
    exact inward_sub_corner hz v
  have hq : ∀ x ∈ carrierBody A Y,
      admissible Finset.univ i (1 / 4) (x + 0) := by
    intro x hx
    rw [add_zero]
    exact ⟨cube_abs hx.1, by simp, by simp⟩
  obtain ⟨w, hw, hserve⟩ := round_group A hSurj hYconv hYint hbase
    Finset.univ b i (1 / 4) (by norm_num) (by norm_num) z 0 hAz hD
    (carrierBody A Y) (Set.Subset.refl _) hq (by simp) (by simp)
  have hill : Illuminates (carrierBody A Y) (Set.range w) := by
    intro x hx
    rw [intrinsicFrontier_eq_sdiff (carrier_compact A hYcomp).isClosed] at hx
    obtain ⟨v, _, hv⟩ := hserve x hx.1
    exact ⟨w v, ⟨v, rfl⟩, serves_illuminates hv⟩
  exact ⟨⟨w, hw, hill⟩, by simpa [Fintype.card_fun] using bound_of_family w hill⟩

section ShiftHelpers

variable {d r : ℕ}

private theorem zero_coordinate_preimage
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (c : Fin r → ℝ) (i : Fin d)
    (hp : c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d)
    (hm : c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d) :
    ∃ x ∈ centeredCube d, A x = c ∧ x i = 0 := by
  obtain ⟨p, hpC, hAp⟩ := hp
  obtain ⟨m, hmC, hAm⟩ := hm
  let e : Fin d → ℝ := Pi.single i 1
  let u := p - (1 / 2 : ℝ) • e
  let v := m + (1 / 2 : ℝ) • e
  have hu : A u = c := by
    dsimp [u]
    rw [map_sub, map_smul, hAp]
    simp [e, linCol]
  have hv : A v = c := by
    dsimp [v]
    rw [map_add, map_smul, hAm]
    simp [e, linCol]
  have hui : u i ≤ 0 := by
    have h := (hpC i).2
    simp [u, e]
    linarith
  have hvi : 0 ≤ v i := by
    have h := (hmC i).1
    simp [v, e]
    linarith
  have hcoeff : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * u i + b * v i = 0 := by
    by_cases he : v i - u i = 0
    · exact ⟨1, 0, by norm_num, by norm_num, by norm_num, by linarith⟩
    · have hd : 0 < v i - u i :=
        lt_of_le_of_ne (sub_nonneg.mpr (hui.trans hvi)) (Ne.symm he)
      refine ⟨v i / (v i - u i), -u i / (v i - u i),
        div_nonneg hvi hd.le, div_nonneg (neg_nonneg.mpr hui) hd.le, ?_, ?_⟩
      · field_simp
        <;> ring
      · field_simp
        <;> ring
  obtain ⟨a, b, ha, hb, hab, habi⟩ := hcoeff
  have hzero : (a • u + b • v) i = 0 := by simpa using habi
  refine ⟨a • u + b • v, ?_, ?_, hzero⟩
  · intro j
    by_cases hj : j = i
    · subst j
      rw [hzero]
      norm_num
    · have huj : u j = p j := by simp [u, e, Pi.single_apply, hj]
      have hvj : v j = m j := by simp [v, e, Pi.single_apply, hj]
      have h := centeredCube_convex d hpC hmC ha hb hab j
      simpa [huj, hvj] using h
  · rw [map_add, map_smul, map_smul, hu, hv, ← add_smul, hab, one_smul]

private theorem shift_implies_departure
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (c : Fin r → ℝ)
    (hc : c ∈ A '' interior (centeredCube d)) (i : Fin d)
    (hp : c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d)
    (hm : c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d)
    (b : Bool) (δ : ℝ) (hδ : 0 < δ) :
    ∃ z ∈ interior (centeredCube d), A z = c ∧ (if b then z i else -z i) > -δ := by
  obtain ⟨x, hx, hAx, hxi⟩ := zero_coordinate_preimage A c i hp hm
  obtain ⟨y, hy, hAy⟩ := hc
  let t := min δ (1 / 2 : ℝ)
  have ht : 0 < t := lt_min hδ (by norm_num)
  have htδ : t ≤ δ := min_le_left _ _
  have ht1 : t ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hsum : 1 - t + t = 1 := by ring
  refine ⟨(1 - t) • x + t • y,
    mix_interior (centeredCube_convex d) hx hy (by linarith) ht hsum, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hAx, hAy, ← add_smul, hsum, one_smul]
  · have hyi := abs_lt.mp (cube_strict_of_interior hy i)
    have hl := mul_lt_mul_of_pos_left hyi.1 ht
    have hu := mul_lt_mul_of_pos_left hyi.2 ht
    cases b <;> simp [hxi] <;> linarith

open scoped Classical

private theorem card_corners_on_face (fix : Fin d → Option Bool) :
    Fintype.card {v : Fin d → Bool // cornerOnFace fix v} = 2 ^ faceFreeDim fix := by
  classical
  let S := Finset.univ.filter fun i : Fin d => fix i = none
  let f : {v : Fin d → Bool // cornerOnFace fix v} → (S → Bool) :=
    fun v i => v.1 i.1
  let g : (S → Bool) → Fin d → Bool := fun u i =>
    if h : i ∈ S then u ⟨i, h⟩ else (fix i).getD false
  have hg : ∀ u, cornerOnFace fix (g u) := by
    intro u i b hi
    have hn : i ∉ S := by simp [S, hi]
    simp [g, hn, hi]
  let e : {v : Fin d → Bool // cornerOnFace fix v} ≃ (S → Bool) :=
    { toFun := f
      invFun := fun u => ⟨g u, hg u⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext i
        change g (f v) i = v.1 i
        by_cases hi : i ∈ S
        · simp [g, f, hi]
        · cases he : fix i with
          | none => exact (hi (by simp [S, he])).elim
          | some b =>
            have hv := v.2 i b he
            simp [g, hi, he, hv]
      right_inv := by
        intro u
        funext i
        change g u i.1 = u i
        simp [g, i.2] }
  rw [Fintype.card_congr e]
  change Fintype.card (S → Bool) = 2 ^ S.card
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private theorem card_corners_off_face (fix : Fin d → Option Bool) :
    Fintype.card {v : Fin d → Bool // ¬ cornerOnFace fix v} =
      2 ^ d - 2 ^ faceFreeDim fix := by
  classical
  rw [Fintype.card_subtype_compl, card_corners_on_face]
  simp [Fintype.card_fun]

end ShiftHelpers

/-- **Theorem 1.6 (one-face omission):** If a face `H = centeredCubeFace fix` is disjoint from `K`
and `c ± a_i/2 ∈ A(C)` for every coordinate `i` fixed on `H`, then one strictly inward light at
each corner outside `H` illuminates `K`, giving `I(K) ≤ 2^d - 2^(dim H)`. The hypothesis holds
automatically if `c = 0` or `Y ⊆ A(C)`. -/
theorem theorem_1_6_omit {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYint : (interior Y).Nonempty)
    (c : Fin r → ℝ) (hc : c ∈ A '' interior (centeredCube d))
    (hbase : BasisBoxContained A Y c)
    (fix : Fin d → Option Bool) (hdisj : Disjoint (carrierBody A Y) (centeredCubeFace fix))
    (hshift : ∀ i, (fix i).isSome →
      c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d ∧
      c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d) :
    (∃ w : {v : Fin d → Bool // ¬ cornerOnFace fix v} → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      Illuminates (carrierBody A Y) (Set.range w)) ∧
    illuminationNumber (carrierBody A Y) ≤ 2 ^ d - 2 ^ faceFreeDim fix := by
  classical
  have hfix : ∀ i b, fix i = some b →
      ∀ δ : ℝ, 0 < δ → ∃ z ∈ interior (centeredCube d),
        A z = c ∧ (if b then z i else -z i) > -δ := by
    intro i b hi δ hδ
    obtain ⟨hp, hm⟩ := hshift i (by simp [hi])
    exact shift_implies_departure A c hc i hp hm b δ hδ
  have hK := carrier_compact A hYcomp
  obtain ⟨w, hw, hserve⟩ := depart_all A hSurj hYconv hYint hbase fix hfix
    (carrierBody A Y) hK (Set.Subset.refl _) hdisj
  have hill : Illuminates (carrierBody A Y) (Set.range w) := by
    intro x hx
    rw [intrinsicFrontier_eq_sdiff hK.isClosed] at hx
    obtain ⟨v, hv⟩ := hserve x hx.1
    exact ⟨w v, ⟨v, rfl⟩, hv⟩
  obtain ⟨x, hx⟩ := carrier_nonempty A hSurj hc hbase
  obtain ⟨v, _⟩ := hserve x hx
  letI : Nonempty {v : Fin d → Bool // ¬ cornerOnFace fix v} := ⟨v⟩
  refine ⟨⟨w, hw, hill⟩, ?_⟩
  rw [← card_corners_off_face fix]
  exact bound_of_family w hill

/-- Automatic shift condition when `c = 0` or `Y ⊆ A(C)`. -/
theorem shift_cond_of_zero_or_subset {d r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin r → ℝ)) (hSurj : Function.Surjective A)
    (Y : Set (Fin r → ℝ)) (c : Fin r → ℝ)
    (hbase : BasisBoxContained A Y c)
    (hcond : c = 0 ∨ Y ⊆ A '' centeredCube d) (i : Fin d) :
    c + (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d ∧
    c - (1 / 2 : ℝ) • linCol A i ∈ A '' centeredCube d := by
  have h : ∀ t : ℝ, |t| ≤ (1 / 2 : ℝ) →
      c + t • linCol A i ∈ A '' centeredCube d := by
    intro t ht
    rcases hcond with hc | hsub
    · refine ⟨t • (Pi.single i (1 : ℝ) : Fin d → ℝ), ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j
          simpa using abs_le.mp ht
        · norm_num [Pi.single_apply, hj]
      · rw [map_smul, hc, zero_add]
        rfl
    · exact hsub (col_segment_in_base A hSurj hbase i t ht)
  refine ⟨h (1 / 2) (by norm_num), ?_⟩
  simpa [sub_eq_add_neg, neg_smul] using h (-(1 / 2)) (by norm_num)

end SlabsIllumination
