-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.MovingIntervalsCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Family AAZ (`§§16–17`): Moving Intervals for `m ≥ 4` (`Theorem 1.14`) and `m ≥ 5` (`Theorem 1.15`)

Proves:
- `theorem_1_14_proof` (`\label{Z:weighted}`, §16): `m ≥ 4` independent-column spread budget `≤ 2θ`
  gives `(H)` and saves `h + f_0` lights (`I(K) ≤ 2^(d'+1) - (h + f_0)`).
- `theorem_1_15_proof` (`\label{Z:many}`, §17): `m ≥ 5` with `minLen s = 1`, individual spread cap
  `1/(m - 2) + 1/(2k)`, and independent-set budget `≤ 2s` gives `(H)`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open scoped Classical

section Auxiliary

variable {d m : ℕ} [NeZero m]

private abbrev Base (d : ℕ) := Fin d → ℝ

private abbrev Corner (d : ℕ) := Fin d → Bool

private abbrev Dir (d : ℕ) := (Fin d → ℝ) × ℝ

private abbrev Rows (d m : ℕ) := Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ

private def freeCoords (x : Base d) : Finset (Fin d) :=
  Finset.univ.filter fun j => 0 < x j ∧ x j < 1

private def lowerReq (L : Rows d m) (p : Dir d) : Finset (Fin m) :=
  Finset.univ.filter fun i => p.2 = L i p.1

private def upperReq (L : Rows d m) (s : Fin m → ℝ) (p : Dir d) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => p.2 = L i p.1 + s i

private def «matches» (x : Base d) (b : Corner d) : Prop :=
  ∀ j, (x j = 0 → b j = false) ∧ (x j = 1 → b j = true)

local notation "matches" => «matches»

private def pairGap (L : Rows d m) (s : Fin m → ℝ)
    (i j : Fin m) (x : Base d) : ℝ :=
  L i x - (L j x + s j)

private def weightedDist (L : Rows d m) (x : Base d) (b : Corner d) : ℝ :=
  ∑ j ∈ freeCoords x, intervalSpread L j * |cornerVec b j - x j|

private def pureReq (I J : Finset (Fin m)) : Prop :=
  I = ∅ ∨ J = ∅

private def within (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (x : Base d) (r : ℝ) : Prop :=
  (∀ i ∈ I, intervalLowerSlack L i x ≤ r) ∧
  (∀ j ∈ J, intervalUpperSlack L s j x ≤ r)

private def midReq (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (x : Base d) (θ : ℝ) : Prop :=
  (∀ i ∈ I, intervalLowerSlack L i x < θ + intervalGap L s x / 2) ∧
  (∀ j ∈ J, intervalUpperSlack L s j x < θ + intervalGap L s x / 2)

private def lineReq (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (x : Base d) (r : ℝ) : Prop :=
  within L s I J x r ∧
    ((∀ j ∈ J, intervalUpperSlack L s j x < r / 2 + intervalGap L s x) ∨
     (∀ i ∈ I, intervalLowerSlack L i x < r / 2 + intervalGap L s x))

private def covered (L : Rows d m)
    (W : Corner d → Finset (Dir d)) (b : Corner d)
    (I J : Finset (Fin m)) : Prop :=
  ∃ w ∈ W b, ServesIntervalReqs L b I J w

private lemma lowerSlack_nonneg (L : Rows d m) (i : Fin m) (x : Base d) :
    0 ≤ intervalLowerSlack L i x := by
  unfold intervalLowerSlack
  exact sub_nonneg.mpr (Finset.le_sup' (fun k => L k x) (Finset.mem_univ i))

private lemma upperSlack_nonneg (L : Rows d m) (s : Fin m → ℝ)
    (j : Fin m) (x : Base d) :
    0 ≤ intervalUpperSlack L s j x := by
  unfold intervalUpperSlack
  exact sub_nonneg.mpr
    (Finset.inf'_le (fun k => L k x + s k) (Finset.mem_univ j))

private lemma pairGap_eq (L : Rows d m) (s : Fin m → ℝ)
    (i j : Fin m) (x : Base d) :
    pairGap L s i j x =
      intervalGap L s x - intervalLowerSlack L i x - intervalUpperSlack L s j x := by
  unfold pairGap intervalGap intervalLowerSlack intervalUpperSlack
  ring

private lemma pairGap_le (L : Rows d m) (s : Fin m → ℝ)
    (i j : Fin m) (x : Base d) :
    pairGap L s i j x ≤ intervalGap L s x := by
  rw [pairGap_eq]
  linarith [lowerSlack_nonneg L i x, upperSlack_nonneg L s j x]

private lemma spread_nonneg (L : Rows d m) (j : Fin d) :
    0 ≤ intervalSpread L j := by
  unfold intervalSpread
  apply sub_nonneg.mpr
  exact le_trans
    (Finset.inf'_le (fun i => intervalSlope L i j) (Finset.mem_univ 0))
    (Finset.le_sup' (fun i => intervalSlope L i j) (Finset.mem_univ 0))

private lemma slope_sub_le (L : Rows d m) (i k : Fin m) (j : Fin d) :
    intervalSlope L i j - intervalSlope L k j ≤ intervalSpread L j := by
  unfold intervalSpread
  exact sub_le_sub
    (Finset.le_sup' (fun a => intervalSlope L a j) (Finset.mem_univ i))
    (Finset.inf'_le (fun a => intervalSlope L a j) (Finset.mem_univ k))

private lemma slope_sub_abs_le (L : Rows d m) (i k : Fin m) (j : Fin d) :
    |intervalSlope L i j - intervalSlope L k j| ≤ intervalSpread L j := by
  rw [abs_le]
  constructor
  · linarith [slope_sub_le L k i j]
  · exact slope_sub_le L i k j

private lemma spread_pos_of_indep (L : Rows d m) (F : Finset (Fin d))
    (hF : IntervalColsIndep L F) {j : Fin d} (hj : j ∈ F) :
    0 < intervalSpread L j := by
  have hn := spread_nonneg L j
  by_contra h
  have hz : intervalSpread L j = 0 := le_antisymm (le_of_not_gt h) hn
  unfold IntervalColsIndep at hF
  apply hF.ne_zero ⟨j, hj⟩
  funext i
  change intervalSlope L i j - intervalSlope L 0 j = 0
  have ha := slope_sub_abs_le L i 0 j
  rw [hz] at ha
  exact abs_nonpos_iff.mp ha

private lemma indep_mono (L : Rows d m) {F G : Finset (Fin d)}
    (hF : IntervalColsIndep L F) (hGF : G ⊆ F) :
    IntervalColsIndep L G := by
  unfold IntervalColsIndep at *
  let e : G → F := fun j => ⟨j.1, hGF j.2⟩
  have he : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    exact congrArg (fun a : F => a.val) hij
  exact hF.comp e he

private lemma freeCoords_subset {x q : Base d}
    (hq : ∀ j, j ∉ freeCoords x → q j = x j) :
    freeCoords q ⊆ freeCoords x := by
  intro j hj
  by_contra hn
  have he := hq j hn
  have hj' := (Finset.mem_filter.mp hj).2
  rw [he] at hj'
  exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩)

private lemma matches_trans {x q : Base d} {b : Corner d}
    (hq : ∀ j, j ∉ freeCoords x → q j = x j)
    (hb : matches q b) :
    matches x b := by
  intro j
  constructor
  · intro hx
    have hn : j ∉ freeCoords x := by simp [freeCoords, hx]
    exact (hb j).1 ((hq j hn).trans hx)
  · intro hx
    have hn : j ∉ freeCoords x := by simp [freeCoords, hx]
    exact (hb j).2 ((hq j hn).trans hx)

private lemma corner_eq_off_free {x : Base d} (hx : x ∈ unitCube d)
    {b : Corner d} (hb : matches x b) {j : Fin d} (hj : j ∉ freeCoords x) :
    cornerVec b j = x j := by
  have hxj : 0 ≤ x j ∧ x j ≤ 1 := hx j
  have h : ¬ (0 < x j ∧ x j < 1) := by
    intro h'
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
  rcases eq_or_lt_of_le hxj.1 with he | hl
  · have he' := he.symm
    simp [cornerVec, (hb j).1 he', he']
  · have he : x j = 1 := le_antisymm hxj.2 (le_of_not_gt fun h' => h ⟨hl, h'⟩)
    simp [cornerVec, (hb j).2 he, he]

private lemma lower_tight_zero (L : Rows d m) (s : Fin m → ℝ)
    (p : Dir d) (hp : p ∈ movingIntervalsBody L s)
    (i : Fin m) (hi : i ∈ lowerReq L p) :
    intervalLowerSlack L i p.1 = 0 := by
  have he : p.2 = L i p.1 := (Finset.mem_filter.mp hi).2
  apply le_antisymm _ (lowerSlack_nonneg L i p.1)
  unfold intervalLowerSlack
  rw [sub_nonpos, ← he]
  exact Finset.sup'_le _ _ fun k _ => (hp.2 k).1

private lemma upper_tight_zero (L : Rows d m) (s : Fin m → ℝ)
    (p : Dir d) (hp : p ∈ movingIntervalsBody L s)
    (i : Fin m) (hi : i ∈ upperReq L s p) :
    intervalUpperSlack L s i p.1 = 0 := by
  have he : p.2 = L i p.1 + s i := (Finset.mem_filter.mp hi).2
  apply le_antisymm _ (upperSlack_nonneg L s i p.1)
  unfold intervalUpperSlack
  rw [sub_nonpos, ← he]
  exact Finset.le_inf' _ _ fun k _ => (hp.2 k).2

private lemma within_mono (L : Rows d m) (s : Fin m → ℝ)
    {I J : Finset (Fin m)} {x : Base d} {a b : ℝ}
    (h : within L s I J x a) (hab : a ≤ b) :
    within L s I J x b :=
  ⟨fun i hi => (h.1 i hi).trans hab, fun j hj => (h.2 j hj).trans hab⟩

private lemma within_mid (L : Rows d m) (s : Fin m → ℝ)
    {I J : Finset (Fin m)} {x : Base d} {r θ : ℝ}
    (h : within L s I J x r) (hr : r < θ + intervalGap L s x / 2) :
    midReq L s I J x θ :=
  ⟨fun i hi => (h.1 i hi).trans_lt hr, fun j hj => (h.2 j hj).trans_lt hr⟩

private lemma within_pure_line (L : Rows d m) (s : Fin m → ℝ)
    {I J : Finset (Fin m)} {x : Base d} {r : ℝ}
    (h : within L s I J x r) (hp : pureReq I J) :
    lineReq L s I J x r := by
  refine ⟨h, ?_⟩
  rcases hp with hI | hJ
  · right
    simp [hI]
  · left
    simp [hJ]

private lemma positive_pairs_within (L : Rows d m) (s : Fin m → ℝ)
    {I J : Finset (Fin m)} {x : Base d}
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (h : ∀ i ∈ I, ∀ j ∈ J, 0 < pairGap L s i j x) :
    within L s I J x (intervalGap L s x) := by
  obtain ⟨i₀, hi₀⟩ := hI
  obtain ⟨j₀, hj₀⟩ := hJ
  constructor
  · intro i hi
    have hp := h i hi j₀ hj₀
    rw [pairGap_eq] at hp
    linarith [upperSlack_nonneg L s j₀ x]
  · intro j hj
    have hp := h i₀ hi₀ j hj
    rw [pairGap_eq] at hp
    linarith [lowerSlack_nonneg L i₀ x]

private lemma services_mono (L : Rows d m) {b : Corner d}
    {A B I J : Finset (Fin m)} {w : Dir d}
    (h : ServesIntervalReqs L b A B w)
    (hI : I ⊆ A) (hJ : J ⊆ B) :
    ServesIntervalReqs L b I J w :=
  ⟨h.1, fun i hi => h.2.1 i (hI hi), fun j hj => h.2.2 j (hJ hj)⟩

private lemma midpoint_direction (hm : 4 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (h₁ : 2 * θ ≤ intervalMinLen s)
    (h₂ : ∀ S : Finset (Fin m), S.card = m - 2 → θ * ∑ i ∈ S, (s i)⁻¹ ≤ 1)
    (b : Corner d) (hb : 0 ≤ intervalGap L s (cornerVec b)) :
    ∃ w : Dir d, ∀ I J, midReq L s I J (cornerVec b) θ →
      ServesIntervalReqs L b I J w := by
  obtain ⟨w, hw⟩ := lemma_Z_mid hm L s hn θ hθ h₁ h₂ b hb
  refine ⟨w, fun I J h => services_mono L hw ?_ ?_⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 i hi⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 j hj⟩

private lemma pure_directions (L : Rows d m) (b : Corner d) :
    ∃ u v : Dir d, ∀ I J, pureReq I J →
      ServesIntervalReqs L b I J u ∨ ServesIntervalReqs L b I J v := by
  let a : Base d := fun j => if b j then -1 else 1
  have ha : IsStrictlyInwardAtCorner b a := by
    intro j
    cases h : b j <;> simp [a, h]
  let A := Finset.univ.sup' (show (Finset.univ : Finset (Fin m)).Nonempty from
    ⟨0, Finset.mem_univ _⟩) (fun i => (L i).linear a)
  let B := Finset.univ.inf' (show (Finset.univ : Finset (Fin m)).Nonempty from
    ⟨0, Finset.mem_univ _⟩) (fun i => (L i).linear a)
  refine ⟨(a, A + 1), (a, B - 1), ?_⟩
  intro I J hp
  rcases hp with hI | hJ
  · right
    refine ⟨ha, ?_, ?_⟩
    · simp [hI]
    · intro j _
      change B - 1 < (L j).linear a
      have h : B ≤ (L j).linear a :=
        Finset.inf'_le (fun i => (L i).linear a) (Finset.mem_univ j)
      linarith
  · left
    refine ⟨ha, ?_, ?_⟩
    · intro i _
      change (L i).linear a < A + 1
      have h : (L i).linear a ≤ A :=
        Finset.le_sup' (fun k => (L k).linear a) (Finset.mem_univ i)
      linarith
    · simp [hJ]

private lemma two_pure_lights (L : Rows d m) (b : Corner d) :
    ∃ V : Finset (Dir d), V.Nonempty ∧ V.card ≤ 2 ∧
      ∀ I J, pureReq I J → ∃ w ∈ V, ServesIntervalReqs L b I J w := by
  obtain ⟨u, v, h⟩ := pure_directions L b
  refine ⟨{u, v}, ⟨u, by simp⟩, ?_, ?_⟩
  · by_cases huv : u = v <;> simp [huv]
  · intro I J hp
    rcases h I J hp with hu | hv
    · exact ⟨u, by simp, hu⟩
    · exact ⟨v, by simp, hv⟩

private lemma minLen_le (s : Fin m → ℝ) (i : Fin m) :
    intervalMinLen s ≤ s i :=
  Finset.inf'_le s (Finset.mem_univ i)

private lemma normalized_mid_threshold (hm : 5 ≤ m) (s : Fin m → ℝ)
    (hs : intervalMinLen s = 1) :
    0 < 1 / ((m : ℝ) - 2) ∧
    2 * (1 / ((m : ℝ) - 2)) ≤ intervalMinLen s ∧
    ∀ S : Finset (Fin m), S.card = m - 2 →
      (1 / ((m : ℝ) - 2)) * ∑ i ∈ S, (s i)⁻¹ ≤ 1 := by
  have hm' : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 < (m : ℝ) - 2 := by linarith
  have hθ : 0 < 1 / ((m : ℝ) - 2) := one_div_pos.mpr hd
  refine ⟨hθ, ?_, ?_⟩
  · rw [hs, ← mul_div_assoc]
    exact (div_le_iff₀ hd).mpr (by linarith)
  · intro S hS
    have hi : ∀ i : Fin m, (s i)⁻¹ ≤ 1 := by
      intro i
      have hsi := minLen_le s i
      rw [hs] at hsi
      rw [← one_div]
      exact (div_le_iff₀ (by linarith : 0 < s i)).mpr (by linarith)
    have hsum : ∑ i ∈ S, (s i)⁻¹ ≤ (m : ℝ) - 2 := by
      calc
        _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
        _ = (S.card : ℝ) := by simp
        _ = (m : ℝ) - 2 := by
          rw [hS, Nat.cast_sub (by omega : 2 ≤ m)]
          norm_num
    calc
      _ ≤ (1 / ((m : ℝ) - 2)) * ((m : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hsum hθ.le
      _ = 1 := by field_simp

private lemma affine_increment (f : Base d →ᵃ[ℝ] ℝ) (x y : Base d) :
    f y - f x = f.linear (y - x) := by
  have h := f.map_vadd x (y - x)
  simp only [vadd_eq_add, sub_add_cancel] at h
  linarith

private lemma linear_coordinate_sum (f : Base d →ₗ[ℝ] ℝ) (v : Base d) :
    f v = ∑ j : Fin d, v j * f (Pi.single j (1 : ℝ)) := by
  have he : (∑ j : Fin d, v j • (Pi.single j (1 : ℝ) : Base d)) = v := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  calc
    f v = f (∑ j : Fin d, v j • (Pi.single j (1 : ℝ) : Base d)) :=
      congrArg f he.symm
    _ = _ := by simp [map_sum, map_smul]

private lemma row_increment (L : Rows d m) (i : Fin m) (x y : Base d) :
    L i y - L i x =
      ∑ j : Fin d, (y j - x j) * intervalSlope L i j := by
  rw [affine_increment, linear_coordinate_sum]
  rfl

private lemma pair_increment (L : Rows d m) (s : Fin m → ℝ)
    (i k : Fin m) (x y : Base d) :
    pairGap L s i k y - pairGap L s i k x =
      ∑ j : Fin d, (y j - x j) * (intervalSlope L i j - intervalSlope L k j) := by
  have hi := row_increment L i x y
  have hk := row_increment L k x y
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  unfold pairGap
  linarith

private lemma pair_increment_face (L : Rows d m) (s : Fin m → ℝ)
    (i k : Fin m) (x : Base d) (hx : x ∈ unitCube d)
    (b : Corner d) (hb : matches x b) :
    pairGap L s i k (cornerVec b) - pairGap L s i k x =
      ∑ j ∈ freeCoords x,
        (cornerVec b j - x j) * (intervalSlope L i j - intervalSlope L k j) := by
  rw [pair_increment]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [corner_eq_off_free hx hb hj, sub_self, zero_mul]

private lemma pair_variation (L : Rows d m) (s : Fin m → ℝ)
    (i k : Fin m) (x : Base d) (hx : x ∈ unitCube d)
    (b : Corner d) (hb : matches x b) :
    |pairGap L s i k (cornerVec b) - pairGap L s i k x| ≤
      weightedDist L x b := by
  rw [pair_increment_face L s i k x hx b hb]
  unfold weightedDist
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, mul_comm (intervalSpread L j)]
  exact mul_le_mul_of_nonneg_left (slope_sub_abs_le L i k j) (abs_nonneg _)

private lemma lower_variation (L : Rows d m) (s : Fin m → ℝ)
    (i : Fin m) (x : Base d) (hx : x ∈ unitCube d)
    (b : Corner d) (hb : matches x b) :
    intervalLowerSlack L i (cornerVec b) ≤
      intervalLowerSlack L i x + weightedDist L x b := by
  unfold intervalLowerSlack
  rw [sub_le_iff_le_add]
  apply Finset.sup'_le
  intro k _
  have h := (abs_le.mp (pair_variation L s k i x hx b hb)).2
  have hmax := Finset.le_sup' (fun a => L a x) (Finset.mem_univ k)
  unfold pairGap at h
  linarith

private lemma upper_variation (L : Rows d m) (s : Fin m → ℝ)
    (i : Fin m) (x : Base d) (hx : x ∈ unitCube d)
    (b : Corner d) (hb : matches x b) :
    intervalUpperSlack L s i (cornerVec b) ≤
      intervalUpperSlack L s i x + weightedDist L x b := by
  unfold intervalUpperSlack
  rw [sub_le_comm]
  apply Finset.le_inf'
  intro k _
  have h := (abs_le.mp (pair_variation L s i k x hx b hb)).2
  have hmin := Finset.inf'_le (fun a => L a x + s a) (Finset.mem_univ k)
  unfold pairGap at h
  linarith

private lemma within_of_zero (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (x : Base d) (hx : x ∈ unitCube d)
    (hI : ∀ i ∈ I, intervalLowerSlack L i x = 0)
    (hJ : ∀ j ∈ J, intervalUpperSlack L s j x = 0)
    (b : Corner d) (hb : matches x b) :
    within L s I J (cornerVec b) (weightedDist L x b) := by
  constructor
  · intro i hi
    have h := lower_variation L s i x hx b hb
    rw [hI i hi, zero_add] at h
    exact h
  · intro j hj
    have h := upper_variation L s j x hx b hb
    rw [hJ j hj, zero_add] at h
    exact h

private lemma gap_of_all_lower (L : Rows d m) (s : Fin m → ℝ)
    (p : Dir d) (hI : lowerReq L p = Finset.univ)
    (hx : p.1 ∈ unitCube d) (b : Corner d) (hb : matches p.1 b)
    (hd : weightedDist L p.1 b < intervalMinLen s) :
    intervalGap L s (cornerVec b) < 0 := by
  unfold intervalGap
  rw [sub_neg]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k (cornerVec b))
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k (cornerVec b) + s k)
  rw [hi, hj]
  have hi' : p.2 = L i p.1 := (Finset.mem_filter.mp
    (show i ∈ lowerReq L p by rw [hI]; simp)).2
  have hj' : p.2 = L j p.1 := (Finset.mem_filter.mp
    (show j ∈ lowerReq L p by rw [hI]; simp)).2
  have hv := (abs_le.mp (pair_variation L s i j p.1 hx b hb)).2
  unfold pairGap at hv
  linarith [minLen_le s j]

private lemma gap_of_all_upper (L : Rows d m) (s : Fin m → ℝ)
    (p : Dir d) (hJ : upperReq L s p = Finset.univ)
    (hx : p.1 ∈ unitCube d) (b : Corner d) (hb : matches p.1 b)
    (hd : weightedDist L p.1 b < intervalMinLen s) :
    intervalGap L s (cornerVec b) < 0 := by
  unfold intervalGap
  rw [sub_neg]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k (cornerVec b))
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k (cornerVec b) + s k)
  rw [hi, hj]
  have hi' : p.2 = L i p.1 + s i := (Finset.mem_filter.mp
    (show i ∈ upperReq L s p by rw [hJ]; simp)).2
  have hj' : p.2 = L j p.1 + s j := (Finset.mem_filter.mp
    (show j ∈ upperReq L s p by rw [hJ]; simp)).2
  have hv := (abs_le.mp (pair_variation L s i j p.1 hx b hb)).2
  unfold pairGap at hv
  linarith [minLen_le s i]

private def nearest (x : Base d) : Corner d :=
  fun j => decide (1 / 2 < x j)

private lemma nearest_matches (x : Base d) :
    matches x (nearest x) := by
  intro j
  constructor
  · intro h
    norm_num [nearest, h]
  · intro h
    norm_num [nearest, h]

private lemma nearest_coord (x : Base d) (hx : x ∈ unitCube d)
    (j : Fin d) :
    |cornerVec (nearest x) j - x j| ≤ 1 / 2 := by
  have hxj : 0 ≤ x j ∧ x j ≤ 1 := hx j
  by_cases h : 1 / 2 < x j
  · simp only [cornerVec, nearest, decide_eq_true h, if_true]
    rw [abs_le]
    constructor <;> linarith
  · simp only [cornerVec, nearest, decide_eq_false h, Bool.false_eq_true, if_false]
    rw [abs_le]
    constructor <;> linarith

private lemma nearest_bound (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d) :
    weightedDist L x (nearest x) ≤ (∑ j ∈ freeCoords x, intervalSpread L j) / 2 := by
  unfold weightedDist
  calc
    _ ≤ ∑ j ∈ freeCoords x, intervalSpread L j * (1 / 2) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (nearest_coord x hx j) (spread_nonneg L j)
    _ = _ := by rw [← Finset.sum_mul]; ring

private def flipCoords (b : Corner d) (A : Finset (Fin d)) : Corner d :=
  fun j => if j ∈ A then !(b j) else b j

private def maskCorner (x : Base d) (A : Finset (Fin d)) : Corner d :=
  flipCoords (nearest x) A

private lemma flip_matches {x : Base d} {b : Corner d}
    (hb : matches x b) {A : Finset (Fin d)} (hA : A ⊆ freeCoords x) :
    matches x (flipCoords b A) := by
  intro j
  constructor
  · intro h
    have hj : j ∉ A := by
      intro hj
      have ht := (Finset.mem_filter.mp (hA hj)).2
      linarith
    simpa [flipCoords, hj] using (hb j).1 h
  · intro h
    have hj : j ∉ A := by
      intro hj
      have ht := (Finset.mem_filter.mp (hA hj)).2
      linarith
    simpa [flipCoords, hj] using (hb j).2 h

private lemma mask_matches (x : Base d) {A : Finset (Fin d)}
    (hA : A ⊆ freeCoords x) :
    matches x (maskCorner x A) :=
  flip_matches (nearest_matches x) hA

private lemma mask_nearest_ne (x : Base d) {A : Finset (Fin d)}
    (hA : A.Nonempty) : maskCorner x A ≠ nearest x := by
  obtain ⟨j, hj⟩ := hA
  intro h
  have he := congrFun h j
  cases hb : nearest x j <;> simp [maskCorner, flipCoords, hj, hb] at he

private lemma flip_abs_add (x : Base d) (hx : x ∈ unitCube d)
    (b : Corner d) (A : Finset (Fin d)) {j : Fin d} (hj : j ∈ A) :
    |cornerVec b j - x j| + |cornerVec (flipCoords b A) j - x j| = 1 := by
  have h₀ : 0 ≤ x j := (hx j).1
  have h₁ : 0 ≤ 1 - x j := sub_nonneg.mpr (hx j).2
  cases hb : b j <;>
    simp [cornerVec, flipCoords, hj, hb, abs_of_nonneg h₀, abs_of_nonneg h₁] <;>
    ring

private lemma dist_opposite (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    (b : Corner d) :
    weightedDist L x b + weightedDist L x (flipCoords b (freeCoords x)) =
      ∑ j ∈ freeCoords x, intervalSpread L j := by
  unfold weightedDist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_add, flip_abs_add x hx b _ hj, mul_one]

private lemma mask_dist_add (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    (A : Finset (Fin d)) (hA : A ⊆ freeCoords x) :
    weightedDist L x (maskCorner x A) +
      weightedDist L x (maskCorner x (freeCoords x \ A)) =
      ∑ j ∈ freeCoords x, intervalSpread L j := by
  have he : maskCorner x (freeCoords x \ A) =
      flipCoords (maskCorner x A) (freeCoords x) := by
    funext j
    by_cases hj : j ∈ A
    · simp [maskCorner, flipCoords, hj, hA hj]
    · by_cases hk : j ∈ freeCoords x <;> simp [maskCorner, flipCoords, hj, hk]
  rw [he]
  exact dist_opposite L x hx _

private lemma mask_dist_mono (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    {A B : Finset (Fin d)} (hab : A ⊆ B) :
    weightedDist L x (maskCorner x A) ≤ weightedDist L x (maskCorner x B) := by
  unfold weightedDist
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (spread_nonneg L j)
  by_cases ha : j ∈ A
  · simp [maskCorner, flipCoords, cornerVec, ha, hab ha]
  by_cases hb : j ∈ B
  · have he := flip_abs_add x hx (nearest x) B hb
    have hn := nearest_coord x hx j
    have he' : cornerVec (maskCorner x A) j = cornerVec (nearest x) j := by
      simp [maskCorner, flipCoords, cornerVec, ha]
    rw [he']
    unfold maskCorner
    linarith
  · simp [maskCorner, flipCoords, cornerVec, ha, hb]

private lemma mask_far_coord (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    {A : Finset (Fin d)} {r : ℝ}
    (hn : weightedDist L x (nearest x) ≤ r)
    (ha : r < weightedDist L x (maskCorner x A)) :
    ∃ j ∈ A, |cornerVec (nearest x) j - x j| < 1 / 2 := by
  by_contra h
  push Not at h
  have hle : weightedDist L x (maskCorner x A) ≤ weightedDist L x (nearest x) := by
    unfold weightedDist
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (spread_nonneg L j)
    by_cases hj : j ∈ A
    · have he := flip_abs_add x hx (nearest x) A hj
      unfold maskCorner
      linarith [h j hj]
    · simp [maskCorner, flipCoords, cornerVec, hj]
  exact (not_lt_of_ge (hle.trans hn)) ha

private lemma two_near_corners (L : Rows d m) (x : Base d)
    (hx : x ∈ unitCube d) (hc : 2 ≤ (freeCoords x).card)
    (z : Corner d) :
    ∃ b : Corner d, matches x b ∧ b ≠ z ∧
      weightedDist L x b ≤ (∑ j ∈ freeCoords x, intervalSpread L j) / 2 := by
  by_cases hz : nearest x = z
  · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (freeCoords x).card)
    let A : Finset (Fin d) := {j}
    have hA : A ⊆ freeCoords x := Finset.singleton_subset_iff.mpr hj
    have hB : (freeCoords x \ A).Nonempty := by
      have he : (freeCoords x \ A).card = (freeCoords x).card - 1 := by
        rw [Finset.card_sdiff_of_subset hA]
        simp [A]
      exact Finset.card_pos.mp (by omega)
    have hsum := mask_dist_add L x hx A hA
    by_cases h : weightedDist L x (maskCorner x A) ≤
        (∑ j ∈ freeCoords x, intervalSpread L j) / 2
    · exact ⟨_, mask_matches x hA,
        fun he => mask_nearest_ne x (show A.Nonempty from ⟨j, by simp [A]⟩)
          (he.trans hz.symm), h⟩
    · exact ⟨_, mask_matches x Finset.sdiff_subset,
        fun he => mask_nearest_ne x hB (he.trans hz.symm), by linarith⟩
  · exact ⟨_, nearest_matches x, hz, nearest_bound L x hx⟩

private lemma budget_one_extra (hm : 4 ≤ m)
    (L : Rows d m) (r : ℝ)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * r)
    (F : Finset (Fin d)) (hF : IntervalColsIndep L F)
    (hc : F.card = m - 1) :
    ∑ j ∈ F, intervalSpread L j ≤ 3 * r := by
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image F (intervalSpread L) hne
  have he : (F.erase j).card = m - 2 := by
    rw [Finset.card_erase_of_mem hj]
    omega
  have hsub := Finset.erase_subset j F
  have hsmall := hbudget (F.erase j) (indep_mono L hF hsub) he.le
  have hminsum : ∑ _k ∈ F.erase j, intervalSpread L j ≤
      ∑ k ∈ F.erase j, intervalSpread L k :=
    Finset.sum_le_sum fun k hk => hmin k (hsub hk)
  rw [Finset.sum_const, nsmul_eq_mul] at hminsum
  have hc' : (2 : ℝ) ≤ ((F.erase j).card : ℝ) := by
    exact_mod_cast (show 2 ≤ (F.erase j).card by omega)
  have hj' := mul_le_mul_of_nonneg_right hc' (spread_nonneg L j)
  have hadd := Finset.sum_erase_add _ (intervalSpread L) hj
  linarith

private lemma pure_rank (I J : Finset (Fin m)) (f : ℕ)
    (hp : pureReq I J) (hr : f + 1 ≤ I.card + J.card)
    (hI : I ≠ Finset.univ) (hJ : J ≠ Finset.univ) (hm : 4 ≤ m) :
    f ≤ m - 2 := by
  have hi : I.card < m := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hI)
    simpa using h
  have hj : J.card < m := by
    have h := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hJ)
    simpa using h
  rcases hp with h | h
  · rw [h, Finset.card_empty] at hr
    omega
  · rw [h, Finset.card_empty] at hr
    omega

private lemma nearest_equality_half (L : Rows d m) (x : Base d)
    (hx : x ∈ unitCube d) (hF : IntervalColsIndep L (freeCoords x))
    (θ : ℝ) (hs : ∑ j ∈ freeCoords x, intervalSpread L j ≤ 2 * θ)
    (he : weightedDist L x (nearest x) = θ) :
    (∑ j ∈ freeCoords x, intervalSpread L j) = 2 * θ ∧
    ∀ j ∈ freeCoords x, x j = 1 / 2 := by
  have hn := nearest_bound L x hx
  refine ⟨by linarith, ?_⟩
  intro j hj
  have hdist : |cornerVec (nearest x) j - x j| = 1 / 2 := by
    apply le_antisymm (nearest_coord x hx j)
    by_contra h
    have hlt : weightedDist L x (nearest x) <
        ∑ k ∈ freeCoords x, intervalSpread L k * (1 / 2) := by
      unfold weightedDist
      exact Finset.sum_lt_sum
        (fun k _ => mul_le_mul_of_nonneg_left (nearest_coord x hx k)
          (spread_nonneg L k))
        ⟨j, hj, mul_lt_mul_of_pos_left (lt_of_not_ge h)
          (spread_pos_of_indep L _ hF hj)⟩
    rw [← Finset.sum_mul] at hlt
    linarith
  have h₀ : 0 ≤ x j := (hx j).1
  have h₁ : 0 ≤ 1 - x j := sub_nonneg.mpr (hx j).2
  cases hb : nearest x j <;>
    simp [cornerVec, hb, abs_of_nonneg h₀, abs_of_nonneg h₁] at hdist <;>
    linarith

private lemma saturated_columns_span (L : Rows d m)
    (F : Finset (Fin d)) (hF : IntervalColsIndep L F)
    (hc : F.card < m - 2) (θ : ℝ)
    (hs : ∑ j ∈ F, intervalSpread L j = 2 * θ)
    (hbudget : ∀ G : Finset (Fin d), IntervalColsIndep L G → G.card ≤ m - 2 →
      ∑ j ∈ G, intervalSpread L j ≤ 2 * θ)
    (x y : Base d) :
    ∃ a : Fin d → ℝ, ∀ i k : Fin m,
      (L i y - L i x) - (L k y - L k x) =
        ∑ j ∈ F, a j * (intervalSlope L i j - intervalSlope L k j) := by
  let C : Fin d → Fin m → ℝ :=
    fun j i => intervalSlope L i j - intervalSlope L 0 j
  have hind : LinearIndepOn ℝ C (F : Set (Fin d)) := hF
  have hall : ∀ j, C j ∈ Submodule.span ℝ (C '' (F : Set (Fin d))) := by
    intro j
    by_cases hj : j ∈ F
    · exact Submodule.subset_span ⟨j, hj, rfl⟩
    by_contra hnot
    have hins : IntervalColsIndep L (insert j F) := by
      change LinearIndepOn ℝ C (↑(insert j F : Finset (Fin d)) : Set (Fin d))
      rw [Finset.coe_insert,
        linearIndepOn_insert (show j ∉ (F : Set (Fin d)) from hj)]
      constructor <;> assumption
    have hcard : (insert j F).card ≤ m - 2 := by
      rw [Finset.card_insert_of_notMem hj]
      omega
    have hsum := hbudget _ hins hcard
    rw [Finset.sum_insert hj, hs] at hsum
    have hpos := spread_pos_of_indep L _ hins (Finset.mem_insert_self j F)
    linarith
  have hrepr : ∀ v ∈ Submodule.span ℝ (C '' (F : Set (Fin d))),
      ∃ a : Fin d → ℝ, v = ∑ j ∈ F, a j • C j := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, hj, rfl⟩ := hv
      refine ⟨fun k => if j = k then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [Ne.symm hk]
      · exact fun h => False.elim (h hj)
    | zero =>
      exact ⟨fun _ => 0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨a, ha⟩ := hv
      obtain ⟨b, hb⟩ := hw
      refine ⟨fun j => a j + b j, ?_⟩
      rw [ha, hb]
      simp only [add_smul, Finset.sum_add_distrib]
    | smul r v _ hv =>
      obtain ⟨a, ha⟩ := hv
      refine ⟨fun j => r * a j, ?_⟩
      rw [ha]
      simp only [Finset.smul_sum, mul_smul]
  have hv : (∑ j : Fin d, (y j - x j) • C j) ∈
      Submodule.span ℝ (C '' (F : Set (Fin d))) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hall j)
  obtain ⟨a, ha⟩ := hrepr _ hv
  have eval (S : Finset (Fin d)) (c : Fin d → ℝ) (i k : Fin m) :
      (∑ j ∈ S, c j • C j) i - (∑ j ∈ S, c j • C j) k =
        ∑ j ∈ S, c j * (intervalSlope L i j - intervalSlope L k j) := by
    rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [C, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨a, ?_⟩
  intro i k
  have he := eval Finset.univ (fun j => y j - x j) i k
  rw [ha, eval] at he
  rw [he, row_increment, row_increment, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma pattern_power_bound (n : ℕ) (hn : 2 ≤ n) :
    n + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

private lemma saturated_pattern_count (L : Rows d m) (x : Base d)
    (hF : IntervalColsIndep L (freeCoords x))
    (R : Finset (Fin m)) (u : ℝ)
    (hsl : ∀ i k j, u * (intervalSlope L i j - intervalSlope L k j) ≤
      intervalSpread L j)
    (hsat : ∀ b : Corner d, matches x b →
      ∃ i ∈ R, ∃ k : Fin m, ∀ j ∈ freeCoords x,
        u * (intervalSlope L k j - intervalSlope L i j) =
          if b j then intervalSpread L j else -intervalSpread L j) :
    2 ^ (freeCoords x).card ≤ R.card := by
  let F := freeCoords x
  let b : (↥F → Bool) → Corner d := fun v j =>
    if h : j ∈ F then v ⟨j, h⟩ else nearest x j
  have hm : ∀ v, matches x (b v) := by
    intro v j
    constructor
    · intro h
      have hj : j ∉ F := by simp [F, freeCoords, h]
      simpa [b, hj] using (nearest_matches x j).1 h
    · intro h
      have hj : j ∉ F := by simp [F, freeCoords, h]
      simpa [b, hj] using (nearest_matches x j).2 h
  have hrows : ∀ v : ↥F → Bool, ∃ i : ↥R, ∃ k : Fin m, ∀ j : ↥F,
      u * (intervalSlope L k j.1 - intervalSlope L i.1 j.1) =
        if v j then intervalSpread L j.1 else -intervalSpread L j.1 := by
    intro v
    obtain ⟨i, hi, k, hk⟩ := hsat (b v) (hm v)
    refine ⟨⟨i, hi⟩, k, ?_⟩
    intro j
    simpa [b, j.2] using hk j.1 j.2
  choose i k hk using hrows
  have hinj : Function.Injective i := by
    intro v w he
    funext j
    have hv := hk v j
    have hw := hk w j
    rw [he] at hv
    have hp := spread_pos_of_indep L _ hF j.2
    have h₁ := hsl (k v) (k w) j.1
    have h₂ := hsl (k w) (k v) j.1
    cases hv' : v j <;> cases hw' : w j
    · rfl
    · simp [hv', hw'] at hv hw
      linarith only [hv, hw, hp, h₂]
    · simp [hv', hw'] at hv hw
      linarith only [hv, hw, hp, h₁]
    · rfl
  simpa [F, Fintype.card_fun] using Fintype.card_le_of_injective i hinj

private lemma signed_pure_impossible (hm : 4 ≤ m)
    (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    (hF : IntervalColsIndep L (freeCoords x))
    (hc : (freeCoords x).card ≤ m - 2)
    (θ : ℝ) (hs : ∑ j ∈ freeCoords x, intervalSpread L j = 2 * θ)
    (hhalf : ∀ j ∈ freeCoords x, x j = 1 / 2)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * θ)
    (R : Finset (Fin m)) (hR : R ≠ Finset.univ)
    (u : ℝ) (hu : u = 1 ∨ u = -1)
    (hsep : ∃ l : Fin m, ∃ y : Base d, ∀ i ∈ R,
      0 < u * ((L l y - L l x) - (L i y - L i x)))
    (hbad : ∀ b : Corner d, matches x b → ∃ i ∈ R, ∃ k : Fin m,
      θ ≤ u * ((L k (cornerVec b) - L k x) -
        (L i (cornerVec b) - L i x))) :
    False := by
  have hsl : ∀ i k j, u * (intervalSlope L i j - intervalSlope L k j) ≤
      intervalSpread L j := by
    intro i k j
    rcases hu with h | h
    · rw [h, one_mul]
      exact slope_sub_le L i k j
    · rw [h, neg_one_mul]
      linarith [slope_sub_le L k i j]
  have hsat : ∀ b : Corner d, matches x b →
      ∃ i ∈ R, ∃ k : Fin m, ∀ j ∈ freeCoords x,
        u * (intervalSlope L k j - intervalSlope L i j) =
          if b j then intervalSpread L j else -intervalSpread L j := by
    intro b hb
    obtain ⟨i, hi, k, hk⟩ := hbad b hb
    let a := fun j => u * ((cornerVec b j - x j) *
      (intervalSlope L k j - intervalSlope L i j))
    have ha : (∑ j ∈ freeCoords x, a j) =
        u * ((L k (cornerVec b) - L k x) - (L i (cornerVec b) - L i x)) := by
      have hv := pair_increment_face L (fun _ => 0) k i x hx b hb
      unfold pairGap at hv
      dsimp [a]
      rw [← Finset.mul_sum, ← hv]
      ring
    have hle : ∀ j ∈ freeCoords x, a j ≤ intervalSpread L j * (1 / 2) := by
      intro j hj
      dsimp [a]
      rw [hhalf j hj]
      cases hbj : b j <;> simp [cornerVec, hbj] <;>
        linarith only [hsl i k j, hsl k i j]
    have heq : ∀ j ∈ freeCoords x, a j = intervalSpread L j * (1 / 2) := by
      intro j hj
      apply le_antisymm (hle j hj)
      by_contra h
      have hlt : (∑ j ∈ freeCoords x, a j) <
          ∑ j ∈ freeCoords x, intervalSpread L j * (1 / 2) :=
        Finset.sum_lt_sum hle ⟨j, hj, lt_of_not_ge h⟩
      rw [← Finset.sum_mul, hs, ha] at hlt
      linarith only [hlt, hk]
    refine ⟨i, hi, k, ?_⟩
    intro j hj
    have h := heq j hj
    dsimp [a] at h
    rw [hhalf j hj] at h
    cases hbj : b j <;> simp [cornerVec, hbj] at h ⊢ <;> linarith only [h]
  by_cases he : (freeCoords x).card = m - 2
  · have hcount := saturated_pattern_count L x hF R u hsl hsat
    have hpow := pattern_power_bound (freeCoords x).card (by omega)
    have hlt : R.card < m := by
      simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hR)
    omega
  obtain ⟨l, y, hy⟩ := hsep
  obtain ⟨c, hrep⟩ := saturated_columns_span L _ hF (by omega) θ hs hbudget x y
  let b : Corner d := fun j =>
    if j ∈ freeCoords x then decide (c j < 0) else nearest x j
  have hb : matches x b := by
    intro j
    constructor
    · intro h
      have hj : j ∉ freeCoords x := by simp [freeCoords, h]
      simpa [b, hj] using (nearest_matches x j).1 h
    · intro h
      have hj : j ∉ freeCoords x := by simp [freeCoords, h]
      simpa [b, hj] using (nearest_matches x j).2 h
  obtain ⟨i, hi, k, hk⟩ := hsat b hb
  have hpos := hy i hi
  rw [hrep l i, Finset.mul_sum] at hpos
  apply (not_lt_of_ge _ hpos)
  apply Finset.sum_nonpos
  intro j hj
  have h := hk j hj
  rw [mul_left_comm]
  by_cases hneg : c j < 0
  · simp [b, hj, hneg] at h
    apply mul_nonpos_of_nonpos_of_nonneg hneg.le
    linarith only [h, hsl k l j]
  · simp [b, hj, hneg] at h
    apply mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hneg)
    linarith only [h, hsl l k j]

private lemma weighted_pure_equality (hm : 4 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (h₁ : 2 * θ ≤ intervalMinLen s)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * θ)
    (p : Dir d) (hp : p ∈ movingIntervalsBody L s)
    (hF : IntervalColsIndep L (freeCoords p.1))
    (hc : (freeCoords p.1).card ≤ m - 2)
    (hI : lowerReq L p ≠ Finset.univ)
    (hJ : upperReq L s p ≠ Finset.univ)
    (hpure : pureReq (lowerReq L p) (upperReq L s p))
    (he : weightedDist L p.1 (nearest p.1) = θ) :
    ∃ b : Corner d, matches p.1 b ∧
      (intervalGap L s (cornerVec b) < 0 ∨
       midReq L s (lowerReq L p) (upperReq L s p) (cornerVec b) θ) := by
  obtain ⟨hs, hhalf⟩ :=
    nearest_equality_half L p.1 hp.1 hF θ (hbudget _ hF hc) he
  by_contra hnone
  have hcross : ∀ b : Corner d, matches p.1 b →
      0 ≤ intervalGap L s (cornerVec b) := by
    intro b hb
    exact le_of_not_gt fun h => hnone ⟨b, hb, Or.inl h⟩
  have hfail : ∀ b : Corner d, matches p.1 b →
      ¬ midReq L s (lowerReq L p) (upperReq L s p) (cornerVec b) θ := by
    intro b hb h
    exact hnone ⟨b, hb, Or.inr h⟩
  rcases hpure with hu | hl
  · refine signed_pure_impossible hm L p.1 hp.1 hF hc θ hs hhalf hbudget
      (upperReq L s p) hJ (-1) (Or.inr rfl) ?_ ?_
    · have hmiss : ∃ l, l ∉ upperReq L s p := by
        by_contra h
        push Not at h
        exact hJ (Finset.eq_univ_of_forall h)
      obtain ⟨l, hl⟩ := hmiss
      obtain ⟨y, hy, hy'⟩ := (hn.2.2.2 l).2
      have hlt : p.2 < L l p.1 + s l := by
        apply lt_of_le_of_ne (hp.2 l).2
        exact fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      refine ⟨l, y.1, ?_⟩
      intro i hi
      have hi' : p.2 = L i p.1 + s i := (Finset.mem_filter.mp hi).2
      linarith only [hlt, hi', hy', (hy.2 i).2]
    · intro b hb
      have hbad : ¬ ∀ i ∈ upperReq L s p,
          intervalUpperSlack L s i (cornerVec b) <
            θ + intervalGap L s (cornerVec b) / 2 := by
        intro h
        exact hfail b hb ⟨by simp [hu], h⟩
      push Not at hbad
      obtain ⟨i, hi, hbad⟩ := hbad
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf'
        (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
        (fun k => L k (cornerVec b) + s k)
      unfold intervalUpperSlack at hbad
      rw [hk] at hbad
      have hi' : p.2 = L i p.1 + s i := (Finset.mem_filter.mp hi).2
      exact ⟨i, hi, k, by
        linarith only [hbad, hi', (hp.2 k).2, hcross b hb]⟩
  · refine signed_pure_impossible hm L p.1 hp.1 hF hc θ hs hhalf hbudget
      (lowerReq L p) hI 1 (Or.inl rfl) ?_ ?_
    · have hmiss : ∃ l, l ∉ lowerReq L p := by
        by_contra h
        push Not at h
        exact hI (Finset.eq_univ_of_forall h)
      obtain ⟨l, hl⟩ := hmiss
      obtain ⟨y, hy, hy'⟩ := (hn.2.2.2 l).1
      have hlt : L l p.1 < p.2 := by
        apply lt_of_le_of_ne (hp.2 l).1
        exact fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)
      refine ⟨l, y.1, ?_⟩
      intro i hi
      have hi' : p.2 = L i p.1 := (Finset.mem_filter.mp hi).2
      linarith only [hlt, hi', hy', (hy.2 i).1]
    · intro b hb
      have hbad : ¬ ∀ i ∈ lowerReq L p,
          intervalLowerSlack L i (cornerVec b) <
            θ + intervalGap L s (cornerVec b) / 2 := by
        intro h
        exact hfail b hb ⟨h, by simp [hl]⟩
      push Not at hbad
      obtain ⟨i, hi, hbad⟩ := hbad
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
        (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
        (fun k => L k (cornerVec b))
      unfold intervalLowerSlack at hbad
      rw [hk] at hbad
      have hi' : p.2 = L i p.1 := (Finset.mem_filter.mp hi).2
      exact ⟨i, hi, k, by
        linarith only [hbad, hi', (hp.2 k).1, hcross b hb]⟩

private lemma weighted_pure_corner (hm : 4 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (h₁ : 2 * θ ≤ intervalMinLen s)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * θ)
    (p : Dir d) (hp : p ∈ movingIntervalsBody L s)
    (hF : IntervalColsIndep L (freeCoords p.1))
    (hc : (freeCoords p.1).card ≤ m - 1)
    (hr : (freeCoords p.1).card + 1 ≤
      (lowerReq L p).card + (upperReq L s p).card)
    (hpure : pureReq (lowerReq L p) (upperReq L s p)) :
    ∃ b : Corner d, matches p.1 b ∧
      (intervalGap L s (cornerVec b) < 0 ∨
       midReq L s (lowerReq L p) (upperReq L s p) (cornerVec b) θ) := by
  have hnear := nearest_bound L p.1 hp.1
  have hmatch := nearest_matches p.1
  have hdist : weightedDist L p.1 (nearest p.1) < intervalMinLen s := by
    by_cases h : (freeCoords p.1).card ≤ m - 2
    · have hs := hbudget _ hF h
      linarith
    · have hs := budget_one_extra hm L θ hbudget _ hF (by omega)
      linarith
  by_cases hI : lowerReq L p = Finset.univ
  · exact ⟨_, hmatch, Or.inl (gap_of_all_lower L s p hI hp.1 _ hmatch hdist)⟩
  by_cases hJ : upperReq L s p = Finset.univ
  · exact ⟨_, hmatch, Or.inl (gap_of_all_upper L s p hJ hp.1 _ hmatch hdist)⟩
  have hc' := pure_rank _ _ _ hpure hr hI hJ hm
  have hs := hbudget _ hF hc'
  have hd : weightedDist L p.1 (nearest p.1) ≤ θ := by linarith
  rcases hd.eq_or_lt with he | hlt
  · exact weighted_pure_equality hm L s hn θ hθ h₁ hbudget p hp hF hc'
      hI hJ hpure he
  refine ⟨_, hmatch, ?_⟩
  by_cases hg : intervalGap L s (cornerVec (nearest p.1)) < 0
  · exact Or.inl hg
  · right
    have h := within_of_zero L s (lowerReq L p) (upperReq L s p) p.1 hp.1
      (lower_tight_zero L s p hp) (upper_tight_zero L s p hp) _ hmatch
    exact within_mid L s h (by linarith)

private lemma prefix_split (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    (r : ℝ) (hsum : ∑ j ∈ freeCoords x, intervalSpread L j ≤ 2 * r) :
    ∃ S : Finset (Fin d), S ⊆ freeCoords x ∧
      (∀ A, A ⊂ S → weightedDist L x (maskCorner x A) ≤ r) ∧
      (∀ A, A ⊆ freeCoords x \ S → weightedDist L x (maskCorner x A) ≤ r) := by
  let T := (freeCoords x).powerset.filter fun A =>
    r < weightedDist L x (maskCorner x A)
  by_cases ht : T.Nonempty
  · obtain ⟨S, hs, hmin⟩ := Finset.exists_min_image T Finset.card ht
    have hS : S ⊆ freeCoords x := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hfar := (Finset.mem_filter.mp hs).2
    refine ⟨S, hS, ?_, ?_⟩
    · intro A hA
      by_contra h
      have ha : A ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hA.1.trans hS), lt_of_not_ge h⟩
      exact (not_lt_of_ge (hmin A ha)) (Finset.card_lt_card hA)
    · intro A hA
      have he := mask_dist_add L x hx S hS
      exact (mask_dist_mono L x hx hA).trans (by linarith)
  · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · intro A hA
      exact False.elim (hA.2 (Finset.empty_subset _))
    · intro A hA
      apply le_of_not_gt
      intro h
      exact ht ⟨A, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hA.trans Finset.sdiff_subset), h⟩⟩

private def maskGain (L : Rows d m) (x : Base d) (i k : Fin m) (j : Fin d) : ℝ :=
  (if nearest x j then (-1 : ℝ) else 1) *
    (intervalSlope L i j - intervalSlope L k j)

private lemma mask_pair_increment (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (i k : Fin m) (A : Finset (Fin d)) :
    pairGap L s i k (cornerVec (maskCorner x A)) =
      pairGap L s i k (cornerVec (nearest x)) + ∑ j ∈ A, maskGain L x i k j := by
  have he : pairGap L s i k (cornerVec (maskCorner x A)) -
      pairGap L s i k (cornerVec (nearest x)) = ∑ j ∈ A, maskGain L x i k j := by
    rw [pair_increment]
    calc
      _ = ∑ j ∈ A, (cornerVec (maskCorner x A) j - cornerVec (nearest x) j) *
          (intervalSlope L i j - intervalSlope L k j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp [maskCorner, flipCoords, cornerVec, hj]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        cases hb : nearest x j <;>
          simp [maskGain, maskCorner, flipCoords, cornerVec, hj, hb]
  linarith

private lemma fractional_pair_increment (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (hx : x ∈ unitCube d) (i k : Fin m) :
    pairGap L s i k x = pairGap L s i k (cornerVec (nearest x)) +
      ∑ j ∈ freeCoords x, |cornerVec (nearest x) j - x j| * maskGain L x i k j := by
  have he : pairGap L s i k x - pairGap L s i k (cornerVec (nearest x)) =
      ∑ j ∈ freeCoords x, |cornerVec (nearest x) j - x j| * maskGain L x i k j := by
    rw [pair_increment]
    calc
      _ = ∑ j ∈ freeCoords x, (x j - cornerVec (nearest x) j) *
          (intervalSlope L i j - intervalSlope L k j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        rw [corner_eq_off_free hx (nearest_matches x) hj, sub_self, zero_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have h₀ : 0 ≤ x j := (hx j).1
        have h₁ : 0 ≤ 1 - x j := sub_nonneg.mpr (hx j).2
        cases hb : nearest x j <;>
          simp [maskGain, cornerVec, hb, abs_of_nonneg h₀, abs_of_nonneg h₁] <;>
          ring
  linarith

private lemma half_gain_bound (x : Base d) (hx : x ∈ unitCube d)
    (g : Fin d → ℝ) (A : Finset (Fin d)) :
    2 * (∑ j ∈ A, |cornerVec (nearest x) j - x j| * g j) ≤
      ∑ j ∈ A.filter (fun j => 0 < g j), g j := by
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : 0 < g j
  · rw [if_pos hj]
    nlinarith [mul_le_mul_of_nonneg_right (nearest_coord x hx j) hj.le]
  · rw [if_neg hj]
    have he := mul_nonpos_of_nonneg_of_nonpos
      (abs_nonneg (cornerVec (nearest x) j - x j)) (le_of_not_gt hj)
    linarith

private lemma prefix_pair_choice (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (hx : x ∈ unitCube d) (r : ℝ)
    (hn : weightedDist L x (nearest x) ≤ r)
    (S : Finset (Fin d)) (hs : S ⊆ freeCoords x)
    (hproper : ∀ A, A ⊂ S → weightedDist L x (maskCorner x A) ≤ r)
    (hcomp : ∀ A, A ⊆ freeCoords x \ S → weightedDist L x (maskCorner x A) ≤ r)
    (i k : Fin m) :
    (∃ b : Corner d, matches x b ∧ weightedDist L x b ≤ r ∧
      pairGap L s i k x ≤ pairGap L s i k (cornerVec b)) ∨
    (r < weightedDist L x (maskCorner x S) ∧
      ∃ b : Corner d, matches x b ∧ weightedDist L x b ≤ r ∧
        2 * pairGap L s i k x <
          pairGap L s i k (cornerVec (maskCorner x S)) +
          pairGap L s i k (cornerVec b)) := by
  let g := maskGain L x i k
  let f := fun j => |cornerVec (nearest x) j - x j| * g j
  let T := freeCoords x \ S
  let P := S.filter fun j => 0 < g j
  let Q := T.filter fun j => 0 < g j
  have hp : P ⊆ S := Finset.filter_subset _ _
  have hq : Q ⊆ T := Finset.filter_subset _ _
  have hmP := mask_matches x (hp.trans hs)
  have hmQ := mask_matches x (hq.trans Finset.sdiff_subset)
  have hdQ := hcomp Q hq
  have hP : 2 * (∑ j ∈ S, f j) ≤ ∑ j ∈ P, g j :=
    half_gain_bound x hx g S
  have hQ : 2 * (∑ j ∈ T, f j) ≤ ∑ j ∈ Q, g j :=
    half_gain_bound x hx g T
  have hsplit : (∑ j ∈ T, f j) + (∑ j ∈ S, f j) = ∑ j ∈ freeCoords x, f j :=
    Finset.sum_sdiff hs
  have hx' : pairGap L s i k x = pairGap L s i k (cornerVec (nearest x)) +
      ∑ j ∈ freeCoords x, f j := fractional_pair_increment L s x hx i k
  have hp' : pairGap L s i k (cornerVec (maskCorner x P)) =
      pairGap L s i k (cornerVec (nearest x)) + ∑ j ∈ P, g j :=
    mask_pair_increment L s x i k P
  have hq' : pairGap L s i k (cornerVec (maskCorner x Q)) =
      pairGap L s i k (cornerVec (nearest x)) + ∑ j ∈ Q, g j :=
    mask_pair_increment L s x i k Q
  by_cases hqgood : pairGap L s i k x ≤ pairGap L s i k (cornerVec (maskCorner x Q))
  · exact Or.inl ⟨_, hmQ, hdQ, hqgood⟩
  have hpgood : pairGap L s i k x ≤ pairGap L s i k (cornerVec (maskCorner x P)) := by
    linarith only [hP, hQ, hsplit, hx', hp', hq', hqgood]
  by_cases hdP : weightedDist L x (maskCorner x P) ≤ r
  · exact Or.inl ⟨_, hmP, hdP, hpgood⟩
  have he : P = S := by
    apply Finset.Subset.antisymm hp
    by_contra h
    exact hdP (hproper P ⟨hp, h⟩)
  have hfar : r < weightedDist L x (maskCorner x S) := by
    rw [← he]
    exact lt_of_not_ge hdP
  have hg : ∀ j ∈ S, 0 < g j := by
    intro j hj
    have hj' : j ∈ P := he.symm ▸ hj
    exact (Finset.mem_filter.mp hj').2
  obtain ⟨j, hj, hj'⟩ := mask_far_coord L x hx hn hfar
  have hstrict : 2 * (∑ j ∈ S, f j) < ∑ j ∈ S, g j := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro a ha
      dsimp [f]
      nlinarith [mul_le_mul_of_nonneg_right (nearest_coord x hx a) (hg a ha).le]
    · refine ⟨j, hj, ?_⟩
      dsimp [f]
      nlinarith [mul_lt_mul_of_pos_right hj' (hg j hj)]
  have hs' : pairGap L s i k (cornerVec (maskCorner x S)) =
      pairGap L s i k (cornerVec (nearest x)) + ∑ j ∈ S, g j :=
    mask_pair_increment L s x i k S
  exact Or.inr ⟨hfar, _, hmQ, hdQ, by
    linarith only [hstrict, hQ, hsplit, hx', hs', hq']⟩

private lemma adjacent_gap_bound (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (A : Finset (Fin d)) (j : Fin d) (hj : j ∈ A) :
    intervalGap L s (cornerVec (maskCorner x A)) ≤
      intervalGap L s (cornerVec (maskCorner x (A.erase j))) + intervalSpread L j := by
  let b := maskCorner x A
  let c := maskCorner x (A.erase j)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k (cornerVec b))
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun a => L a (cornerVec b) + s a)
  have he : intervalGap L s (cornerVec b) = pairGap L s i k (cornerVec b) := by
    unfold intervalGap pairGap
    rw [hi, hk]
  have ha := mask_pair_increment L s x i k A
  have hc := mask_pair_increment L s x i k (A.erase j)
  have hsum := Finset.sum_erase_add A (maskGain L x i k) hj
  have hg : maskGain L x i k j ≤ intervalSpread L j := by
    unfold maskGain
    cases hb : nearest x j
    · simpa using slope_sub_le L i k j
    · simp only [if_true, neg_one_mul]
      linarith [slope_sub_le L k i j]
  change intervalGap L s (cornerVec b) ≤ intervalGap L s (cornerVec c) + _
  rw [he]
  have hp := pairGap_le L s i k (cornerVec c)
  dsimp [b, c] at hp ⊢
  linarith only [ha, hc, hsum, hg, hp]

private lemma saturated_opposite (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (hx : x ∈ unitCube d) (b : Corner d) (hb : matches x b)
    (i k : Fin m)
    (hsat : weightedDist L x b ≤ pairGap L s i k x - pairGap L s i k (cornerVec b)) :
    pairGap L s i k (cornerVec (flipCoords b (freeCoords x))) -
      pairGap L s i k (cornerVec b) =
      ∑ j ∈ freeCoords x, intervalSpread L j := by
  let F := freeCoords x
  let u := fun j => intervalSlope L i j - intervalSlope L k j
  let a := fun j => (x j - cornerVec b j) * u j
  let c := fun j => intervalSpread L j * |cornerVec b j - x j|
  have hle : ∀ j ∈ F, a j ≤ c j := by
    intro j _
    have h := mul_le_mul_of_nonneg_left (slope_sub_abs_le L i k j)
      (abs_nonneg (x j - cornerVec b j))
    dsimp [a, c, u]
    rw [abs_sub_comm (cornerVec b j), mul_comm (intervalSpread L j)]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact h)
  have hsum : (∑ j ∈ F, c j) ≤ ∑ j ∈ F, a j := by
    have he := pair_increment_face L s i k x hx b hb
    have hneg : (∑ j ∈ F, a j) =
        -(∑ j ∈ freeCoords x, (cornerVec b j - x j) *
          (intervalSlope L i j - intervalSlope L k j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a, u]
      ring
    change weightedDist L x b ≤ _
    linarith only [hneg, he, hsat]
  have heq : ∀ j ∈ F, a j = c j := by
    intro j hj
    apply le_antisymm (hle j hj)
    by_contra h
    have hlt : (∑ j ∈ F, a j) < ∑ j ∈ F, c j :=
      Finset.sum_lt_sum hle ⟨j, hj, lt_of_not_ge h⟩
    exact (not_lt_of_ge hsum) hlt
  let b' := flipCoords b F
  have hb' : matches x b' := flip_matches hb (Finset.Subset.refl _)
  have h₁ := pair_increment_face L s i k x hx b hb
  have h₂ := pair_increment_face L s i k x hx b' hb'
  have hd : pairGap L s i k (cornerVec b') - pairGap L s i k (cornerVec b) =
      ∑ j ∈ F, ((cornerVec b' j - x j) * u j - (cornerVec b j - x j) * u j) := by
    rw [Finset.sum_sub_distrib]
    dsimp [F, u]
    linarith only [h₁, h₂]
  change pairGap L s i k (cornerVec b') - pairGap L s i k (cornerVec b) = _
  rw [hd]
  apply Finset.sum_congr rfl
  intro j hj
  have hfrac : 0 < x j ∧ x j < 1 := (Finset.mem_filter.mp hj).2
  have he := heq j hj
  dsimp [a, c] at he
  cases hbj : b j
  · have hj' : 0 ≤ x j := hfrac.1.le
    simp [cornerVec, hbj, abs_of_nonneg hj'] at he
    have hu : u j = intervalSpread L j := by
      apply mul_left_cancel₀ hfrac.1.ne'
      linarith
    simp [b', flipCoords, cornerVec, hj, hbj, hu]
    <;> ring
  · have hj' : 0 < 1 - x j := by linarith
    simp [cornerVec, hbj, abs_of_pos hj'] at he
    have hu : u j = -intervalSpread L j := by
      apply mul_left_cancel₀ hj'.ne'
      linarith
    simp [b', flipCoords, cornerVec, hj, hbj, hu]
    <;> ring

private lemma mixed_pair_nonneg (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (q : Base d)
    (hD : ∀ i ∈ I, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ J, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q) :
    ∀ i ∈ I, ∀ j ∈ J, 0 ≤ pairGap L s i j q := by
  intro i hi j hj
  rw [pairGap_eq, hD i hi, hE j hj, sub_zero, sub_zero]
  exact hg

private lemma mixed_near_crossing (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (q : Base d) (hq : q ∈ unitCube d)
    (hD : ∀ i ∈ I, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ J, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (r : ℝ) (hr : 0 < r)
    (hsum : ∑ j ∈ freeCoords q, intervalSpread L j ≤ 2 * r)
    (b : Corner d) (hb : matches q b)
    (hnear : weightedDist L q b ≤ (∑ j ∈ freeCoords q, intervalSpread L j) / 2)
    (hc : 0 ≤ intervalGap L s (cornerVec b)) :
    (within L s I J (cornerVec b) r ∧
      ∀ i ∈ I, ∀ j ∈ J, -r < pairGap L s i j (cornerVec b)) ∨
    (∃ c : Corner d, matches q c ∧ r ≤ intervalGap L s (cornerVec c) ∧
      within L s I J (cornerVec c) r) := by
  have hd : weightedDist L q b ≤ r := by linarith
  have hw := within_mono L s (within_of_zero L s I J q hq hD hE b hb) hd
  by_cases hp : ∀ i ∈ I, ∀ j ∈ J, -r < pairGap L s i j (cornerVec b)
  · exact Or.inl ⟨hw, hp⟩
  push Not at hp
  obtain ⟨i, hi, j, hj, hbad⟩ := hp
  have hq' := mixed_pair_nonneg L s I J q hD hE hg i hi j hj
  have hv := (abs_le.mp (pair_variation L s i j q hq b hb)).1
  have hs : weightedDist L q b ≤
      pairGap L s i j q - pairGap L s i j (cornerVec b) := by linarith
  let c := flipCoords b (freeCoords q)
  have hc' : matches q c := flip_matches hb (Finset.Subset.refl _)
  have he := saturated_opposite L s q hq b hb i j hs
  have hdist := dist_opposite L q hq b
  have hd' : weightedDist L q c ≤ r := by
    dsimp [c]
    linarith
  have hw' := within_mono L s (within_of_zero L s I J q hq hD hE c hc') hd'
  have htot : (∑ j ∈ freeCoords q, intervalSpread L j) = 2 * r := by
    linarith only [hnear, hsum, hv, hbad, hq']
  have hgap : r ≤ pairGap L s i j (cornerVec c) := by
    dsimp [c]
    linarith only [he, htot, hv, hq', hd]
  exact Or.inr ⟨c, hc', hgap.trans (pairGap_le L s i j _), hw'⟩

private lemma mixed_rounding (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (q : Base d) (hq : q ∈ unitCube d)
    (hD : ∀ i ∈ I, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ J, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (r : ℝ) (hr : 0 < r)
    (hsum : ∑ j ∈ freeCoords q, intervalSpread L j ≤ 2 * r)
    (hpos : ∀ j ∈ freeCoords q, 0 < intervalSpread L j)
    (cap : ℝ) (hcap : 0 < cap)
    (hind : ∀ j ∈ freeCoords q, intervalSpread L j ≤ cap) :
    (∃ b : Corner d, matches q b ∧
      0 ≤ intervalGap L s (cornerVec b) ∧
      within L s I J (cornerVec b) r ∧
      (r ≤ intervalGap L s (cornerVec b) ∨
        ∀ i ∈ I, ∀ j ∈ J, -r < pairGap L s i j (cornerVec b))) ∨
    (∃ b : Corner d, matches q b ∧
      intervalGap L s (cornerVec b) < cap ∧
      ∀ i ∈ I, ∀ j ∈ J, 0 < pairGap L s i j (cornerVec b)) := by
  let R := (∑ j ∈ freeCoords q, intervalSpread L j) / 2
  have hn : weightedDist L q (nearest q) ≤ R := nearest_bound L q hq
  by_cases hcross : ∃ b : Corner d, matches q b ∧ weightedDist L q b ≤ R ∧
      0 ≤ intervalGap L s (cornerVec b)
  · obtain ⟨b, hb, hd, hc⟩ := hcross
    left
    rcases mixed_near_crossing L s I J q hq hD hE hg r hr hsum b hb hd hc with h | h
    · exact ⟨b, hb, hc, h.1, Or.inr h.2⟩
    · obtain ⟨c, hc', hlarge, hw⟩ := h
      exact ⟨c, hc', hr.le.trans hlarge, hw, Or.inl hlarge⟩
  have hopen : ∀ b : Corner d, matches q b → weightedDist L q b ≤ R →
      intervalGap L s (cornerVec b) < 0 := by
    intro b hb hd
    exact lt_of_not_ge fun h => hcross ⟨b, hb, hd, h⟩
  obtain ⟨S, hs, hproper, hcomp⟩ := prefix_split L q hq R (by dsimp [R]; linarith)
  have hstart := mixed_pair_nonneg L s I J q hD hE hg
  have hfar : ∀ i ∈ I, ∀ j ∈ J,
      R < weightedDist L q (maskCorner q S) ∧
      0 < pairGap L s i j (cornerVec (maskCorner q S)) := by
    intro i hi j hj
    have hq' := hstart i hi j hj
    rcases prefix_pair_choice L s q hq R hn S hs hproper hcomp i j with h | h
    · obtain ⟨b, hb, hd, hp⟩ := h
      have hneg := (pairGap_le L s i j (cornerVec b)).trans_lt (hopen b hb hd)
      linarith
    · obtain ⟨hfar, b, hb, hd, hp⟩ := h
      have hneg := (pairGap_le L s i j (cornerVec b)).trans_lt (hopen b hb hd)
      exact ⟨hfar, by linarith⟩
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hJ
  obtain ⟨k, hk, _⟩ := mask_far_coord L q hq hn (hfar i hi j hj).1
  have hsub : S.erase k ⊂ S := by
    refine ⟨Finset.erase_subset _ _, ?_⟩
    intro h
    exact Finset.notMem_erase k S (h hk)
  have hn' := hopen (maskCorner q (S.erase k))
    (mask_matches q (hsub.1.trans hs)) (hproper _ hsub)
  have hadj := adjacent_gap_bound L s q S k hk
  have hbound := hind k (hs hk)
  exact Or.inr ⟨_, mask_matches q hs, by linarith,
    fun a ha c hc => (hfar a ha c hc).2⟩

private lemma mixed_weighted_corner (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (q : Base d) (hq : q ∈ unitCube d)
    (hD : ∀ i ∈ I, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ J, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (θ : ℝ) (hθ : 0 < θ)
    (hsum : ∑ j ∈ freeCoords q, intervalSpread L j ≤ 2 * θ)
    (hF : IntervalColsIndep L (freeCoords q)) :
    ∃ b : Corner d, matches q b ∧ 0 ≤ intervalGap L s (cornerVec b) ∧
      midReq L s I J (cornerVec b) θ := by
  have hind : ∀ j ∈ freeCoords q, intervalSpread L j ≤ 2 * θ := by
    intro j hj
    exact le_trans
      (Finset.single_le_sum (fun k _ => spread_nonneg L k) hj) hsum
  have hpos : ∀ j ∈ freeCoords q, 0 < intervalSpread L j :=
    fun _ hj => spread_pos_of_indep L _ hF hj
  rcases mixed_rounding L s I J hI hJ q hq hD hE hg θ hθ hsum hpos
      (2 * θ) (by linarith) hind with h | h
  · obtain ⟨b, hb, hc, hw, hgood⟩ := h
    refine ⟨b, hb, hc, ?_⟩
    rcases hgood with hcross | hpairs
    · exact within_mid L s hw (by linarith)
    · by_cases hcross : 0 < intervalGap L s (cornerVec b)
      · exact within_mid L s hw (by linarith)
      have he : intervalGap L s (cornerVec b) = 0 :=
        le_antisymm (le_of_not_gt hcross) hc
      obtain ⟨i₀, hi₀⟩ := hI
      obtain ⟨j₀, hj₀⟩ := hJ
      constructor
      · intro i hi
        have h := hpairs i hi j₀ hj₀
        rw [pairGap_eq] at h
        linarith [upperSlack_nonneg L s j₀ (cornerVec b)]
      · intro j hj
        have h := hpairs i₀ hi₀ j hj
        rw [pairGap_eq] at h
        linarith [lowerSlack_nonneg L i₀ (cornerVec b)]
  · obtain ⟨b, hb, hcap, hpairs⟩ := h
    have hw := positive_pairs_within L s hI hJ hpairs
    obtain ⟨i, hi⟩ := hI
    obtain ⟨j, hj⟩ := hJ
    have hc := (hpairs i hi j hj).trans_le (pairGap_le L s i j (cornerVec b))
    exact ⟨b, hb, hc.le, within_mid L s hw (by linarith)⟩

private lemma weighted_vertex_corner (hm : 4 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (h₁ : 2 * θ ≤ intervalMinLen s)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * θ)
    (p : Dir d) (hp : IsVertex (movingIntervalsBody L s) p) :
    ∃ b : Corner d, matches p.1 b ∧
      ((intervalGap L s (cornerVec b) < 0 ∧
        pureReq (lowerReq L p) (upperReq L s p)) ∨
       (0 ≤ intervalGap L s (cornerVec b) ∧
        midReq L s (lowerReq L p) (upperReq L s p) (cornerVec b) θ)) := by
  have hmem : p ∈ movingIntervalsBody L s := hp.1
  obtain ⟨hF, hc, hr, hmove⟩ :=
    lemma_Z_move (by omega : 2 ≤ m) L s hn p hp
  by_cases hpure : pureReq (lowerReq L p) (upperReq L s p)
  · obtain ⟨b, hb, h⟩ :=
      weighted_pure_corner hm L s hn θ hθ h₁ hbudget p hmem hF hc hr hpure
    refine ⟨b, hb, ?_⟩
    by_cases hg : intervalGap L s (cornerVec b) < 0
    · exact Or.inl ⟨hg, hpure⟩
    · exact Or.inr ⟨le_of_not_gt hg, h.resolve_left hg⟩
  · have hI : (lowerReq L p).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hpure (Or.inl h)
    have hJ : (upperReq L s p).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hpure (Or.inr h)
    obtain ⟨q, hq, hoff, hcard, hD, hE, hg⟩ := hmove hI hJ
    have hF' := indep_mono L hF (freeCoords_subset hoff)
    obtain ⟨b, hb, hcross, hmid⟩ :=
      mixed_weighted_corner L s _ _ hI hJ q hq hD hE hg θ hθ
        (hbudget _ hF' hcard) hF'
    exact ⟨b, matches_trans hoff hb, Or.inr ⟨hcross, hmid⟩⟩

private lemma affine_mix (f : Base d →ᵃ[ℝ] ℝ) (x y : Base d)
    (a b : ℝ) (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have hx := affine_increment f 0 x
  have hy := affine_increment f 0 y
  have h := affine_increment f 0 (a • x + b • y)
  rw [sub_zero] at hx hy
  simp only [sub_zero, map_add, map_smul, smul_eq_mul] at h
  rw [← hx, ← hy] at h
  have hc : (a + b) * f 0 = f 0 := by rw [hab, one_mul]
  linarith only [h, hc]

private lemma extend_tight_profile {ι : Type} [Fintype ι]
    (f : ι → Dir d → ℝ) (p q : Dir d)
    (hp : ∀ i, 0 ≤ f i p)
    (he : ∀ i, f i p = 0 → f i q = 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, r * (f i q - f i p) ≤ f i p := by
  let T := Finset.univ.filter fun i => f i p < f i q
  have hpos : ∀ i ∈ T, 0 < f i p := by
    intro i hi
    have hlt := (Finset.mem_filter.mp hi).2
    apply lt_of_le_of_ne (hp i)
    intro hz
    have hz' := he i hz.symm
    linarith
  by_cases ht : T.Nonempty
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image T
      (fun i => f i p / (f i q - f i p)) ht
    have hj' : 0 < f j q - f j p :=
      sub_pos.mpr (Finset.mem_filter.mp hj).2
    have hr := div_pos (hpos j hj) hj'
    refine ⟨_, hr, ?_⟩
    intro i
    by_cases hi : f i p < f i q
    · have hit : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      exact (le_div_iff₀ (sub_pos.mpr hi)).mp (hmin i hit)
    · exact (mul_nonpos_of_nonneg_of_nonpos hr.le
        (sub_nonpos.mpr (le_of_not_gt hi))).trans (hp i)
  · refine ⟨1, one_pos, ?_⟩
    intro i
    have hi : f i q ≤ f i p := by
      apply le_of_not_gt
      intro h
      exact ht ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [one_mul]
    exact (sub_nonpos.mpr hi).trans (hp i)

private lemma finite_inequalities_polytope {ι : Type} [Fintype ι]
    {K : Set (Dir d)} (hcompact : IsCompact K)
    (f : ι → Dir d → ℝ)
    (hK : ∀ p, p ∈ K ↔ ∀ i, 0 ≤ f i p)
    (hmix : ∀ i p q (a b : ℝ), a + b = 1 →
      f i (a • p + b • q) = a * f i p + b * f i q) :
    IsPolytope K := by
  have hconv : Convex ℝ K := by
    intro p hp q hq a b ha hb hab
    apply (hK _).mpr
    intro i
    rw [hmix i p q a b hab]
    exact add_nonneg (mul_nonneg ha ((hK p).mp hp i))
      (mul_nonneg hb ((hK q).mp hq i))
  let profile : Dir d → Finset ι :=
    fun p => Finset.univ.filter fun i => f i p = 0
  have hinj : Function.Injective
      (fun p : ↥(K.extremePoints ℝ) => profile p.1) := by
    intro p q he
    change profile p.1 = profile q.1 at he
    have ht : ∀ i, f i p.1 = 0 → f i q.1 = 0 := by
      intro i hi
      have hip : i ∈ profile p.1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      rw [he] at hip
      exact (Finset.mem_filter.mp hip).2
    obtain ⟨r, hr, hstay⟩ := extend_tight_profile f p.1 q.1
      ((hK _).mp p.2.1) ht
    let y : Dir d := (1 + r) • p.1 + (-r) • q.1
    have hy : y ∈ K := by
      apply (hK _).mpr
      intro i
      dsimp [y]
      rw [hmix i p.1 q.1 (1 + r) (-r) (by ring)]
      linarith only [hstay i]
    have hseg : p.1 ∈ openSegment ℝ q.1 y := by
      have hd : 0 < 1 + r := by linarith
      refine ⟨r / (1 + r), 1 / (1 + r), div_pos hr hd,
        div_pos one_pos hd, ?_, ?_⟩
      · rw [← add_div, add_comm r, div_self hd.ne']
      · dsimp [y]
        rw [smul_add, smul_smul, smul_smul,
          div_mul_cancel₀ _ hd.ne', one_smul,
          show 1 / (1 + r) * -r = -(r / (1 + r)) by ring,
          neg_smul, add_left_comm, add_neg_cancel, add_zero]
    exact Subtype.ext (p.2.2 q.2.1 hy hseg).symm
  letI : Finite ↥(K.extremePoints ℝ) := Finite.of_injective _ hinj
  have hf : (K.extremePoints ℝ).Finite := Set.toFinite _
  have hpoly : IsPolytope (convexHull ℝ (K.extremePoints ℝ)) := by
    refine ⟨hf.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
  have he := closure_convexHull_extremePoints hcompact hconv
  rw [hpoly.isClosed.closure_eq] at he
  exact he ▸ hpoly

private lemma movingIntervals_compact (L : Rows d m) (s : Fin m → ℝ) :
    IsCompact (movingIntervalsBody L s) := by
  have hcont (i : Fin m) : Continuous (fun p : Dir d => L i p.1) := by
    have he : (fun p : Dir d => L i p.1) =
        fun p : Dir d => (L i).linear p.1 + L i 0 := by
      funext p
      have h := affine_increment (L i) 0 p.1
      rw [sub_zero] at h
      exact sub_eq_iff_eq_add.mp h
    rw [he]
    exact ((L i).linear.continuous_of_finiteDimensional.comp
      continuous_fst).add continuous_const
  have hclosed : IsClosed (movingIntervalsBody L s) := by
    have he : movingIntervalsBody L s =
        (Prod.fst ⁻¹' unitCube d) ∩
          ⋂ i : Fin m, ({p : Dir d | L i p.1 ≤ p.2} ∩
            {p : Dir d | p.2 ≤ L i p.1 + s i}) := by
      apply Set.ext
      intro p
      simp [movingIntervalsBody]
    rw [he]
    refine ((isConvexBody_unitCube d).isClosed.preimage continuous_fst).inter
      (isClosed_iInter fun i => ?_)
    exact (isClosed_le (hcont i) continuous_snd).inter
      (isClosed_le continuous_snd ((hcont i).add continuous_const))
  let e : Dir d → Dir d := fun p => (p.1, L 0 p.1 + p.2)
  have he : Continuous e :=
    continuous_fst.prodMk ((hcont 0).add continuous_snd)
  have hcompact : IsCompact (unitCube d ×ˢ Set.Icc (0 : ℝ) (s 0)) :=
    (isConvexBody_unitCube d).2.1.prod isCompact_Icc
  apply (hcompact.image he).of_isClosed_subset hclosed
  intro p hp
  refine ⟨(p.1, p.2 - L 0 p.1), ⟨hp.1, ?_, ?_⟩, ?_⟩
  · exact sub_nonneg.mpr (hp.2 0).1
  · change p.2 - L 0 p.1 ≤ s 0
    linarith [(hp.2 0).2]
  · apply Prod.ext
    · rfl
    · change L 0 p.1 + (p.2 - L 0 p.1) = p.2
      ring

private lemma movingIntervals_polytope (L : Rows d m) (s : Fin m → ℝ)
    (hn : IsNormalizedMovingIntervals L s) :
    IsPolytope (movingIntervalsBody L s) := by
  let f : ((Fin d ⊕ Fin d) ⊕ (Fin m ⊕ Fin m)) → Dir d → ℝ
    | .inl (.inl j), p => p.1 j
    | .inl (.inr j), p => 1 - p.1 j
    | .inr (.inl i), p => p.2 - L i p.1
    | .inr (.inr i), p => L i p.1 + s i - p.2
  refine finite_inequalities_polytope (movingIntervals_compact L s) f ?_ ?_
  · intro p
    constructor
    · intro hp i
      rcases i with (j | j) | (i | i)
      · exact (hp.1 j).1
      · exact sub_nonneg.mpr (hp.1 j).2
      · exact sub_nonneg.mpr (hp.2 i).1
      · exact sub_nonneg.mpr (hp.2 i).2
    · intro h
      constructor
      · intro j
        exact ⟨h (.inl (.inl j)), sub_nonneg.mp (h (.inl (.inr j)))⟩
      · intro i
        exact ⟨sub_nonneg.mp (h (.inr (.inl i))),
          sub_nonneg.mp (h (.inr (.inr i)))⟩
  · intro i p q a b hab
    rcases i with (j | j) | (i | i)
    · change a * p.1 j + b * q.1 j = a * p.1 j + b * q.1 j
      rfl
    · change 1 - (a * p.1 j + b * q.1 j) =
        a * (1 - p.1 j) + b * (1 - q.1 j)
      linarith only [hab]
    · change a * p.2 + b * q.2 - L i (a • p.1 + b • q.1) =
        a * (p.2 - L i p.1) + b * (q.2 - L i q.1)
      rw [affine_mix _ _ _ _ _ hab]
      ring
    · change L i (a • p.1 + b • q.1) + s i - (a * p.2 + b * q.2) =
        a * (L i p.1 + s i - p.2) + b * (L i q.1 + s i - q.2)
      rw [affine_mix _ _ _ _ _ hab]
      have hs : (a + b) * s i = s i := by rw [hab, one_mul]
      linarith only [hs]

private lemma movingIntervals_top (L : Rows d m) (s : Fin m → ℝ)
    (hn : IsNormalizedMovingIntervals L s) :
    affineSpan ℝ (movingIntervalsBody L s) = ⊤ := by
  apply affineSpan_eq_top_of_nonempty_interior
  exact hn.2.1.mono (interior_mono (subset_convexHull ℝ _))

private lemma movingIntervals_fullDim (L : Rows d m) (s : Fin m → ℝ)
    (hn : IsNormalizedMovingIntervals L s) :
    affineDim (movingIntervalsBody L s) = d + 1 := by
  have hv : vectorSpan ℝ (movingIntervalsBody L s) = ⊤ := by
    rw [← direction_affineSpan, movingIntervals_top L s hn]
    simp
  unfold affineDim
  rw [hv, finrank_top, Module.finrank_prod]
  simp

private lemma parallelotope_number (L : Rows d m) (s : Fin m → ℝ)
    (hn : IsNormalizedMovingIntervals L s)
    (hp : IsParallelotope (movingIntervalsBody L s)) :
    illuminationNumber (movingIntervalsBody L s) = 2 ^ (d + 1) := by
  rw [illuminationNumber_of_isParallelotope hp, movingIntervals_fullDim L s hn]

private lemma corner_count (d : ℕ) :
    (Finset.univ : Finset (Corner d)).card = 2 ^ d := by
  simp [Corner, Fintype.card_fun]

private lemma count_cover (L : Rows d m) (s : Fin m → ℝ)
    (hn : IsNormalizedMovingIntervals L s)
    (W : Corner d → Finset (Dir d))
    (hne : ∀ b, (W b).Nonempty)
    (hcover : ∀ p, IsVertex (movingIntervalsBody L s) p →
      ∃ b, matches p.1 b ∧ covered L W b (lowerReq L p) (upperReq L s p)) :
    illuminationNumber (movingIntervalsBody L s) ≤
      ∑ b : Corner d, (W b).card := by
  let V := Finset.univ.biUnion W
  have hv : V.Nonempty := by
    let b : Corner d := fun _ => false
    obtain ⟨w, hw⟩ := hne b
    exact ⟨w, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hw⟩⟩
  have hV : Illuminates (movingIntervalsBody L s) (V : Set (Dir d)) := by
    apply illuminates_of_vertices (movingIntervals_polytope L s hn)
    intro p hp
    obtain ⟨b, hb, w, hw, hserv⟩ := hcover p hp
    refine ⟨w, ?_, movingIntervals_illuminatesBy_of_reqs L s hn p hp.1 b hb w hserv⟩
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hw⟩
  exact (illuminationNumber_le_of_illuminates_body hV hv).trans
    (Finset.card_biUnion_le)

private lemma count_savings (W : Corner d → Finset (Dir d))
    (A : Finset (Corner d))
    (h : ∀ b, (W b).card + (if b ∈ A then 1 else 0) ≤ 2) :
    (∑ b : Corner d, (W b).card) + A.card ≤ 2 ^ (d + 1) := by
  have hsum := Finset.sum_le_sum
    (s := (Finset.univ : Finset (Corner d))) (fun b _ => h b)
  rw [Finset.sum_add_distrib] at hsum
  have hA : (∑ b : Corner d, if b ∈ A then (1 : ℕ) else 0) = A.card := by
    rw [← Finset.sum_filter]
    simp
  rw [hA, Finset.sum_const, smul_eq_mul, corner_count] at hsum
  rw [pow_succ]
  exact hsum

private def crossedCorners (L : Rows d m) (s : Fin m → ℝ) :
    Finset (Corner d) :=
  Finset.univ.filter fun b => 0 ≤ intervalGap L s (cornerVec b)

private lemma crossed_mem (L : Rows d m) (s : Fin m → ℝ) (b : Corner d) :
    b ∈ crossedCorners L s ↔ 0 ≤ intervalGap L s (cornerVec b) := by
  simp [crossedCorners]

private lemma crossed_card (L : Rows d m) (s : Fin m → ℝ) :
    (crossedCorners L s).card = posCornerCount L s + flatCornerCount L s := by
  let P := Finset.univ.filter fun b : Corner d => 0 < intervalGap L s (cornerVec b)
  let Z := Finset.univ.filter fun b : Corner d => intervalGap L s (cornerVec b) = 0
  have hdis : Disjoint P Z := by
    rw [Finset.disjoint_left]
    intro b hb hz
    exact (ne_of_gt (Finset.mem_filter.mp hb).2) (Finset.mem_filter.mp hz).2
  have he : crossedCorners L s = P ∪ Z := by
    ext b
    simp only [crossedCorners, P, Z, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro h
      rcases h.eq_or_lt with h' | h'
      · exact Or.inr h'.symm
      · exact Or.inl h'
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  rw [he, Finset.card_union_of_disjoint hdis]
  rfl

private lemma weighted_local_lights (hm : 4 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (h₁ : 2 * θ ≤ intervalMinLen s)
    (h₂ : ∀ S : Finset (Fin m), S.card = m - 2 → θ * ∑ i ∈ S, (s i)⁻¹ ≤ 1)
    (b : Corner d) :
    ∃ V : Finset (Dir d), V.Nonempty ∧
      V.card + (if b ∈ crossedCorners L s then 1 else 0) ≤ 2 ∧
      ∀ I J,
        ((intervalGap L s (cornerVec b) < 0 ∧ pureReq I J) ∨
         (0 ≤ intervalGap L s (cornerVec b) ∧ midReq L s I J (cornerVec b) θ)) →
        ∃ w ∈ V, ServesIntervalReqs L b I J w := by
  by_cases hc : 0 ≤ intervalGap L s (cornerVec b)
  · obtain ⟨w, hw⟩ := midpoint_direction hm L s hn θ hθ h₁ h₂ b hc
    refine ⟨{w}, ⟨w, by simp⟩, ?_, ?_⟩
    · simp [crossed_mem, hc]
    · intro I J h
      rcases h with h | h
      · exact False.elim ((not_lt_of_ge hc) h.1)
      · exact ⟨w, by simp, hw I J h.2⟩
  · obtain ⟨V, hv, hcard, hservice⟩ := two_pure_lights L b
    refine ⟨V, hv, ?_, ?_⟩
    · simpa [crossed_mem, hc] using hcard
    · intro I J h
      rcases h with h | h
      · exact hservice I J h.2
      · exact False.elim (hc h.1)

private lemma weighted_saving (hm : 4 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (h₁ : 2 * θ ≤ intervalMinLen s)
    (h₂ : ∀ S : Finset (Fin m), S.card = m - 2 → θ * ∑ i ∈ S, (s i)⁻¹ ≤ 1)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * θ) :
    illuminationNumber (movingIntervalsBody L s) +
      (posCornerCount L s + flatCornerCount L s) ≤ 2 ^ (d + 1) := by
  choose W hne hcard hservice using weighted_local_lights hm L s hn θ hθ h₁ h₂
  have hc := count_cover L s hn W hne (by
    intro p hp
    obtain ⟨b, hb, h⟩ := weighted_vertex_corner hm L s hn θ hθ h₁ hbudget p hp
    exact ⟨b, hb, hservice b _ _ h⟩)
  have hs := count_savings W (crossedCorners L s) hcard
  rw [crossed_card] at hs
  omega

private lemma equality_of_saving (hm : 1 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : illuminationNumber (movingIntervalsBody L s) +
      (posCornerCount L s + flatCornerCount L s) ≤ 2 ^ (d + 1)) :
    illuminationNumber (movingIntervalsBody L s) = 2 ^ (d + 1) ↔
      IsParallelotope (movingIntervalsBody L s) := by
  constructor
  · intro he
    have hz : (crossedCorners L s).card = 0 := by
      rw [crossed_card]
      omega
    have hempty := Finset.card_eq_zero.mp hz
    have hopen : ∀ b : Corner d, intervalGap L s (cornerVec b) < 0 := by
      intro b
      apply lt_of_not_ge
      intro h
      have hb := (crossed_mem L s b).mpr h
      rw [hempty] at hb
      exact Finset.notMem_empty _ hb
    exact ((lemma_Z_open hm L s hn).2 hopen).2.mp he
  · exact parallelotope_number L s hn

end Auxiliary

/-- **Theorem 1.14 (`\label{Z:weighted}`, §16):** For `m ≥ 4` normalized moving intervals and
`θ > 0` satisfying `\eqref{Z:threshold}` and `\eqref{Z:crit}`, `(H)` holds and
`I(K) + (h + f_0) ≤ 2^(d' + 1)`. -/
theorem theorem_1_14_proof {d' m : ℕ} (hm : 4 ≤ m) [NeZero m]
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : 2 * θ ≤ intervalMinLen s)
    (hθ2 : ∀ S : Finset (Fin m), S.card = m - 2 → θ * ∑ i ∈ S, (s i)⁻¹ ≤ 1)
    (hCrit : ∀ F : Finset (Fin d'), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * θ) :
    illuminationNumber (movingIntervalsBody L s) ≤ 2 ^ (d' + 1) ∧
    (illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) ↔
      IsParallelotope (movingIntervalsBody L s)) ∧
    illuminationNumber (movingIntervalsBody L s) +
      (posCornerCount L s + flatCornerCount L s) ≤ 2 ^ (d' + 1) := by
  have hs := weighted_saving hm L s hNorm θ hθ hθ1 hθ2 hCrit
  exact ⟨by omega, equality_of_saving (by omega) L s hNorm hs, hs⟩

section Many

local notation "matches" => «matches»

variable {d m : ℕ} [NeZero m]

private def manyRadius (m : ℕ) : ℝ :=
  if m % 2 = 0 then (2 : ℝ) / (3 * ((m / 2 : ℕ) : ℝ) - 3)
  else (2 : ℝ) / (3 * ((m / 2 : ℕ) : ℝ) - 1)

private def manyTheta (m : ℕ) : ℝ := 1 / ((m : ℝ) - 2)

private def manyWidth (m : ℕ) : ℝ := 1 / ((m / 2 : ℕ) : ℝ)

private def manyHeight (m : ℕ) : ℝ := 2 * (manyRadius m - manyTheta m)

private def manyDelta (m : ℕ) : ℝ := (manyWidth m - manyHeight m) / 2

private lemma many_cap_eq (m : ℕ) :
    1 / ((m : ℝ) - 2) + 1 / (2 * ((m / 2 : ℕ) : ℝ)) =
      manyRadius m + manyDelta m := by
  unfold manyDelta manyHeight manyWidth manyTheta
  rw [div_mul_eq_div_div, div_right_comm]
  ring

private lemma many_parameters (hm : 5 ≤ m) :
    0 < manyTheta m ∧
    0 < manyHeight m ∧
    manyHeight m ≤ manyRadius m / 2 ∧
    3 * manyHeight m / 2 ≤ manyTheta m ∧
    0 < manyDelta m ∧
    manyDelta m < manyTheta m ∧
    manyRadius m + manyDelta m < 2 * manyTheta m ∧
    3 * manyRadius m / 2 < 1 ∧
    manyRadius m ≤ manyWidth m := by
  let k : ℝ := ((m / 2 : ℕ) : ℝ)
  have hk : 2 ≤ k := by
    dsimp [k]
    exact_mod_cast (show 2 ≤ m / 2 by omega)
  have hm' : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht : 0 < manyTheta m := by
    unfold manyTheta
    exact one_div_pos.mpr (by linarith)
  have hw : 0 < manyWidth m := by
    change 0 < 1 / k
    exact one_div_pos.mpr (by linarith)
  have hwlt : manyWidth m < 2 * manyTheta m := by
    change 1 / k < 2 * (1 / ((m : ℝ) - 2))
    rw [← mul_div_assoc]
    have hmk : (m : ℝ) ≤ 2 * k + 1 := by
      dsimp [k]
      exact_mod_cast (show m ≤ 2 * (m / 2) + 1 by omega)
    exact (div_lt_div_iff₀ (by linarith : 0 < k)
      (by linarith : 0 < (m : ℝ) - 2)).mpr (by linarith)
  have hbase :
      manyTheta m < manyRadius m ∧
      3 * manyRadius m ≤ 4 * manyTheta m ∧
      3 * manyRadius m / 2 < 1 ∧ manyRadius m ≤ manyWidth m := by
    by_cases he : m % 2 = 0
    · have hk' : 3 ≤ k := by
        dsimp [k]
        exact_mod_cast (show 3 ≤ m / 2 by omega)
      have hmk : (m : ℝ) = 2 * k := by
        dsimp [k]
        exact_mod_cast (show m = 2 * (m / 2) by omega)
      have hk0 : 0 < k := by linarith
      have hd : 0 < 3 * k - 3 := by linarith
      have ht0 : 0 < 2 * k - 2 := by linarith
      simp only [manyRadius, he, if_true, manyTheta, manyWidth, hmk]
      change 1 / (2 * k - 2) < 2 / (3 * k - 3) ∧
        3 * (2 / (3 * k - 3)) ≤ 4 * (1 / (2 * k - 2)) ∧
        3 * (2 / (3 * k - 3)) / 2 < 1 ∧ 2 / (3 * k - 3) ≤ 1 / k
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (div_lt_div_iff₀ ht0 hd).mpr (by linarith)
      · rw [← mul_div_assoc, ← mul_div_assoc]
        exact (div_le_div_iff₀ hd ht0).mpr (by linarith)
      · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc]
        exact (div_lt_iff₀ hd).mpr (by linarith)
      · exact (div_le_div_iff₀ hd hk0).mpr (by linarith)
    · have hmk : (m : ℝ) = 2 * k + 1 := by
        dsimp [k]
        exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
      have hk0 : 0 < k := by linarith
      have hd : 0 < 3 * k - 1 := by linarith
      have ht0 : 0 < 2 * k + 1 - 2 := by linarith
      simp only [manyRadius, he, if_false, manyTheta, manyWidth, hmk]
      change 1 / (2 * k + 1 - 2) < 2 / (3 * k - 1) ∧
        3 * (2 / (3 * k - 1)) ≤ 4 * (1 / (2 * k + 1 - 2)) ∧
        3 * (2 / (3 * k - 1)) / 2 < 1 ∧ 2 / (3 * k - 1) ≤ 1 / k
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact (div_lt_div_iff₀ ht0 hd).mpr (by linarith)
      · rw [← mul_div_assoc, ← mul_div_assoc]
        exact (div_le_div_iff₀ hd ht0).mpr (by linarith)
      · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), ← mul_div_assoc]
        exact (div_lt_iff₀ hd).mpr (by linarith)
      · exact (div_le_div_iff₀ hd hk0).mpr (by linarith)
  obtain ⟨htr, hrt, hr1, hrw⟩ := hbase
  unfold manyDelta manyHeight
  refine ⟨ht, ?_, ?_, ?_, ?_, ?_, ?_, hr1, hrw⟩ <;> linarith

private lemma lines_of_pairs (L : Rows d m) (s : Fin m → ℝ)
    {I J : Finset (Fin m)} {x : Base d} {r : ℝ}
    (hc : 0 ≤ intervalGap L s x) (hw : within L s I J x r)
    (hp : ∀ i ∈ I, ∀ j ∈ J, -r < pairGap L s i j x) :
    lineReq L s I J x r := by
  refine ⟨hw, ?_⟩
  by_cases h : ∀ j ∈ J, intervalUpperSlack L s j x < r / 2 + intervalGap L s x
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨j, hj, hbad⟩ := h
    intro i hi
    have hpair := hp i hi j hj
    rw [pairGap_eq] at hpair
    linarith

private lemma lines_of_positive_pairs (L : Rows d m) (s : Fin m → ℝ)
    {I J : Finset (Fin m)} {x : Base d} {r : ℝ} (hr : 0 < r)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hc : intervalGap L s x ≤ r)
    (hp : ∀ i ∈ I, ∀ j ∈ J, 0 < pairGap L s i j x) :
    lineReq L s I J x r := by
  have hw := positive_pairs_within L s hI hJ hp
  refine ⟨within_mono L s hw hc, Or.inl ?_⟩
  intro j hj
  linarith [hw.2 j hj]

private lemma many_mid_of_large_gap (L : Rows d m) (s : Fin m → ℝ)
    {I J : Finset (Fin m)} {x : Base d}
    (h : manyHeight m < intervalGap L s x)
    (hw : within L s I J x (manyRadius m)) :
    midReq L s I J x (manyTheta m) := by
  apply within_mid L s hw
  unfold manyHeight at h
  linarith

private lemma many_pair_disjoint (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hs : intervalMinLen s = 1)
    (x : Base d) (I J : Finset (Fin m))
    (hl : lineReq L s I J x (manyRadius m)) :
    Disjoint I J := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := many_parameters hm
  rw [Finset.disjoint_left]
  intro i hi hj
  have hlen := minLen_le s i
  rw [hs] at hlen
  have he := pairGap_eq L s i i x
  unfold pairGap at he
  rcases hl.2 with h | h
  · linarith [hl.1.1 i hi, h i hj]
  · linarith [hl.1.2 i hj, h i hi]

private lemma narrow_pair_disjoint (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hs : intervalMinLen s = 1)
    (x : Base d) (I J : Finset (Fin m))
    (hnarrow : -manyHeight m < intervalGap L s x)
    (hw : within L s I J x (manyDelta m)) :
    Disjoint I J := by
  have hk : (2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ m / 2 by omega)
  have hwidth : manyWidth m ≤ 1 := by
    unfold manyWidth
    exact (div_le_iff₀ (by linarith : 0 < ((m / 2 : ℕ) : ℝ))).mpr (by linarith)
  rw [Finset.disjoint_left]
  intro i hi hj
  have hlen := minLen_le s i
  rw [hs] at hlen
  have he := pairGap_eq L s i i x
  unfold pairGap at he
  have hD := hw.1 i hi
  have hE := hw.2 i hj
  unfold manyDelta at hD hE
  linarith

private def lowerList (L : Rows d m) (x : Base d) (r : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i => intervalLowerSlack L i x ≤ r

private def upperList (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (r : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j => intervalUpperSlack L s j x ≤ r

private def shortLowerList (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (r : ℝ) : Finset (Fin m) :=
  (lowerList L x r).filter fun i =>
    intervalLowerSlack L i x < r / 2 + intervalGap L s x

private def shortUpperList (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (r : ℝ) : Finset (Fin m) :=
  (upperList L s x r).filter fun j =>
    intervalUpperSlack L s j x < r / 2 + intervalGap L s x

private lemma first_list_line (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (r : ℝ) :
    lineReq L s (lowerList L x r) (shortUpperList L s x r) x r := by
  refine ⟨⟨?_, ?_⟩, Or.inl ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro j hj
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  · intro j hj
    exact (Finset.mem_filter.mp hj).2

private lemma second_list_line (L : Rows d m) (s : Fin m → ℝ)
    (x : Base d) (r : ℝ) :
    lineReq L s (shortLowerList L s x r) (upperList L s x r) x r := by
  refine ⟨⟨?_, ?_⟩, Or.inr ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro i hi
    exact (Finset.mem_filter.mp hi).2

private lemma endpoint_budget_direction (L : Rows d m) (s : Fin m → ℝ)
    (hn : IsNormalizedMovingIntervals L s) (hs : intervalMinLen s = 1)
    (b : Corner d) (I J : Finset (Fin m)) (t : ℝ)
    (hbudget :
      (∑ i ∈ I, max 0 (t - L i (cornerVec b))) +
      (∑ j ∈ J, max 0 (L j (cornerVec b) + s j - t)) < 1) :
    ∃ w : Dir d, ServesIntervalReqs L b I J w := by
  let p : Dir d := (cornerVec b, t)
  let a := fun i => max 0 (t - L i (cornerVec b))
  let c := fun j => max 0 (L j (cornerVec b) + s j - t)
  let R := 1 - ((∑ i ∈ I, a i) + ∑ j ∈ J, c j)
  have hR : 0 < R := sub_pos.mpr hbudget
  have ha : ∀ i, 0 ≤ a i := fun _ => le_max_left _ _
  have hc : ∀ i, 0 ≤ c i := fun _ => le_max_left _ _
  choose u hu hu' using fun i => (hn.2.2.2 i).2
  choose v hv hv' using fun i => (hn.2.2.2 i).1
  obtain ⟨z, hz⟩ := hn.2.1
  have hz' : z ∈ intrinsicInterior ℝ (movingIntervalsBody L s) := by
    rw [intrinsicInterior_eq_interior_of_top (movingIntervals_top L s hn)]
    exact hz
  let w : Dir d := (∑ i ∈ I, a i • (u i - p)) +
    (∑ j ∈ J, c j • (v j - p)) + R • (z - p)
  have key (f : Dir d →ₗ[ℝ] ℝ) (H : Dir d → ℝ)
      (hmap : ∀ y, f (y - p) = H y - H p)
      (hzH : 0 < H z)
      (hpay : H p ≤ (∑ i ∈ I, a i * H (u i)) + ∑ j ∈ J, c j * H (v j)) :
      0 < f w := by
    have he : f w = (∑ i ∈ I, a i * H (u i)) +
        (∑ j ∈ J, c j * H (v j)) + R * H z - H p := by
      dsimp [w]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, hmap,
        mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp [R]
      ring
    rw [he]
    linarith only [hpay, mul_pos hR hzH]
  have hnonneg (H : Dir d → ℝ)
      (hH : ∀ y ∈ movingIntervalsBody L s, 0 ≤ H y) :
      0 ≤ (∑ i ∈ I, a i * H (u i)) + ∑ j ∈ J, c j * H (v j) :=
    add_nonneg
      (Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hH _ (hu i)))
      (Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hH _ (hv j)))
  refine ⟨w, ?_, ?_, ?_⟩
  · intro j
    let f : Dir d →ₗ[ℝ] ℝ :=
      (LinearMap.proj j : Base d →ₗ[ℝ] ℝ).comp (LinearMap.fst ℝ (Base d) ℝ)
    obtain ⟨x, hx, hx'⟩ := (hn.2.2.1 j).1
    obtain ⟨y, hy, hy'⟩ := (hn.2.2.1 j).2
    have hstrict := linear_strict_on_intrinsicInterior (ℓ := f) hx hy
      (by change x.1 j < y.1 j; linarith)
      (by
        intro q hq
        change x.1 j ≤ q.1 j
        rw [hx']
        exact (hq.1 j).1)
      (by
        intro q hq
        change q.1 j ≤ y.1 j
        rw [hy']
        exact (hq.1 j).2) hz'
    change x.1 j < z.1 j ∧ z.1 j < y.1 j at hstrict
    cases hbj : b j
    · have h := key f (fun q => q.1 j)
        (by intro q; rfl) (by linarith)
        (by
          have h₀ := hnonneg (fun q => q.1 j) (fun q hq => (hq.1 j).1)
          simpa [p, cornerVec, hbj] using h₀)
      exact h
    · have h := key (-f) (fun q => 1 - q.1 j)
        (by
          intro q
          change -(q.1 j - p.1 j) = 1 - q.1 j - (1 - p.1 j)
          ring)
        (by linarith)
        (by
          have h₀ := hnonneg (fun q => 1 - q.1 j)
            (fun q hq => sub_nonneg.mpr (hq.1 j).2)
          simpa [p, cornerVec, hbj] using h₀)
      change 0 < -(w.1 j) at h
      exact neg_pos.mp h
  · intro i hi
    let f : Dir d →ₗ[ℝ] ℝ := LinearMap.snd ℝ (Base d) ℝ -
      (L i).linear.comp (LinearMap.fst ℝ (Base d) ℝ)
    let H := fun q : Dir d => q.2 - L i q.1
    have hmap : ∀ q : Dir d, f (q - p) = H q - H p := by
      intro q
      change q.2 - p.2 - (L i).linear (q.1 - p.1) =
        q.2 - L i q.1 - (p.2 - L i p.1)
      rw [← affine_increment]
      ring
    have hdiff (q y : Dir d) : f q - f y = H q - H y := by
      have hq := hmap q
      have hy := hmap y
      rw [map_sub] at hq hy
      linarith
    have hH : ∀ q ∈ movingIntervalsBody L s, 0 ≤ H q :=
      fun q hq => sub_nonneg.mpr (hq.2 i).1
    have hU : ∀ q ∈ movingIntervalsBody L s, H q ≤ s i := by
      intro q hq
      dsimp [H]
      linarith [(hq.2 i).2]
    have huH : H (u i) = s i := by dsimp [H]; rw [hu' i]; ring
    have hvH : H (v i) = 0 := by dsimp [H]; rw [hv' i, sub_self]
    have hzH : 0 < H z := by
      have h := linear_strict_on_intrinsicInterior (ℓ := f) (hv i) (hu i)
        (by linarith [hdiff (u i) (v i), hn.1 i])
        (by intro q hq; linarith [hdiff q (v i), hH q hq])
        (by intro q hq; linarith [hdiff q (u i), hU q hq]) hz'
      linarith [hdiff z (v i)]
    have hpay : H p ≤ (∑ k ∈ I, a k * H (u k)) + ∑ j ∈ J, c j * H (v j) := by
      have h₀ : H p ≤ a i := le_max_right _ _
      have h₁ : 1 ≤ s i := hs ▸ minLen_le s i
      have h₂ := mul_le_mul_of_nonneg_left h₁ (ha i)
      have h₃ : a i * H (u i) ≤ ∑ k ∈ I, a k * H (u k) :=
        Finset.single_le_sum (fun k _ => mul_nonneg (ha k) (hH _ (hu k))) hi
      have h₄ : 0 ≤ ∑ j ∈ J, c j * H (v j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (hH _ (hv j))
      rw [huH] at h₃
      linarith
    have h := key f H hmap hzH hpay
    change 0 < w.2 - (L i).linear w.1 at h
    exact sub_pos.mp h
  · intro i hi
    let f : Dir d →ₗ[ℝ] ℝ := (L i).linear.comp (LinearMap.fst ℝ (Base d) ℝ) -
      LinearMap.snd ℝ (Base d) ℝ
    let H := fun q : Dir d => L i q.1 + s i - q.2
    have hmap : ∀ q : Dir d, f (q - p) = H q - H p := by
      intro q
      change (L i).linear (q.1 - p.1) - (q.2 - p.2) =
        L i q.1 + s i - q.2 - (L i p.1 + s i - p.2)
      rw [← affine_increment]
      ring
    have hdiff (q y : Dir d) : f q - f y = H q - H y := by
      have hq := hmap q
      have hy := hmap y
      rw [map_sub] at hq hy
      linarith
    have hH : ∀ q ∈ movingIntervalsBody L s, 0 ≤ H q :=
      fun q hq => sub_nonneg.mpr (hq.2 i).2
    have hU : ∀ q ∈ movingIntervalsBody L s, H q ≤ s i := by
      intro q hq
      dsimp [H]
      linarith [(hq.2 i).1]
    have huH : H (u i) = 0 := by dsimp [H]; rw [hu' i, sub_self]
    have hvH : H (v i) = s i := by dsimp [H]; rw [hv' i]; ring
    have hzH : 0 < H z := by
      have h := linear_strict_on_intrinsicInterior (ℓ := f) (hu i) (hv i)
        (by linarith [hdiff (v i) (u i), hn.1 i])
        (by intro q hq; linarith [hdiff q (u i), hH q hq])
        (by intro q hq; linarith [hdiff q (v i), hU q hq]) hz'
      linarith [hdiff z (u i)]
    have hpay : H p ≤ (∑ k ∈ I, a k * H (u k)) + ∑ j ∈ J, c j * H (v j) := by
      have h₀ : H p ≤ c i := le_max_right _ _
      have h₁ : 1 ≤ s i := hs ▸ minLen_le s i
      have h₂ := mul_le_mul_of_nonneg_left h₁ (hc i)
      have h₃ : c i * H (v i) ≤ ∑ k ∈ J, c k * H (v k) :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hc k) (hH _ (hv k))) hi
      have h₄ : 0 ≤ ∑ j ∈ I, a j * H (u j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hH _ (hu j))
      rw [hvH] at h₃
      linarith
    have h := key f H hmap hzH hpay
    change 0 < (L i).linear w.1 - w.2 at h
    exact sub_pos.mp h

private lemma payment_small_card (hm : 5 ≤ m) (A : Finset (Fin m))
    (hA : A.card < m / 2) :
    (A.card : ℝ) * (3 * manyRadius m / 2) ≤ 1 := by
  have hk : (2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ m / 2 by omega)
  have ha : (A.card : ℝ) + 1 ≤ ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show A.card + 1 ≤ m / 2 by omega)
  unfold manyRadius
  split
  · have hd : 0 < 3 * ((m / 2 : ℕ) : ℝ) - 3 := by linarith
    have he : (A.card : ℝ) * (3 * (2 / (3 * ((m / 2 : ℕ) : ℝ) - 3)) / 2) =
        (3 * A.card) / (3 * ((m / 2 : ℕ) : ℝ) - 3) := by ring
    rw [he]
    exact (div_le_iff₀ hd).mpr (by linarith)
  · have hd : 0 < 3 * ((m / 2 : ℕ) : ℝ) - 1 := by linarith
    have he : (A.card : ℝ) * (3 * (2 / (3 * ((m / 2 : ℕ) : ℝ) - 1)) / 2) =
        (3 * A.card) / (3 * ((m / 2 : ℕ) : ℝ) - 1) := by ring
    rw [he]
    exact (div_le_iff₀ hd).mpr (by linarith)

private lemma payment_large_card (hm : 5 ≤ m) (A B : Finset (Fin m))
    (hdis : Disjoint A B) (ha : m / 2 ≤ A.card) (hb : m / 2 ≤ B.card) :
    ((A.card : ℝ) - 1) * manyRadius m +
      ((B.card : ℝ) - 1) * (manyRadius m / 2) ≤ 1 := by
  have hc : A.card + B.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdis]
    simpa using Finset.card_le_univ (A ∪ B)
  have hk : (2 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ≤ m / 2 by omega)
  unfold manyRadius
  split
  next he =>
    have hnum : 2 * (A.card : ℝ) + B.card ≤ 3 * ((m / 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * A.card + B.card ≤ 3 * (m / 2) by omega)
    have hd : 0 < 3 * ((m / 2 : ℕ) : ℝ) - 3 := by linarith
    have heq : ((A.card : ℝ) - 1) * (2 / (3 * ((m / 2 : ℕ) : ℝ) - 3)) +
        ((B.card : ℝ) - 1) * (2 / (3 * ((m / 2 : ℕ) : ℝ) - 3) / 2) =
        (2 * A.card + B.card - 3) / (3 * ((m / 2 : ℕ) : ℝ) - 3) := by ring
    rw [heq]
    exact (div_le_iff₀ hd).mpr (by linarith)
  next he =>
    have hnum : 2 * (A.card : ℝ) + B.card ≤ 3 * ((m / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show 2 * A.card + B.card ≤ 3 * (m / 2) + 2 by omega)
    have hd : 0 < 3 * ((m / 2 : ℕ) : ℝ) - 1 := by linarith
    have heq : ((A.card : ℝ) - 1) * (2 / (3 * ((m / 2 : ℕ) : ℝ) - 1)) +
        ((B.card : ℝ) - 1) * (2 / (3 * ((m / 2 : ℕ) : ℝ) - 1) / 2) =
        (2 * A.card + B.card - 3) / (3 * ((m / 2 : ℕ) : ℝ) - 1) := by ring
    rw [heq]
    exact (div_le_iff₀ hd).mpr (by linarith)

private lemma line_payment (hm : 5 ≤ m) (A B : Finset (Fin m))
    (hdis : Disjoint A B) (D E : Fin m → ℝ)
    (hD : ∀ i ∈ A, D i ≤ manyRadius m)
    (hE : ∀ j ∈ B, E j < manyRadius m / 2)
    (hD₀ : ∃ i ∈ A, D i = 0)
    (hE₀ : ∃ j ∈ B, E j ≤ 0) :
    ∃ t : ℝ, (∑ i ∈ A, max 0 (D i + t)) +
      (∑ j ∈ B, max 0 (E j - t)) < 1 := by
  obtain ⟨_, hh, hh', _, _, _, _, _, _⟩ := many_parameters hm
  have hr : 0 < manyRadius m := by linarith
  obtain ⟨i, hi, hi'⟩ := hD₀
  obtain ⟨j, hj, hj'⟩ := hE₀
  by_cases ha : A.card < m / 2
  · refine ⟨manyRadius m / 2, ?_⟩
    have hz : (∑ k ∈ B, max 0 (E k - manyRadius m / 2)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact max_eq_left (by linarith [hE k hk])
    rw [hz, add_zero]
    have hlt : (∑ k ∈ A, max 0 (D k + manyRadius m / 2)) <
        ∑ _k ∈ A, 3 * manyRadius m / 2 := by
      apply Finset.sum_lt_sum
      · intro k hk
        exact max_le (by linarith) (by linarith [hD k hk])
      · exact ⟨i, hi, max_lt (by linarith) (by linarith)⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    exact hlt.trans_le (payment_small_card hm A ha)
  by_cases hb : B.card < m / 2
  · refine ⟨-manyRadius m, ?_⟩
    have hz : (∑ k ∈ A, max 0 (D k + -manyRadius m)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact max_eq_left (by linarith [hD k hk])
    rw [hz, zero_add]
    have hlt : (∑ k ∈ B, max 0 (E k - -manyRadius m)) <
        ∑ _k ∈ B, 3 * manyRadius m / 2 := by
      apply Finset.sum_lt_sum
      · intro k hk
        exact max_le (by linarith) (by linarith [hE k hk])
      · exact ⟨j, hj, max_lt (by linarith) (by linarith)⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    exact hlt.trans_le (payment_small_card hm B hb)
  refine ⟨0, ?_⟩
  simp only [add_zero, sub_zero]
  have hA : (∑ k ∈ A, max 0 (D k)) ≤ ((A.card : ℝ) - 1) * manyRadius m := by
    have he := Finset.sum_erase_add A (fun k => max 0 (D k)) hi
    have hle : (∑ k ∈ A.erase i, max 0 (D k)) ≤ ∑ _k ∈ A.erase i, manyRadius m :=
      Finset.sum_le_sum fun k hk =>
        max_le hr.le (hD k (Finset.mem_of_mem_erase hk))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
      Nat.cast_sub (Finset.card_pos.mpr ⟨i, hi⟩), Nat.cast_one] at hle
    rw [hi', max_self, add_zero] at he
    exact he ▸ hle
  have hB : (∑ k ∈ B, max 0 (E k)) < ((B.card : ℝ) - 1) * (manyRadius m / 2) := by
    have he := Finset.sum_erase_add B (fun k => max 0 (E k)) hj
    have hne : (B.erase j).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hj]
      omega
    obtain ⟨k, hk⟩ := hne
    have hlt : (∑ a ∈ B.erase j, max 0 (E a)) <
        ∑ _a ∈ B.erase j, manyRadius m / 2 := by
      apply Finset.sum_lt_sum
      · intro a ha'
        exact max_le (by linarith) (hE a (Finset.mem_of_mem_erase ha')).le
      · exact ⟨k, hk, max_lt (by linarith) (hE k (Finset.mem_of_mem_erase hk))⟩
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj,
      Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one] at hlt
    rw [max_eq_left hj', add_zero] at he
    exact he ▸ hlt
  exact (add_lt_add_of_le_of_lt hA hB).trans_le
    (payment_large_card hm A B hdis (le_of_not_gt ha) (le_of_not_gt hb))

private lemma many_line_feasible (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : intervalMinLen s = 1) (b : Corner d)
    (hc : 0 ≤ intervalGap L s (cornerVec b))
    (I J : Finset (Fin m)) (hdis : Disjoint I J)
    (hl : lineReq L s I J (cornerVec b) (manyRadius m))
    (hD : ∃ i ∈ I, intervalLowerSlack L i (cornerVec b) = 0)
    (hE : ∃ j ∈ J, intervalUpperSlack L s j (cornerVec b) = 0) :
    ∃ w : Dir d, ServesIntervalReqs L b I J w := by
  let x := cornerVec b
  let A := Finset.univ.sup'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun i => L i x)
  let B := Finset.univ.inf'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun i => L i x + s i)
  rcases hl.2 with hshort | hshort
  · obtain ⟨t, ht⟩ := line_payment hm I J hdis
      (fun i => intervalLowerSlack L i x)
      (fun j => intervalUpperSlack L s j x - intervalGap L s x)
      hl.1.1
      (by intro j hj; have h := hshort j hj; dsimp [x]; linarith)
      hD
      (by obtain ⟨j, hj, he⟩ := hE; exact ⟨j, hj, by dsimp [x]; linarith⟩)
    apply endpoint_budget_direction L s hn hs b I J (A + t)
    have h₁ : ∀ i, A + t - L i (cornerVec b) = intervalLowerSlack L i x + t := by
      intro i
      change A + t - L i x = A - L i x + t
      ring
    have h₂ : ∀ j, L j (cornerVec b) + s j - (A + t) =
        intervalUpperSlack L s j x - intervalGap L s x - t := by
      intro j
      change L j x + s j - (A + t) = L j x + s j - B - (A - B) - t
      ring
    simp_rw [h₁, h₂]
    exact ht
  · obtain ⟨t, ht⟩ := line_payment hm J I hdis.symm
      (fun j => intervalUpperSlack L s j x)
      (fun i => intervalLowerSlack L i x - intervalGap L s x)
      hl.1.2
      (by intro i hi; have h := hshort i hi; dsimp [x]; linarith)
      hE
      (by obtain ⟨i, hi, he⟩ := hD; exact ⟨i, hi, by dsimp [x]; linarith⟩)
    apply endpoint_budget_direction L s hn hs b I J (B - t)
    have h₁ : ∀ i, B - t - L i (cornerVec b) =
        intervalLowerSlack L i x - intervalGap L s x - t := by
      intro i
      change B - t - L i x = A - L i x - (A - B) - t
      ring
    have h₂ : ∀ j, L j (cornerVec b) + s j - (B - t) =
        intervalUpperSlack L s j x + t := by
      intro j
      change L j x + s j - (B - t) = L j x + s j - B + t
      ring
    simp_rw [h₁, h₂]
    rw [add_comm]
    exact ht

private lemma many_narrow_feasible (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : intervalMinLen s = 1) (b : Corner d)
    (ho : intervalGap L s (cornerVec b) < 0)
    (hc : -manyHeight m < intervalGap L s (cornerVec b))
    (I J : Finset (Fin m)) (hdis : Disjoint I J)
    (hw : within L s I J (cornerVec b) (manyDelta m)) :
    ∃ w : Dir d, ServesIntervalReqs L b I J w := by
  let x := cornerVec b
  let A := Finset.univ.sup'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun i => L i x)
  let B := Finset.univ.inf'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun i => L i x + s i)
  let C := 2 * manyDelta m - (A - B)
  have hgap : intervalGap L s (cornerVec b) = A - B := rfl
  obtain ⟨_, _, _, _, hd, _, _, _, _⟩ := many_parameters hm
  have hC : 0 < C := by dsimp [C]; linarith
  have hCW : C < manyWidth m := by
    dsimp [C, manyDelta]
    linarith
  have hk : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m / 2 by omega)
  have hcard : I.card + J.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hdis]
    simpa using Finset.card_le_univ (I ∪ J)
  have hsum (S : Finset (Fin m)) (hS : S.card ≤ m / 2)
      (f : Fin m → ℝ) (hf : ∀ i ∈ S, f i ≤ C) :
      (∑ i ∈ S, max 0 (f i)) < 1 := by
    have hle : (∑ i ∈ S, max 0 (f i)) ≤ ∑ _i ∈ S, C :=
      Finset.sum_le_sum fun i hi => max_le hC.le (hf i hi)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have hcast : (S.card : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hS
    have hmul := mul_lt_mul_of_pos_left hCW hk
    have he : ((m / 2 : ℕ) : ℝ) * manyWidth m = 1 := by
      unfold manyWidth
      field_simp
    exact (hle.trans (mul_le_mul_of_nonneg_right hcast hC.le)).trans_lt
      (hmul.trans_eq he)
  by_cases hI : I.card ≤ m / 2
  · apply endpoint_budget_direction L s hn hs b I J (B + manyDelta m)
    have hz : (∑ j ∈ J, max 0 (L j (cornerVec b) + s j - (B + manyDelta m))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have he := hw.2 j hj
      change L j (cornerVec b) + s j - B ≤ manyDelta m at he
      exact max_eq_left (by linarith)
    rw [hz, add_zero]
    apply hsum I hI
    intro i hi
    have he := hw.1 i hi
    change A - L i (cornerVec b) ≤ manyDelta m at he
    dsimp [C]
    linarith
  · have hJ : J.card ≤ m / 2 := by omega
    apply endpoint_budget_direction L s hn hs b I J (A - manyDelta m)
    have hz : (∑ i ∈ I, max 0 (A - manyDelta m - L i (cornerVec b))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have he := hw.1 i hi
      change A - L i (cornerVec b) ≤ manyDelta m at he
      exact max_eq_left (by linarith)
    rw [hz, zero_add]
    apply hsum J hJ
    intro j hj
    have he := hw.2 j hj
    change L j (cornerVec b) + s j - B ≤ manyDelta m at he
    dsimp [C]
    linarith

private lemma lower_extreme_exists (L : Rows d m) (x : Base d) :
    ∃ i, intervalLowerSlack L i x = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k x)
  exact ⟨i, by unfold intervalLowerSlack; rw [hi, sub_self]⟩

private lemma upper_extreme_exists (L : Rows d m) (s : Fin m → ℝ) (x : Base d) :
    ∃ i, intervalUpperSlack L s i x = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf'
    (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k x + s k)
  exact ⟨i, by unfold intervalUpperSlack; rw [hi, sub_self]⟩

private lemma many_two_lights (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : intervalMinLen s = 1) (b : Corner d)
    (hc : 0 ≤ intervalGap L s (cornerVec b)) :
    ∃ V : Finset (Dir d), V.Nonempty ∧ V.card ≤ 2 ∧
      ∀ I J, lineReq L s I J (cornerVec b) (manyRadius m) →
        ∃ w ∈ V, ServesIntervalReqs L b I J w := by
  let x := cornerVec b
  let r := manyRadius m
  obtain ⟨ht, hh, hh', _, _, _, _, _, _⟩ := many_parameters hm
  have hr : 0 < r := by
    change 0 < manyRadius m
    linarith
  obtain ⟨i, hi⟩ := lower_extreme_exists L x
  obtain ⟨j, hj⟩ := upper_extreme_exists L s x
  have hi₁ : i ∈ lowerList L x r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.le.trans hr.le⟩
  have hj₁ : j ∈ upperList L s x r :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.le.trans hr.le⟩
  have hc' : 0 ≤ intervalGap L s x := hc
  have hi₂ : i ∈ shortLowerList L s x r :=
    Finset.mem_filter.mpr ⟨hi₁, by linarith⟩
  have hj₂ : j ∈ shortUpperList L s x r :=
    Finset.mem_filter.mpr ⟨hj₁, by linarith⟩
  have hl₁ := first_list_line L s x r
  have hl₂ := second_list_line L s x r
  obtain ⟨u, hu⟩ := many_line_feasible hm L s hn hs b hc _ _
    (many_pair_disjoint hm L s hs x _ _ hl₁) hl₁ ⟨i, hi₁, hi⟩ ⟨j, hj₂, hj⟩
  obtain ⟨v, hv⟩ := many_line_feasible hm L s hn hs b hc _ _
    (many_pair_disjoint hm L s hs x _ _ hl₂) hl₂ ⟨i, hi₂, hi⟩ ⟨j, hj₁, hj⟩
  refine ⟨{u, v}, ⟨u, by simp⟩, ?_, ?_⟩
  · by_cases huv : u = v <;> simp [huv]
  · intro I J h
    have hI : I ⊆ lowerList L x r := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.1 k hk⟩
    have hJ : J ⊆ upperList L s x r := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.2 k hk⟩
    rcases h.2 with hshort | hshort
    · refine ⟨u, by simp, services_mono L hu hI ?_⟩
      intro k hk
      exact Finset.mem_filter.mpr ⟨hJ hk, hshort k hk⟩
    · refine ⟨v, by simp, services_mono L hv ?_ hJ⟩
      intro k hk
      exact Finset.mem_filter.mpr ⟨hI hk, hshort k hk⟩

private lemma many_narrow_light (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : intervalMinLen s = 1) (b : Corner d)
    (ho : intervalGap L s (cornerVec b) < 0)
    (hc : -manyHeight m < intervalGap L s (cornerVec b)) :
    ∃ w : Dir d, ∀ I J, within L s I J (cornerVec b) (manyDelta m) →
      ServesIntervalReqs L b I J w := by
  let A := lowerList L (cornerVec b) (manyDelta m)
  let B := upperList L s (cornerVec b) (manyDelta m)
  have hw : within L s A B (cornerVec b) (manyDelta m) :=
    ⟨fun _ hi => (Finset.mem_filter.mp hi).2,
     fun _ hj => (Finset.mem_filter.mp hj).2⟩
  obtain ⟨w, hw'⟩ := many_narrow_feasible hm L s hn hs b ho hc A B
    (narrow_pair_disjoint hm L s hs _ _ _ hc hw) hw
  refine ⟨w, fun I J h => services_mono L hw' ?_ ?_⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1 i hi⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 j hj⟩

private def savedAt (L : Rows d m) (s : Fin m → ℝ)
    (z b : Corner d) : Prop :=
  b = z ∨ manyHeight m < intervalGap L s (cornerVec b)

private def manyReq (L : Rows d m) (s : Fin m → ℝ)
    (z b : Corner d) (I J : Finset (Fin m)) : Prop :=
  (intervalGap L s (cornerVec b) < 0 ∧ pureReq I J ∧
    (b = z → within L s I J (cornerVec b) (manyDelta m))) ∨
  (0 ≤ intervalGap L s (cornerVec b) ∧
    (savedAt L s z b → midReq L s I J (cornerVec b) (manyTheta m)) ∧
    (¬ savedAt L s z b → lineReq L s I J (cornerVec b) (manyRadius m)))

private def suitableSaving (L : Rows d m) (s : Fin m → ℝ) (z : Corner d) : Prop :=
  (-manyHeight m < intervalGap L s (cornerVec z)) ∧
  ((0 ≤ intervalGap L s (cornerVec z) ∧
    intervalGap L s (cornerVec z) ≤ manyHeight m) →
    (∀ b : Corner d, intervalGap L s (cornerVec b) ≤ manyHeight m) ∧
    (∀ b : Corner d, intervalGap L s (cornerVec b) < 0 →
      intervalGap L s (cornerVec b) ≤ -manyHeight m))

private lemma choose_saving (hm : 5 ≤ m) (L : Rows d m) (s : Fin m → ℝ)
    (hcross : ∃ b : Corner d, 0 ≤ intervalGap L s (cornerVec b)) :
    ∃ z : Corner d, suitableSaving L s z := by
  obtain ⟨_, hh, _, _, _, _, _, _, _⟩ := many_parameters hm
  by_cases hbig : ∃ b : Corner d, manyHeight m < intervalGap L s (cornerVec b)
  · obtain ⟨z, hz⟩ := hbig
    exact ⟨z, by unfold suitableSaving; exact ⟨by linarith, fun h => False.elim
      ((not_lt_of_ge h.2) hz)⟩⟩
  by_cases hnarrow : ∃ b : Corner d, intervalGap L s (cornerVec b) < 0 ∧
      -manyHeight m < intervalGap L s (cornerVec b)
  · obtain ⟨z, ho, hz⟩ := hnarrow
    exact ⟨z, hz, fun h => False.elim ((not_lt_of_ge h.1) ho)⟩
  obtain ⟨z, hz⟩ := hcross
  refine ⟨z, by linarith, fun _ => ⟨?_, ?_⟩⟩
  · intro b
    exact le_of_not_gt fun h => hbig ⟨b, h⟩
  · intro b ho
    exact le_of_not_gt fun h => hnarrow ⟨b, ho, h⟩

private lemma many_local_lights (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : intervalMinLen s = 1)
    (z : Corner d) (hz : suitableSaving L s z) (b : Corner d) :
    ∃ V : Finset (Dir d), V.Nonempty ∧
      V.card + (if b ∈ ({z} : Finset (Corner d)) then 1 else 0) ≤ 2 ∧
      ∀ I J, manyReq L s z b I J →
        ∃ w ∈ V, ServesIntervalReqs L b I J w := by
  by_cases ho : intervalGap L s (cornerVec b) < 0
  · by_cases he : b = z
    · subst b
      obtain ⟨w, hw⟩ := many_narrow_light hm L s hn hs z ho hz.1
      refine ⟨{w}, ⟨w, by simp⟩, by simp, ?_⟩
      intro I J h
      rcases h with h | h
      · exact ⟨w, by simp, hw I J (h.2.2 rfl)⟩
      · exact False.elim ((not_lt_of_ge h.1) ho)
    · obtain ⟨V, hv, hcard, hservice⟩ := two_pure_lights L b
      refine ⟨V, hv, by simpa [he] using hcard, ?_⟩
      intro I J h
      rcases h with h | h
      · exact hservice I J h.2.1
      · exact False.elim ((not_lt_of_ge h.1) ho)
  · have hc := le_of_not_gt ho
    by_cases hsave : savedAt L s z b
    · obtain ⟨ht, h₁, h₂⟩ := normalized_mid_threshold hm s hs
      obtain ⟨w, hw⟩ := midpoint_direction (by omega) L s hn (manyTheta m)
        ht h₁ h₂ b hc
      refine ⟨{w}, ⟨w, by simp⟩, ?_, ?_⟩
      · by_cases he : b = z <;> simp [he]
      · intro I J h
        rcases h with h | h
        · exact False.elim (ho h.1)
        · exact ⟨w, by simp, hw I J (h.2.1 hsave)⟩
    · have he : b ≠ z := fun h => hsave (Or.inl h)
      obtain ⟨V, hv, hcard, hservice⟩ := many_two_lights hm L s hn hs b hc
      refine ⟨V, hv, by simpa [he] using hcard, ?_⟩
      intro I J h
      rcases h with h | h
      · exact False.elim (ho h.1)
      · exact hservice I J (h.2.2 hsave)

private lemma many_pure_round (hm : 5 ≤ m)
    (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    (hF : IntervalColsIndep L (freeCoords x))
    (hc : (freeCoords x).card ≤ m - 2)
    (hind : ∀ j : Fin d, intervalSpread L j ≤ manyRadius m + manyDelta m)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * manyRadius m)
    (z : Corner d) :
    ∃ b : Corner d, matches x b ∧
      weightedDist L x b ≤ manyRadius m ∧
      (b = z → weightedDist L x b ≤ manyDelta m) := by
  have hsum := hbudget _ hF hc
  have hn := nearest_bound L x hx
  have hn' : weightedDist L x (nearest x) ≤ manyRadius m := by linarith
  by_cases hc' : 2 ≤ (freeCoords x).card
  · obtain ⟨b, hb, he, hd⟩ := two_near_corners L x hx hc' z
    exact ⟨b, hb, by linarith, fun h => False.elim (he h)⟩
  by_cases hz : nearest x = z
  · by_cases hd : weightedDist L x (nearest x) ≤ manyDelta m
    · exact ⟨_, nearest_matches x, hn', fun _ => hd⟩
    have hne : (freeCoords x).Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      obtain ⟨_, _, _, _, hδ, _, _, _, _⟩ := many_parameters hm
      have hn0 : weightedDist L x (nearest x) = 0 := by simp [weightedDist, he]
      linarith
    have hcard : (freeCoords x).card = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    have hlim : (∑ k ∈ freeCoords x, intervalSpread L k) ≤
        manyRadius m + manyDelta m := by
      rw [hj, Finset.sum_singleton]
      exact hind j
    have hadd := dist_opposite L x hx (nearest x)
    have hne' : flipCoords (nearest x) (freeCoords x) ≠ z := by
      rw [← hz]
      exact mask_nearest_ne x hne
    exact ⟨_, flip_matches (nearest_matches x) (Finset.Subset.refl _),
      by linarith, fun h => False.elim (hne' h)⟩
  · exact ⟨_, nearest_matches x, hn', fun h => False.elim (hz h)⟩

private lemma many_all_tie_round (hm : 5 ≤ m)
    (L : Rows d m) (x : Base d) (hx : x ∈ unitCube d)
    (hF : IntervalColsIndep L (freeCoords x))
    (hc : (freeCoords x).card = m - 1)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * manyRadius m)
    (z : Corner d) :
    ∃ b : Corner d, matches x b ∧ b ≠ z ∧ weightedDist L x b < 1 := by
  obtain ⟨b, hb, he, hd⟩ := two_near_corners L x hx (by omega) z
  have hs := budget_one_extra (by omega : 4 ≤ m) L (manyRadius m) hbudget _ hF hc
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := many_parameters hm
  exact ⟨b, hb, he, by linarith⟩

private lemma many_pure_corner (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hs : intervalMinLen s = 1)
    (hind : ∀ j : Fin d, intervalSpread L j ≤ manyRadius m + manyDelta m)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * manyRadius m)
    (z : Corner d) (p : Dir d) (hp : p ∈ movingIntervalsBody L s)
    (hF : IntervalColsIndep L (freeCoords p.1))
    (hc : (freeCoords p.1).card ≤ m - 1)
    (hr : (freeCoords p.1).card + 1 ≤
      (lowerReq L p).card + (upperReq L s p).card)
    (hpure : pureReq (lowerReq L p) (upperReq L s p)) :
    ∃ b : Corner d, matches p.1 b ∧
      manyReq L s z b (lowerReq L p) (upperReq L s p) := by
  by_cases hc' : (freeCoords p.1).card ≤ m - 2
  · obtain ⟨b, hb, hd, hz⟩ :=
      many_pure_round hm L p.1 hp.1 hF hc' hind hbudget z
    have hw := within_of_zero L s _ _ p.1 hp.1
      (lower_tight_zero L s p hp) (upper_tight_zero L s p hp) b hb
    have hw' := within_mono L s hw hd
    refine ⟨b, hb, ?_⟩
    by_cases ho : intervalGap L s (cornerVec b) < 0
    · exact Or.inl ⟨ho, hpure, fun he => within_mono L s hw (hz he)⟩
    · have hcross := le_of_not_gt ho
      refine Or.inr ⟨hcross, ?_, fun _ => within_pure_line L s hw' hpure⟩
      intro hsave
      rcases hsave with he | hbig
      · obtain ⟨_, _, _, _, _, hδ, _, _, _⟩ := many_parameters hm
        exact within_mid L s (within_mono L s hw (hz he)) (by linarith)
      · exact many_mid_of_large_gap L s hbig hw'
  · have hc'' : (freeCoords p.1).card = m - 1 := by omega
    obtain ⟨b, hb, hne, hd⟩ :=
      many_all_tie_round hm L p.1 hp.1 hF hc'' hbudget z
    have hd' : weightedDist L p.1 b < intervalMinLen s := by rwa [hs]
    have hopen : intervalGap L s (cornerVec b) < 0 := by
      by_cases hI : lowerReq L p = Finset.univ
      · exact gap_of_all_lower L s p hI hp.1 b hb hd'
      by_cases hJ : upperReq L s p = Finset.univ
      · exact gap_of_all_upper L s p hJ hp.1 b hb hd'
      exact False.elim (hc' (pure_rank _ _ _ hpure hr hI hJ (by omega)))
    exact ⟨b, hb, Or.inl ⟨hopen, hpure, fun he => False.elim (hne he)⟩⟩

private lemma many_mixed_saved_round (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (q : Base d) (hq : q ∈ unitCube d)
    (hD : ∀ i ∈ I, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ J, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (hF : IntervalColsIndep L (freeCoords q))
    (hsum : ∑ j ∈ freeCoords q, intervalSpread L j ≤ 2 * manyRadius m)
    (z : Corner d)
    (hsmall : ∀ b : Corner d, intervalGap L s (cornerVec b) ≤ manyHeight m)
    (hwide : ∀ b : Corner d, intervalGap L s (cornerVec b) < 0 →
      intervalGap L s (cornerVec b) ≤ -manyHeight m) :
    (∃ b : Corner d, matches q b ∧ b ≠ z ∧
      0 ≤ intervalGap L s (cornerVec b) ∧
      lineReq L s I J (cornerVec b) (manyRadius m)) ∨
    (matches q z ∧ 0 ≤ intervalGap L s (cornerVec z) ∧
      ∀ i ∈ I, ∀ j ∈ J, -manyHeight m < pairGap L s i j (cornerVec z)) := by
  obtain ⟨_, hh, hhr, _, _, _, _, _, _⟩ := many_parameters hm
  have hr : 0 < manyRadius m := by linarith
  let R := (∑ j ∈ freeCoords q, intervalSpread L j) / 2
  have hn : weightedDist L q (nearest q) ≤ R := nearest_bound L q hq
  by_cases hcross : ∃ b : Corner d, matches q b ∧ weightedDist L q b ≤ R ∧
      b ≠ z ∧ 0 ≤ intervalGap L s (cornerVec b)
  · obtain ⟨b, hb, hd, hne, hc⟩ := hcross
    rcases mixed_near_crossing L s I J q hq hD hE hg (manyRadius m) hr hsum
        b hb hd hc with h | h
    · exact Or.inl ⟨b, hb, hne, hc, lines_of_pairs L s hc h.1 h.2⟩
    · obtain ⟨c, _, hlarge, _⟩ := h
      have hlim := hsmall c
      linarith
  obtain ⟨S, hs, hproper, hcomp⟩ := prefix_split L q hq R (by dsimp [R]; linarith)
  have hstart := mixed_pair_nonneg L s I J q hD hE hg
  have hgood : ∀ i ∈ I, ∀ j ∈ J,
      ∃ b : Corner d, matches q b ∧ weightedDist L q b ≤ R ∧
        -manyHeight m < pairGap L s i j (cornerVec b) := by
    intro i hi j hj
    have hq' := hstart i hi j hj
    rcases prefix_pair_choice L s q hq R hn S hs hproper hcomp i j with h | h
    · obtain ⟨b, hb, hd, hp⟩ := h
      exact ⟨b, hb, hd, by linarith⟩
    · obtain ⟨_, b, hb, hd, hp⟩ := h
      have hlim := (pairGap_le L s i j (cornerVec (maskCorner q S))).trans
        (hsmall (maskCorner q S))
      exact ⟨b, hb, hd, by linarith⟩
  have htarget : ∀ i ∈ I, ∀ j ∈ J,
      matches q z ∧ 0 ≤ intervalGap L s (cornerVec z) ∧
        -manyHeight m < pairGap L s i j (cornerVec z) := by
    intro i hi j hj
    obtain ⟨b, hb, hd, hp⟩ := hgood i hi j hj
    have hc : 0 ≤ intervalGap L s (cornerVec b) := by
      by_contra h
      have hw := hwide b (lt_of_not_ge h)
      linarith [pairGap_le L s i j (cornerVec b)]
    have he : b = z := by
      by_contra h
      exact hcross ⟨b, hb, hd, h, hc⟩
    subst b
    exact ⟨hb, hc, hp⟩
  obtain ⟨i, hi⟩ := hI
  obtain ⟨j, hj⟩ := hJ
  have hz := htarget i hi j hj
  exact Or.inr ⟨hz.1, hz.2.1, fun a ha c hc => (htarget a ha c hc).2.2⟩

private lemma many_mixed_corner (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ)
    (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (q : Base d) (hq : q ∈ unitCube d)
    (hD : ∀ i ∈ I, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ J, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (hF : IntervalColsIndep L (freeCoords q))
    (hind : ∀ j : Fin d, intervalSpread L j ≤ manyRadius m + manyDelta m)
    (hsum : ∑ j ∈ freeCoords q, intervalSpread L j ≤ 2 * manyRadius m)
    (z : Corner d) (hz : suitableSaving L s z) :
    ∃ b : Corner d, matches q b ∧ manyReq L s z b I J := by
  obtain ⟨ht, hh, hhr, hht, hδ, _, hcap, _, _⟩ := many_parameters hm
  have hr : 0 < manyRadius m := by linarith
  by_cases hspecial : 0 ≤ intervalGap L s (cornerVec z) ∧
      intervalGap L s (cornerVec z) ≤ manyHeight m
  · obtain ⟨hsmall, hwide⟩ := hz.2 hspecial
    rcases many_mixed_saved_round hm L s I J hI hJ q hq hD hE hg hF hsum
        z hsmall hwide with h | h
    · obtain ⟨b, hb, hne, hc, hl⟩ := h
      refine ⟨b, hb, Or.inr ⟨hc, ?_, fun _ => hl⟩⟩
      intro hsave
      rcases hsave with he | hbig
      · exact False.elim (hne he)
      · exact False.elim ((not_lt_of_ge (hsmall b)) hbig)
    · obtain ⟨hb, hc, hpairs⟩ := h
      refine ⟨z, hb, Or.inr ⟨hc, ?_, ?_⟩⟩
      · intro _
        obtain ⟨i₀, hi₀⟩ := hI
        obtain ⟨j₀, hj₀⟩ := hJ
        have hgz := hsmall z
        constructor
        · intro i hi
          have hp := hpairs i hi j₀ hj₀
          rw [pairGap_eq] at hp
          linarith [upperSlack_nonneg L s j₀ (cornerVec z)]
        · intro j hj
          have hp := hpairs i₀ hi₀ j hj
          rw [pairGap_eq] at hp
          linarith [lowerSlack_nonneg L i₀ (cornerVec z)]
      · intro h
        exact False.elim (h (Or.inl rfl))
  · have hsavebig : ∀ b : Corner d, 0 ≤ intervalGap L s (cornerVec b) →
        savedAt L s z b → manyHeight m < intervalGap L s (cornerVec b) := by
      intro b hc hsave
      rcases hsave with he | hbig
      · subst b
        exact lt_of_not_ge fun h => hspecial ⟨hc, h⟩
      · exact hbig
    have hpos : ∀ j ∈ freeCoords q, 0 < intervalSpread L j :=
      fun _ hj => spread_pos_of_indep L _ hF hj
    rcases mixed_rounding L s I J hI hJ q hq hD hE hg (manyRadius m) hr
        hsum hpos (manyRadius m + manyDelta m) (by linarith)
        (fun j _ => hind j) with h | h
    · obtain ⟨b, hb, hc, hw, hgood⟩ := h
      refine ⟨b, hb, Or.inr ⟨hc, ?_, ?_⟩⟩
      · intro hsave
        exact many_mid_of_large_gap L s (hsavebig b hc hsave) hw
      · intro _
        rcases hgood with hbig | hpairs
        · refine ⟨hw, Or.inl ?_⟩
          intro j hj
          linarith [hw.2 j hj]
        · exact lines_of_pairs L s hc hw hpairs
    · obtain ⟨b, hb, hbound, hpairs⟩ := h
      have hw := positive_pairs_within L s hI hJ hpairs
      obtain ⟨i, hi⟩ := hI
      obtain ⟨j, hj⟩ := hJ
      have hc := (hpairs i hi j hj).trans_le (pairGap_le L s i j (cornerVec b))
      refine ⟨b, hb, Or.inr ⟨hc.le, ?_, ?_⟩⟩
      · intro _
        exact within_mid L s hw (by linarith)
      · intro hsave
        have hsmall : intervalGap L s (cornerVec b) ≤ manyHeight m :=
          le_of_not_gt fun h => hsave (Or.inr h)
        exact lines_of_positive_pairs L s hr ⟨i, hi⟩ ⟨j, hj⟩ (by linarith) hpairs

private lemma many_vertex_corner (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : intervalMinLen s = 1)
    (hind : ∀ j : Fin d, intervalSpread L j ≤ manyRadius m + manyDelta m)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * manyRadius m)
    (z : Corner d) (hz : suitableSaving L s z)
    (p : Dir d) (hp : IsVertex (movingIntervalsBody L s) p) :
    ∃ b : Corner d, matches p.1 b ∧ manyReq L s z b (lowerReq L p) (upperReq L s p) := by
  obtain ⟨hF, hc, hr, hmove⟩ := lemma_Z_move (by omega : 2 ≤ m) L s hn p hp
  by_cases hpure : pureReq (lowerReq L p) (upperReq L s p)
  · exact many_pure_corner hm L s hs hind hbudget z p hp.1 hF hc hr hpure
  · have hI : (lowerReq L p).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hpure (Or.inl h)
    have hJ : (upperReq L s p).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hpure (Or.inr h)
    obtain ⟨q, hq, hoff, hcard, hD, hE, hg⟩ := hmove hI hJ
    have hF' := indep_mono L hF (freeCoords_subset hoff)
    obtain ⟨b, hb, h⟩ := many_mixed_corner hm L s _ _ hI hJ q hq hD hE hg hF'
      hind (hbudget _ hF' hcard) z hz
    exact ⟨b, matches_trans hoff hb, h⟩

private lemma many_strict (hm : 5 ≤ m)
    (L : Rows d m) (s : Fin m → ℝ) (hn : IsNormalizedMovingIntervals L s)
    (hs : intervalMinLen s = 1)
    (hind : ∀ j : Fin d, intervalSpread L j ≤ manyRadius m + manyDelta m)
    (hbudget : ∀ F : Finset (Fin d), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤ 2 * manyRadius m)
    (hcross : ∃ b : Corner d, 0 ≤ intervalGap L s (cornerVec b)) :
    illuminationNumber (movingIntervalsBody L s) < 2 ^ (d + 1) := by
  obtain ⟨z, hz⟩ := choose_saving hm L s hcross
  choose W hne hcard hservice using many_local_lights hm L s hn hs z hz
  have hc := count_cover L s hn W hne (by
    intro p hp
    obtain ⟨b, hb, h⟩ := many_vertex_corner hm L s hn hs hind hbudget z hz p hp
    exact ⟨b, hb, hservice b _ _ h⟩)
  have hsav := count_savings W {z} hcard
  rw [Finset.card_singleton] at hsav
  omega

end Many

/-- **Theorem 1.15 (`\label{Z:many}`, §17):** For `m ≥ 5` normalized moving intervals scaled so
`intervalMinLen s = 1`, with `k = ⌊m/2⌋`, `s = 2/(3k - 3)` (`m` even) or `2/(3k - 1)` (`m` odd),
each `c_j ≤ 1/(m - 2) + 1/(2k)`, and each independent column set of size `≤ m - 2` summing to
`≤ 2s`, Hadwiger's full statement `(H)` holds. -/
theorem theorem_1_15_proof {d' m : ℕ} (hm : 5 ≤ m) [NeZero m]
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hUnit : intervalMinLen s = 1)
    (hIndiv : ∀ j : Fin d',
      intervalSpread L j ≤ 1 / ((m : ℝ) - 2) + 1 / (2 * ((m / 2 : ℕ) : ℝ)))
    (hSum : ∀ F : Finset (Fin d'), IntervalColsIndep L F → F.card ≤ m - 2 →
      ∑ j ∈ F, intervalSpread L j ≤
        2 * (if m % 2 = 0 then (2 : ℝ) / (3 * ((m / 2 : ℕ) : ℝ) - 3)
             else (2 : ℝ) / (3 * ((m / 2 : ℕ) : ℝ) - 1))) :
    illuminationNumber (movingIntervalsBody L s) ≤ 2 ^ (d' + 1) ∧
    (illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) ↔
      IsParallelotope (movingIntervalsBody L s)) := by
  by_cases hopen : ∀ b : Fin d' → Bool, intervalGap L s (cornerVec b) < 0
  · exact (lemma_Z_open (by omega : 1 ≤ m) L s hNorm).2 hopen
  · push Not at hopen
    have hind : ∀ j : Fin d', intervalSpread L j ≤ manyRadius m + manyDelta m := by
      intro j
      rw [← many_cap_eq]
      exact hIndiv j
    have hbudget : ∀ F : Finset (Fin d'), IntervalColsIndep L F → F.card ≤ m - 2 →
        ∑ j ∈ F, intervalSpread L j ≤ 2 * manyRadius m := by
      intro F hF hc
      exact hSum F hF hc
    have hstrict := many_strict hm L s hNorm hUnit hind hbudget hopen
    refine ⟨hstrict.le, ?_, parallelotope_number L s hNorm⟩
    intro he
    exact False.elim ((ne_of_lt hstrict) he)

end SlabsIllumination
