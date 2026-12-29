-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Span.Defs

/-! # Spanning boundaries preserve respect (Theorem 6.2, first part)

We construct colors by adding one point of the respecting set at a time.
A maximum-size tight cut for the old set controls the extension.
The sum of selected boundary coordinates detects sets with distinct colors.
-/

@[expose] public section

noncomputable section

namespace Networks
open Finset

variable {V E : Type} [DecidableEq V]

namespace BoundarySpan

/-- The increments in `B` fit within the residual capacities `r`. -/
private def Fits (r : Finset V → ℕ) (B : Finset V) : Prop :=
  ∀ S : Finset V, (S ∩ B).card ≤ r S

variable {r : Finset V → ℕ} {A B C D T : Finset V}

/-- Inside a largest tight cut it suffices to check feasibility separately.
Outside, we can keep any of the old points and take one extra point. -/
private theorem fits_extend
    (hsub : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T)
    (ha : Fits r A) (ht : (T ∩ A).card = r T)
    (hmax : ∀ U : Finset V, (U ∩ A).card = r U → U.card ≤ T.card)
    (hi : Fits r (C ∩ T)) (ho : (C \ (T ∪ A)).card ≤ 1) : Fits r C := by
  intro S
  by_cases hs : S ⊆ T
  · have heq : S ∩ C = S ∩ (C ∩ T) := by ext; simp; grind
    rw [heq]
    exact hi S
  -- The strict inequality on the union pays for the one extra point.
  -- Submodularity transfers this slack to S after accounting for S ∩ T.
  have hlt : ((S ∪ T) ∩ A).card < r (S ∪ T) := by
    refine lt_of_le_of_ne (ha _) fun heq => ?_
    have hst : T ⊂ S ∪ T :=
      ⟨subset_union_right, fun h => hs (subset_union_left.trans h)⟩
    exact (card_lt_card hst).not_ge (hmax _ heq)
  have hinside := hi (S ∩ T)
  rw [← inter_inter_distrib_right] at hinside
  have hout : (S ∩ C) \ T ⊆ (((S ∪ T) ∩ A) \ (T ∩ A)) ∪ (C \ (T ∪ A)) := by
    intro v hv
    simp only [mem_sdiff, mem_inter, mem_union] at hv ⊢
    grind
  have ho' := (card_le_card hout).trans (card_union_le _ _)
  have heq := card_sdiff_add_card_eq_card
    (show T ∩ A ⊆ (S ∪ T) ∩ A from inter_subset_inter_right subset_union_right)
  have hcount := card_sdiff_add_card_inter (S ∩ C) T
  have hcap := hsub S T
  omega

variable [Fintype V]

private theorem exists_max_tight (hzero : r ∅ = 0) (A : Finset V) :
    ∃ T : Finset V, (T ∩ A).card = r T ∧
      ∀ U : Finset V, (U ∩ A).card = r U → U.card ≤ T.card := by
  let cuts := univ.filter fun S : Finset V => (S ∩ A).card = r S
  have hn : cuts.Nonempty := ⟨∅, by simp [cuts, hzero]⟩
  obtain ⟨T, ht, hmax⟩ := exists_max_image cuts card hn
  exact ⟨T, (mem_filter.mp ht).2, fun U hu => hmax U (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩

/-- Give each point of `B` its own color. Any set of terminals with distinct
colors satisfies all cut bounds, even if some colors are unused. -/
private theorem exists_coloring (hzero : r ∅ = 0)
    (hsub : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T)
    (hpos : ∀ S : Finset V, ∀ v ∈ S, v ∈ D → 0 < r S)
    (hb : Fits r B) (hne : B.Nonempty) :
    ∃ c : V → V, (∀ v ∈ B, c v = v) ∧ (∀ v ∈ D, c v ∈ B) ∧
      ∀ C ⊆ D, Set.InjOn c (C : Set V) → Fits r C := by
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert x A hx ih =>
    rcases eq_empty_or_nonempty A with rfl | ha
    · refine ⟨fun _ => x, by simp, by simp, ?_⟩
      intro C hc hinj S
      rcases eq_empty_or_nonempty (S ∩ C) with hempty | ⟨v, hv⟩
      · simp [hempty]
      have hsmall : C.card ≤ 1 := card_le_one_iff.mpr fun hu hw => hinj hu hw rfl
      obtain ⟨hvs, hvc⟩ := mem_inter.mp hv
      exact (card_le_card inter_subset_right).trans
        (hsmall.trans (hpos S v hvs (hc hvc)))
    have haFit : Fits r A := fun S =>
      (card_le_card (inter_subset_inter_left (subset_insert x A))).trans (hb S)
    obtain ⟨c, hfix, hmap, hfit⟩ := ih haFit ha
    obtain ⟨T, ht, hmax⟩ := exists_max_tight hzero A
    have hxt : x ∉ T := by
      intro hxT
      have h := hb T
      rw [inter_insert_of_mem hxT, card_insert_of_notMem (by simp [hx]), ht] at h
      omega
    -- The prefix points themselves need not all lie in the tight cut.
    let d : V → V := fun v => if v ∈ T ∪ A then c v else x
    refine ⟨d, ?_, ?_, ?_⟩
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · simp [d, hx, hxt]
      · simp [d, hv, hfix v hv]
    · intro v hv
      dsimp [d]
      split
      · exact mem_insert_of_mem (hmap v hv)
      · exact mem_insert_self _ _
    · intro C hc hinj
      apply fits_extend hsub haFit ht hmax
      · apply hfit _ (inter_subset_left.trans hc)
        intro u hu v hv he
        obtain ⟨huC, huT⟩ := mem_inter.mp hu
        obtain ⟨hvC, hvT⟩ := mem_inter.mp hv
        exact hinj huC hvC (by simp [d, huT, hvT, he])
      · apply card_le_one_iff.mpr
        intro u v hu hv
        obtain ⟨huC, hu'⟩ := mem_sdiff.mp hu
        obtain ⟨hvC, hv'⟩ := mem_sdiff.mp hv
        exact hinj huC hvC (by simp only [d, ite_eq_right hu', ite_eq_right hv'])

/-! ## The boundary functional -/

variable {c : V → V} {K : Finset V} {k : ℕ} {u v : V}

/-- Sum the coordinates for which the set of colors is exactly `K`. -/
private def detector (c : V → V) (K : Finset V) :
    (Finset V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  ∑ J : Finset V with J.image c = K, LinearMap.proj J

private theorem detector_apply (c : V → V) (K : Finset V) (f : Finset V → ZMod 2) :
    detector c K f = ∑ J : Finset V, if J.image c = K then f J else 0 := by
  rw [detector, LinearMap.sum_apply, sum_filter]
  rfl

/-- When the colors fix `B`, precisely the face omitting `v` contributes. -/
private theorem detector_one (hb : B.card = k) (hv : v ∈ B)
    (hfix : ∀ w ∈ B, c w = w) : detector c (B.erase v) (boundary k B) = 1 := by
  have him : ∀ J ⊆ B, J.image c = J := by
    intro J hj
    exact (image_congr (g := id) (fun w hw => hfix w (hj hw))).trans image_id
  rw [detector_apply, sum_eq_single_of_mem _ (mem_univ (B.erase v))]
  · simp [him _ (erase_subset v B), boundary, card_erase_add_one hv, hb, erase_subset]
  · intro J _ hne
    by_cases hj : J ⊆ B
    · simp [him J hj, hne]
    · simp [boundary, hj]

omit [Fintype V] in
private theorem face_eq_erase {J : Finset V} (hc : C.card = k) (hu : u ∈ C)
    (hj : J.card + 1 = k ∧ J ⊆ C) (hmiss : u ∉ J) : J = C.erase u := by
  apply eq_of_subset_of_card_le
  · intro w hw
    exact mem_erase.mpr ⟨fun e => hmiss (e ▸ hw), hj.2 hw⟩
  · have := card_erase_add_one hu
    omega

omit [Fintype V] in
private theorem image_erase_collision (hv : v ∈ C) (hne : u ≠ v) (he : c u = c v) :
    (C.erase u).image c = C.image c := by
  apply Subset.antisymm (image_subset_image (erase_subset u C))
  intro w hw
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
  by_cases hxu : x = u
  · exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hne.symm, hv⟩, by rw [hxu, he]⟩
  · exact mem_image_of_mem _ (mem_erase.mpr ⟨hxu, hx⟩)

/-- A repeated color forces cancellation. Only the two faces deleting
one of the colliding points can contribute, and their color sets agree. -/
private theorem injOn_of_detector_ne_zero (hc : C.card = k) (hk : K.card + 1 = k)
    (hn : detector c K (boundary k C) ≠ 0) : Set.InjOn c (C : Set V) := by
  intro u hu v hv he
  change u ∈ C at hu
  change v ∈ C at hv
  by_contra hne
  change u ≠ v at hne
  apply hn
  rw [detector_apply, ← sum_subset (subset_univ {C.erase u, C.erase v})]
  · have hdiff : C.erase u ≠ C.erase v := (erase_inj C hu).ne.mpr hne
    rw [sum_pair hdiff, image_erase_collision hv hne he, image_erase_collision hu hne.symm he.symm]
    simp only [boundary, card_erase_add_one hu, card_erase_add_one hv, hc, erase_subset,
      and_self, ↓reduceIte, CharTwo.add_self_eq_zero]
  · intro J _ hj
    by_cases him : J.image c = K
    · by_cases hface : J.card + 1 = k ∧ J ⊆ C
      · have huj : u ∈ J := by
          by_contra h
          exact hj (mem_insert.mpr (.inl (face_eq_erase hc hu hface h)))
        have hvj : v ∈ J := by
          by_contra h
          exact hj (mem_insert.mpr (.inr (mem_singleton.mpr (face_eq_erase hc hv hface h))))
        have hinj : Set.InjOn c (J : Set V) := card_image_iff.mp (by rw [him]; omega)
        exact (hne (hinj huj hvj he)).elim
      · simp [boundary, hface]
    · simp [him]

/-- A nonempty feasible set in the family gives a nonzero evaluation on
the span. Some generator must then have distinct colors and hence fit. -/
private theorem exists_fits_of_span {𝒜 : Finset (Finset V)}
    (hzero : r ∅ = 0)
    (hsub : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T)
    (hpos : ∀ S : Finset V, ∀ v ∈ S, v ∈ D → 0 < r S)
    (hk : 1 ≤ k) (hb : B.card = k) (hfit : Fits r B)
    (ha : ∀ C ∈ 𝒜, C ⊆ D ∧ C.card = k)
    (hspan : boundary k B ∈ Submodule.span (ZMod 2) ((boundary k) '' (𝒜 : Set (Finset V)))) :
    ∃ C ∈ 𝒜, Fits r C := by
  have hne : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨c, hfix, _, hcolor⟩ := exists_coloring hzero hsub hpos hfit hne
  obtain ⟨v, hv⟩ := hne
  have herase : (B.erase v).card + 1 = k := (card_erase_add_one hv).trans hb
  by_contra hnone
  have hle : Submodule.span (ZMod 2) ((boundary k) '' (𝒜 : Set (Finset V))) ≤
      LinearMap.ker (detector c (B.erase v)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨C, hc, rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra hn
    obtain ⟨hd, hcard⟩ := ha C hc
    exact hnone ⟨C, hc, hcolor C hd (injOn_of_detector_ne_zero hcard herase hn)⟩
  have hzeroB := LinearMap.mem_ker.mp (hle hspan)
  exact one_ne_zero ((detector_one hb hv hfix).symm.trans hzeroB)

/-! ## Residual capacities after rounding down -/

variable [Fintype E] {G : Net V E} {b : V → ℝ} {p : E → ℝ}

private def residualCap (G : Net V E) (b : V → ℝ) (p : E → ℝ) (S : Finset V) : ℕ :=
  G.allowed p S - ∑ v ∈ S, floorVec b v

omit [Fintype V] in
private theorem floor_le_of_body (hp : p ∈ G.body b) (v : V) :
    (floorVec b v : ℝ) ≤ b v := by
  apply Nat.floor_le
  rw [← hp.2]
  apply sum_nonneg
  intro e _
  unfold Net.share
  apply add_nonneg
  · split
    · exact (hp.1 e).1
    · exact le_rfl
  · split
    · exact sub_nonneg.mpr (hp.1 e).2
    · exact le_rfl

private theorem floor_bounds (hp : p ∈ G.body b)
    (hcut : ∀ S : Finset V, ∑ v ∈ S, b v ≤ (G.allowed p S : ℝ)) :
    (∀ S : Finset V, ∑ v ∈ S, floorVec b v ≤ G.allowed p S) ∧
    (∀ S : Finset V, ∀ v ∈ S, v ∈ terminals b → 0 < residualCap G b p S) := by
  have hf := floor_le_of_body hp
  constructor
  · intro S
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_sum]
    exact (sum_le_sum fun v _ => hf v).trans (hcut S)
  · intro S v hv ht
    have hlt : (floorVec b v : ℝ) < b v := sub_pos.mp (mem_filter.mp ht).2
    apply Nat.sub_pos_of_lt
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_sum]
    exact (sum_lt_sum (fun w _ => hf w) ⟨v, hv, hlt⟩).trans_le (hcut S)

omit [Fintype V] in
private theorem residual_submodular
    (hf : ∀ S : Finset V, ∑ v ∈ S, floorVec b v ≤ G.allowed p S)
    (hsub : ∀ S T, G.allowed p (S ∪ T) + G.allowed p (S ∩ T) ≤
      G.allowed p S + G.allowed p T)
    (S T : Finset V) :
    residualCap G b p (S ∪ T) + residualCap G b p (S ∩ T) ≤
      residualCap G b p S + residualCap G b p T := by
  unfold residualCap
  have h₁ := hf (S ∪ T)
  have h₂ := hf (S ∩ T)
  have h₃ := hsub S T
  have h₄ : (∑ v ∈ S ∪ T, floorVec b v) + (∑ v ∈ S ∩ T, floorVec b v) =
      (∑ v ∈ S, floorVec b v) + ∑ v ∈ T, floorVec b v := sum_union_inter
  omega

omit [Fintype V] in
private theorem fits_iff
    (hf : ∀ S : Finset V, ∑ v ∈ S, floorVec b v ≤ G.allowed p S)
    (B : Finset V) :
    Fits (residualCap G b p) B ↔ ∀ S : Finset V, (∑ v ∈ S, rounded b B v) ≤ G.allowed p S := by
  unfold Fits
  apply forall_congr'
  intro S
  simp only [rounded, sum_add_distrib, sum_boole, filter_mem_eq_inter, Nat.cast_id, residualCap]
  have := hf S
  omega

end BoundarySpan

open BoundarySpan in
/-- Theorem 6.2, first part. If the boundaries indexed by `A` span those
indexed by `F`, then `A` respects every point respected by `F`. -/
theorem Net.realizes_of_boundary_span [Fintype V] [Fintype E]
    (G : Net V E) {b : V → ℝ} {p : E → ℝ} {k : ℕ} {F A : Finset (Finset V)}
    (hk : 1 ≤ k) (hAF : A ⊆ F)
    (hF : ∀ B ∈ F, B ⊆ terminals b ∧ B.card = k)
    (hspan : ∀ B ∈ F, boundary k B ∈
      Submodule.span (ZMod 2) ((boundary k) '' (A : Set (Finset V))))
    (hp : p ∈ G.body b)
    (hcut : ∀ S : Finset V, ∑ v ∈ S, b v ≤ (G.allowed p S : ℝ))
    (hsub : ∀ S T, G.allowed p (S ∪ T) + G.allowed p (S ∩ T) ≤
      G.allowed p S + G.allowed p T)
    (hreal : ∀ B : Finset V, B ⊆ terminals b → B.card = k →
      (G.Realizes (rounded b B) p ↔
        ∀ S : Finset V, (∑ v ∈ S, rounded b B v) ≤ G.allowed p S)) :
    (∃ B ∈ F, G.Realizes (rounded b B) p) → ∃ B ∈ A, G.Realizes (rounded b B) p := by
  rintro ⟨B, hb, hresp⟩
  obtain ⟨hfloor, hpos⟩ := floor_bounds hp hcut
  have hzero : residualCap G b p ∅ = 0 := by simp [residualCap, Net.allowed]
  have hiff : ∀ C ∈ F, Fits (residualCap G b p) C ↔ G.Realizes (rounded b C) p := by
    intro C hc
    obtain ⟨hd, hcard⟩ := hF C hc
    exact (fits_iff hfloor C).trans (hreal C hd hcard).symm
  obtain ⟨C, hc, hfit⟩ := exists_fits_of_span hzero (residual_submodular hfloor hsub)
    hpos hk (hF B hb).2 ((hiff B hb).mpr hresp) (fun C hc => hF C (hAF hc)) (hspan B hb)
  exact ⟨C, hc, (hiff C (hAF hc)).mp hfit⟩

end Networks
