-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.ThreeSlabsCore

/-!
# Family VW (`§13`, Appendix A `V:margin`): Three Slabs — Omission Beyond `2/3` (`Theorem 1.11(i)`)

Proves `theorem_1_11_part_i`: there exists an absolute `η > 0` such that every normalized
three-slab cube body `K` (`\eqref{slabs}`, `m = 3`) with `|a_{ij}| ≤ 2/3 + η` satisfies
`I(K) ≤ 2^d`, with equality iff `K = C`, and when `K ≠ C`, omitting any corner maximizing the
greatest distance of the three heights from `[0, 1]` leaves `2^d - 1` strictly inward orthant
lights illuminating `K`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

private abbrev MPoint (d : ℕ) := Fin d → ℝ
private abbrev MCorner (d : ℕ) := Fin d → Bool
private abbrev MHeight (d : ℕ) := (Fin d → ℝ) →ᵃ[ℝ] ℝ
private abbrev MFamily (d : ℕ) := Fin 3 → MHeight d
private abbrev MRow := Fin 3 × Bool

section MarginHelpers

variable {d : ℕ}

private def mHeight (f : MFamily d) (r : MRow) : MHeight d :=
  reflectedHeight f r.1 r.2

private def mValue (f : MFamily d) (r : MRow) (b : MCorner d) : ℝ :=
  mHeight f r (cornerVec b)

private def mPeak (f : MFamily d) (b : MCorner d) : ℝ :=
  max (unitIntervalDist (f 0 (cornerVec b)))
    (max (unitIntervalDist (f 1 (cornerVec b)))
      (unitIntervalDist (f 2 (cornerVec b))))

private def mFits (p : MPoint d) (b : MCorner d) : Prop :=
  ∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)

private def mFlip (b : MCorner d) (i : Fin d) : MCorner d :=
  fun j => if j = i then !(b j) else b j

private def mNear (v b : MCorner d) : Prop :=
  ∃ i, b = mFlip v i

private def mExterior (f : MFamily d) (b : MCorner d) : Prop :=
  ∃ r : MRow, mValue f r b ≤ 0

private def mWeight (p : MPoint d) (b : MCorner d) (i : Fin d) : ℝ :=
  if b i then 1 - p i else p i

private def mMoving (p : MPoint d) : Finset (Fin d) :=
  Finset.univ.filter fun j => p j ≠ 0 ∧ p j ≠ 1

private lemma mMoving_mem (p : MPoint d) (j : Fin d) :
    j ∈ mMoving p ↔ p j ≠ 0 ∧ p j ≠ 1 := by
  simp [mMoving]

private lemma mHeight_false (f : MFamily d) (i : Fin 3) (p : MPoint d) :
    mHeight f (i, false) p = f i p := by
  rfl

private lemma mHeight_true (f : MFamily d) (i : Fin 3) (p : MPoint d) :
    mHeight f (i, true) p = 1 - f i p := by
  rfl

private lemma mAffine_diff (A : MHeight d) (x y : MPoint d) :
    A.linear (x - y) = A x - A y := by
  have h := A.map_vadd y (x - y)
  rw [vadd_eq_add, sub_add_cancel, vadd_eq_add] at h
  exact eq_sub_of_add_eq h.symm

private lemma mAffine_continuous (A : MHeight d) :
    Continuous (fun x => A x) := by
  have he : (fun x => A x) = fun x => A.linear x + A 0 := by
    funext x
    have h := mAffine_diff A x 0
    rw [sub_zero] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  rw [he]
  exact A.linear.continuous_of_finiteDimensional.add continuous_const

private lemma mBody_closed (f : MFamily d) :
    IsClosed (slabCubeBody f) := by
  have he : slabCubeBody f =
      unitCube d ∩ ⋂ i : Fin 3, (fun x => f i x) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [slabCubeBody]
  rw [he]
  exact (isConvexBody_unitCube d).isClosed.inter
    (isClosed_iInter fun i => isClosed_Icc.preimage (mAffine_continuous (f i)))

private lemma mHeight_nonneg (f : MFamily d) {x : MPoint d}
    (hx : x ∈ slabCubeBody f) (r : MRow) :
    0 ≤ mHeight f r x := by
  rcases r with ⟨i, s⟩
  cases s
  · exact (hx.2 i).1
  · rw [mHeight_true]
    exact sub_nonneg.mpr (hx.2 i).2

private lemma mFlip_ne (b : MCorner d) (i : Fin d) :
    mFlip b i ≠ b := by
  intro h
  have hi := congrFun h i
  cases hb : b i <;> simp [mFlip, hb] at hi

private lemma mFlip_twice (b : MCorner d) (i : Fin d) :
    mFlip (mFlip b i) i = b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [mFlip]
  · simp [mFlip, h]

private lemma mNear_no_triangle {v b : MCorner d} {i : Fin d}
    (hb : mNear v b) : ¬ mNear v (mFlip b i) := by
  rintro ⟨k, hk⟩
  obtain ⟨j, rfl⟩ := hb
  by_cases hij : i = j
  · subst j
    rw [mFlip_twice] at hk
    exact mFlip_ne v k hk.symm
  · by_cases hki : k = i
    · subst k
      have h := congrFun hk j
      cases hv : v j <;> simp [mFlip, Ne.symm hij, hv] at h
    · have h := congrFun hk i
      cases hv : v i <;> simp [mFlip, hij, Ne.symm hki, hv] at h

private lemma mFits_exists (p : MPoint d) :
    ∃ b : MCorner d, mFits p b := by
  refine ⟨fun i => if p i = 1 then true else false, ?_⟩
  intro j
  constructor
  · intro h
    simp [h]
  · intro h
    simp [h]

private lemma mFits_eq_of_fixed {p : MPoint d} {b : MCorner d}
    (hb : mFits p b) {j : Fin d} (hj : j ∉ mMoving p) :
    p j = cornerVec b j := by
  by_cases h0 : p j = 0
  · simp [cornerVec, (hb j).1 h0, h0]
  · have h1 : p j = 1 := by
      by_contra h1
      exact hj ((mMoving_mem p j).mpr ⟨h0, h1⟩)
    simp [cornerVec, (hb j).2 h1, h1]

private lemma mFits_flip {p : MPoint d} {b : MCorner d} {i : Fin d}
    (hb : mFits p b) (hi : i ∈ mMoving p) :
    mFits p (mFlip b i) := by
  intro j
  by_cases h : j = i
  · subst j
    obtain ⟨h0, h1⟩ := (mMoving_mem p i).mp hi
    exact ⟨fun he => (h0 he).elim, fun he => (h1 he).elim⟩
  · simpa [mFlip, h] using hb j

private lemma mFits_flip_of_ne {p : MPoint d} {b : MCorner d} {i : Fin d}
    (hb : mFits p b) (hi : p i ≠ cornerVec b i) :
    mFits p (mFlip b i) := by
  apply mFits_flip hb
  by_contra h
  exact hi (mFits_eq_of_fixed hb h)

private lemma mWeight_nonneg {p : MPoint d} (hp : p ∈ unitCube d)
    (b : MCorner d) (i : Fin d) : 0 ≤ mWeight p b i := by
  unfold mWeight
  split
  · exact sub_nonneg.mpr (hp i).2
  · exact (hp i).1

private lemma mWeight_le_one {p : MPoint d} (hp : p ∈ unitCube d)
    (b : MCorner d) (i : Fin d) : mWeight p b i ≤ 1 := by
  unfold mWeight
  split
  · exact sub_le_self _ (hp i).1
  · exact (hp i).2

private lemma mWeight_zero {p : MPoint d} {b : MCorner d} {i : Fin d}
    (hi : p i = cornerVec b i) : mWeight p b i = 0 := by
  rw [mWeight, hi]
  cases h : b i <;> simp [cornerVec, h]

private lemma mWeight_pos {p : MPoint d} (hp : p ∈ unitCube d)
    {b : MCorner d} {i : Fin d} (hi : p i ≠ cornerVec b i) :
    0 < mWeight p b i := by
  cases h : b i
  · have hn : p i ≠ 0 := by simpa [cornerVec, h] using hi
    simpa [mWeight, h] using lt_of_le_of_ne (hp i).1 (Ne.symm hn)
  · have hn : p i ≠ 1 := by simpa [cornerVec, h] using hi
    simpa [mWeight, h] using sub_pos.mpr (lt_of_le_of_ne (hp i).2 hn)

private lemma mWeight_flip (p : MPoint d) (b : MCorner d) (i : Fin d) :
    mWeight p (mFlip b i) i = 1 - mWeight p b i := by
  cases h : b i <;> simp [mWeight, mFlip, h]

private lemma mCorner_expansion (p : MPoint d) (b : MCorner d) :
    p - cornerVec b =
      ∑ i : Fin d, mWeight p b i • (cornerVec (mFlip b i) - cornerVec b) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · cases h : b j <;>
      simp [mWeight, cornerVec, mFlip, h] <;> ring
  · intro i _ hij
    simp [cornerVec, mFlip, Ne.symm hij]
  · simp

private lemma mAffine_expansion (A : MHeight d) (p : MPoint d) (b : MCorner d) :
    A p - A (cornerVec b) =
      ∑ i : Fin d, mWeight p b i *
        (A (cornerVec (mFlip b i)) - A (cornerVec b)) := by
  rw [← mAffine_diff, mCorner_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, mAffine_diff, smul_eq_mul]

private lemma mAffine_min_corner (A : MHeight d) (p : MPoint d)
    (hp : p ∈ unitCube d) :
    ∃ b : MCorner d, A (cornerVec b) ≤ A p := by
  classical
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image
    (Finset.univ : Finset (MCorner d)) (fun b => A (cornerVec b))
    Finset.univ_nonempty
  refine ⟨b, sub_nonneg.mp ?_⟩
  rw [mAffine_expansion A p b]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (mWeight_nonneg hp b i)
    (sub_nonneg.mpr (hb (mFlip b i) (Finset.mem_univ _)))

private lemma mAffine_nonincreasing_neighbor (A : MHeight d)
    (p : MPoint d) (hp : p ∈ unitCube d) (v : MCorner d)
    (hne : p ≠ cornerVec v) (hA : A p ≤ A (cornerVec v)) :
    ∃ i : Fin d, p i ≠ cornerVec v i ∧
      A (cornerVec (mFlip v i)) ≤ A (cornerVec v) := by
  classical
  by_contra h
  have hstrict : ∀ i, p i ≠ cornerVec v i →
      A (cornerVec v) < A (cornerVec (mFlip v i)) := by
    intro i hi
    exact lt_of_not_ge fun he => h ⟨i, hi, he⟩
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ cornerVec v i := by
    by_contra hh
    apply hne
    funext j
    by_contra hj
    exact hh ⟨j, hj⟩
  have hpos : 0 < A p - A (cornerVec v) := by
    rw [mAffine_expansion A p v]
    apply Finset.sum_pos'
    · intro j _
      by_cases hj : p j = cornerVec v j
      · rw [mWeight_zero hj, zero_mul]
      · exact mul_nonneg (mWeight_nonneg hp v j)
          (sub_nonneg.mpr (hstrict j hj).le)
    · exact ⟨i, Finset.mem_univ _, mul_pos (mWeight_pos hp hi)
        (sub_pos.mpr (hstrict i hi))⟩
  exact (not_lt_of_ge hA) (sub_pos.mp hpos)

private lemma mPeak_spec (f : MFamily d) (b : MCorner d) :
    (∀ i : Fin 3, unitIntervalDist (f i (cornerVec b)) ≤ mPeak f b) ∧
    ∃ i : Fin 3, unitIntervalDist (f i (cornerVec b)) = mPeak f b := by
  constructor
  · intro i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · unfold mPeak
    rcases max_choice (unitIntervalDist (f 0 (cornerVec b)))
        (max (unitIntervalDist (f 1 (cornerVec b)))
          (unitIntervalDist (f 2 (cornerVec b)))) with h | h
    · exact ⟨0, h.symm⟩
    · rw [h]
      rcases max_choice (unitIntervalDist (f 1 (cornerVec b)))
          (unitIntervalDist (f 2 (cornerVec b))) with h' | h'
      · exact ⟨1, h'.symm⟩
      · exact ⟨2, h'.symm⟩

private lemma mInterval_bound {t S : ℝ} (h : unitIntervalDist t ≤ S) :
    -S ≤ t ∧ t ≤ 1 + S := by
  unfold unitIntervalDist unitIntervalExcess at h
  have h₁ : -t ≤ S := le_trans (le_max_left _ _) ((max_le_iff.mp h).2)
  have h₂ : t - 1 ≤ S := le_trans (le_max_right _ _) ((max_le_iff.mp h).2)
  constructor <;> linarith

private lemma mMaximizer_data (f : MFamily d)
    (hne : slabCubeBody f ≠ unitCube d) (v : MCorner d)
    (hmax : ∀ (b : MCorner d) (i : Fin 3),
      unitIntervalDist (f i (cornerVec b)) ≤ mPeak f v) :
    0 < mPeak f v ∧
      (∀ r : MRow, ∀ x ∈ unitCube d, -mPeak f v ≤ mHeight f r x) ∧
      ∃ F : MRow, mValue f F v = -mPeak f v := by
  have hbound : ∀ r : MRow, ∀ x ∈ unitCube d,
      -mPeak f v ≤ mHeight f r x := by
    intro r x hx
    obtain ⟨b, hb⟩ := mAffine_min_corner (mHeight f r) x hx
    apply le_trans _ hb
    rcases r with ⟨i, s⟩
    obtain ⟨hl, hu⟩ := mInterval_bound (hmax b i)
    cases s
    · exact hl
    · rw [mHeight_true]
      linarith
  have hpos : 0 < mPeak f v := by
    by_contra h
    have hs := le_of_not_gt h
    apply hne
    apply Set.Subset.antisymm
    · exact fun _ hx => hx.1
    · intro x hx
      refine ⟨hx, fun i => ?_⟩
      have hl := hbound (i, false) x hx
      have hu := hbound (i, true) x hx
      rw [mHeight_false] at hl
      rw [mHeight_true] at hu
      constructor <;> linarith
  refine ⟨hpos, hbound, ?_⟩
  obtain ⟨i, hi⟩ := (mPeak_spec f v).2
  unfold unitIntervalDist unitIntervalExcess at hi
  rcases max_choice (0 : ℝ)
      (max (-(f i (cornerVec v))) (f i (cornerVec v) - 1)) with h | h
  · rw [h] at hi
    linarith
  · rw [h] at hi
    rcases max_choice (-(f i (cornerVec v))) (f i (cornerVec v) - 1) with h' | h'
    · rw [h'] at hi
      refine ⟨(i, false), ?_⟩
      change f i (cornerVec v) = -mPeak f v
      linarith
    · rw [h'] at hi
      refine ⟨(i, true), ?_⟩
      change 1 - f i (cornerVec v) = -mPeak f v
      linarith

private lemma mMaximizer_outside (f : MFamily d) (v : MCorner d)
    (S : ℝ) (hS : 0 < S) (F : MRow) (hF : mValue f F v = -S) :
    cornerVec v ∉ slabCubeBody f := by
  intro hv
  have h := mHeight_nonneg f hv F
  change 0 ≤ mValue f F v at h
  linarith

private lemma mFlip_difference (b : MCorner d) (i : Fin d) :
    cornerVec (mFlip b i) - cornerVec b =
      if b i then -(Pi.single i (1 : ℝ)) else Pi.single i (1 : ℝ) := by
  funext j
  by_cases h : j = i
  · subst j
    cases hb : b i <;> simp [cornerVec, mFlip, hb]
  · cases hb : b i <;> simp [cornerVec, mFlip, h, hb, Pi.single_apply]

private lemma mEdge_bound (f : MFamily d)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (r : MRow) (b : MCorner d) (i : Fin d) :
    |mValue f r (mFlip b i) - mValue f r b| ≤ 667 / 1000 := by
  rcases r with ⟨k, s⟩
  have h : |f k (cornerVec (mFlip b i)) - f k (cornerVec b)| ≤ 667 / 1000 := by
    rw [← mAffine_diff, mFlip_difference]
    cases hb : b i
    · simpa [slabCoeff, hb] using hc k i
    · simpa [slabCoeff, hb, map_neg] using hc k i
  cases s
  · exact h
  · change |(1 - f k (cornerVec (mFlip b i))) -
        (1 - f k (cornerVec b))| ≤ 667 / 1000
    rw [show (1 - f k (cornerVec (mFlip b i))) -
        (1 - f k (cornerVec b)) =
        -(f k (cornerVec (mFlip b i)) - f k (cornerVec b)) by ring,
      abs_neg]
    exact h

private lemma mEdge_interpolation (A : MHeight d) (q : MPoint d)
    (b : MCorner d) (i : Fin d) (hb : mFits q b)
    (hfree : mMoving q = {i}) :
    A q = (1 - mWeight q b i) * A (cornerVec b) +
      mWeight q b i * A (cornerVec (mFlip b i)) := by
  have h := mAffine_expansion A q b
  rw [Finset.sum_eq_single i] at h
  · linarith
  · intro j _ hji
    have hj : j ∉ mMoving q := by simp [hfree, hji]
    rw [mWeight_zero (mFits_eq_of_fixed hb hj), zero_mul]
  · simp

private lemma mEdge_distance (f : MFamily d)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (q : MPoint d) (hq : q ∈ unitCube d)
    (b : MCorner d) (i : Fin d) (hb : mFits q b)
    (hfree : mMoving q = {i}) (r : MRow)
    (hr : mHeight f r q ≤ 0) :
    mValue f r b ≤ mWeight q b i * (667 / 1000) := by
  have he := mEdge_interpolation (mHeight f r) q b i hb hfree
  change mHeight f r q =
    (1 - mWeight q b i) * mValue f r b +
      mWeight q b i * mValue f r (mFlip b i) at he
  have hl := (abs_le.mp (mEdge_bound f hc r b i)).1
  have hm := mul_le_mul_of_nonneg_left hl (mWeight_nonneg hq b i)
  linarith

private lemma mActive_injective (f : MFamily d) (p : MPoint d)
    (R : Finset MRow) (ha : ∀ r ∈ R, mHeight f r p = 0) :
    Set.InjOn Prod.fst (R : Set MRow) := by
  rintro ⟨i, s⟩ hs ⟨j, t⟩ ht hij
  change i = j at hij
  subst j
  have h₁ := ha (i, s) hs
  have h₂ := ha (i, t) ht
  cases s <;> cases t
  · rfl
  · rw [mHeight_false] at h₁
    rw [mHeight_true] at h₂
    linarith
  · rw [mHeight_true] at h₁
    rw [mHeight_false] at h₂
    linarith
  · rfl

private lemma mActive_card (f : MFamily d) (p : MPoint d)
    (R : Finset MRow) (ha : ∀ r ∈ R, mHeight f r p = 0) :
    R.card ≤ 3 := by
  have he := Finset.card_image_of_injOn (mActive_injective f p R ha)
  calc
    R.card = (R.image Prod.fst).card := he.symm
    _ ≤ (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = 3 := by simp

private lemma mWeighted_neighbor (f : MFamily d) (hn : IsNormalizedSlabCube f)
    (v u : MCorner d) (hu : mNear v u) (R : Finset MRow)
    (lam : MRow → ℝ) (hlam : ∀ r ∈ R, 0 ≤ lam r)
    (hmax : ∀ x ∈ unitCube d,
      ∑ r ∈ R, lam r * mHeight f r x ≤
        ∑ r ∈ R, lam r * mValue f r u) :
    0 ≤ ∑ r ∈ R, lam r * mValue f r v := by
  obtain ⟨i, rfl⟩ := hu
  obtain ⟨x, hx, hxi⟩ : ∃ x ∈ slabCubeBody f, x i = cornerVec v i := by
    cases h : v i
    · simpa [cornerVec, h] using (hn.2.2.1 i).1
    · simpa [cornerVec, h] using (hn.2.2.1 i).2
  let y := x + (cornerVec (mFlip v i) - cornerVec v)
  have hy : y ∈ unitCube d := by
    intro j
    by_cases hji : j = i
    · subst j
      have he : y i = cornerVec (mFlip v i) i := by
        change x i + (cornerVec (mFlip v i) i - cornerVec v i) = _
        rw [hxi]
        ring
      rw [he]
      exact cornerVec_mem_unitCube (mFlip v i) i
    · have he : y j = x j := by
        simp [y, cornerVec, mFlip, hji]
      rw [he]
      exact hx.1 j
  have hdiff : ∀ r : MRow,
      mHeight f r y - mValue f r (mFlip v i) =
        mHeight f r x - mValue f r v := by
    intro r
    unfold mValue
    rw [← mAffine_diff, ← mAffine_diff]
    congr 1
    dsimp [y]
    abel
  have he :
      (∑ r ∈ R, lam r * mHeight f r y) -
          (∑ r ∈ R, lam r * mValue f r (mFlip v i)) =
        (∑ r ∈ R, lam r * mHeight f r x) -
          (∑ r ∈ R, lam r * mValue f r v) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← mul_sub, ← mul_sub, hdiff]
  have hnon : 0 ≤ ∑ r ∈ R, lam r * mHeight f r x :=
    Finset.sum_nonneg fun r hr => mul_nonneg (hlam r hr) (mHeight_nonneg f hx r)
  have hle := hmax y hy
  linarith

private def mPossible (f : MFamily d) (v b : MCorner d) (R : Finset MRow) : Prop :=
  ∀ lam : MRow → ℝ,
    (∀ r ∈ R, 0 ≤ lam r) →
    (∃ r ∈ R, lam r = 1) →
    (∀ r ∈ R, lam r ≤ 1) →
    (∀ x ∈ unitCube d,
      ∑ r ∈ R, lam r * mHeight f r x ≤
        ∑ r ∈ R, lam r * mValue f r b) →
    (mNear v b → 0 ≤ ∑ r ∈ R, lam r * mValue f r v) →
    (∑ r ∈ R, lam r * mValue f r b) < 1

private lemma mPossible_of_sum (f : MFamily d) (v b : MCorner d)
    (R : Finset MRow)
    (hs : ∑ r ∈ R, max (0 : ℝ) (mValue f r b) < 1) :
    mPossible f v b R := by
  intro lam hl _ hu _ _
  apply lt_of_le_of_lt _ hs
  apply Finset.sum_le_sum
  intro r hr
  by_cases h : 0 ≤ mValue f r b
  · rw [max_eq_right h]
    exact mul_le_of_le_one_left h (hu r hr)
  · rw [max_eq_left (le_of_not_ge h)]
    exact mul_nonpos_of_nonneg_of_nonpos (hl r hr) (le_of_not_ge h)

private lemma mPossible_of_negative (f : MFamily d) (v b : MCorner d)
    (R : Finset MRow) (hb : mNear v b)
    (hneg : ∀ r ∈ R, mValue f r v < 0) :
    mPossible f v b R := by
  intro lam hl hunit _ _ hzero
  obtain ⟨r, hr, he⟩ := hunit
  have hlt : (∑ s ∈ R, lam s * mValue f s v) < 0 := by
    apply Finset.sum_neg'
    · intro s hs
      exact mul_nonpos_of_nonneg_of_nonpos (hl s hs) (hneg s hs).le
    · exact ⟨r, hr, by rw [he, one_mul]; exact hneg r hr⟩
  exact ((not_lt_of_ge (hzero hb)) hlt).elim

private lemma mPossible_feasible (f : MFamily d) (hn : IsNormalizedSlabCube f)
    (v b : MCorner d) (R : Finset MRow) (h : mPossible f v b R) :
    ∃ w : MPoint d, IsStrictlyInwardAtCorner b w ∧
      ∀ r ∈ R, 0 < (mHeight f r).linear w := by
  by_cases hR : R.Nonempty
  · by_contra hinf
    obtain ⟨lam, hl, hu, hone, hmax, hsum⟩ :=
      slab_infeasible_sep f hn b R hR hinf
    have hzero : mNear v b → 0 ≤ ∑ r ∈ R, lam r * mValue f r v :=
      fun hb => mWeighted_neighbor f hn v b hb R lam hl hmax
    exact (not_lt_of_ge hsum) (h lam hl hu hone hmax hzero)
  · have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
    subst R
    exact slab_feasible_of_sum_pos_lt f hn b ∅ (by simp)

end MarginHelpers

section MarginReduction

variable {d : ℕ}

private def mPreserves (p q : MPoint d) : Prop :=
  ∀ j, (p j = 0 → q j = 0) ∧ (p j = 1 → q j = 1)

private lemma mPreserves_refl (p : MPoint d) : mPreserves p p :=
  fun _ => ⟨id, id⟩

private lemma mPreserves_trans {p q z : MPoint d}
    (hp : mPreserves p q) (hq : mPreserves q z) : mPreserves p z :=
  fun j => ⟨fun h => (hq j).1 ((hp j).1 h), fun h => (hq j).2 ((hp j).2 h)⟩

private lemma mPreserves_fits {p q : MPoint d} {b : MCorner d}
    (hp : mPreserves p q) (hb : mFits q b) : mFits p b :=
  fun j => ⟨fun h => (hb j).1 ((hp j).1 h), fun h => (hb j).2 ((hp j).2 h)⟩

private lemma mPreserves_subset {p q : MPoint d} (h : mPreserves p q) :
    mMoving q ⊆ mMoving p := by
  intro j hj
  obtain ⟨h0, h1⟩ := (mMoving_mem q j).mp hj
  exact (mMoving_mem p j).mpr
    ⟨fun he => h0 ((h j).1 he), fun he => h1 ((h j).2 he)⟩

private def mTravel (a z : ℝ) : ℝ :=
  if 0 < z then (1 - a) / z else a / (-z)

private lemma mTravel_pos {a z : ℝ} (ha : 0 < a) (ha' : a < 1) (hz : z ≠ 0) :
    0 < mTravel a z := by
  unfold mTravel
  split
  · exact div_pos (sub_pos.mpr ha') (by assumption)
  · rename_i h
    exact div_pos ha (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hz))

private lemma mTravel_mem {a z t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ≠ 0) (ht : 0 < t) (hle : t ≤ mTravel a z) :
    a + t * z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mTravel at hle
  split at hle
  · rename_i h
    have h₁ := (le_div_iff₀ h).mp hle
    have h₂ := mul_pos ht h
    constructor <;> linarith [ha.1]
  · rename_i h
    have hn : z < 0 := lt_of_le_of_ne (le_of_not_gt h) hz
    have h₁ := (le_div_iff₀ (neg_pos.mpr hn)).mp hle
    have h₂ := mul_neg_of_pos_of_neg ht hn
    constructor <;> linarith [ha.2]

private lemma mTravel_endpoint (a z : ℝ) (hz : z ≠ 0) :
    a + mTravel a z * z = 0 ∨ a + mTravel a z * z = 1 := by
  unfold mTravel
  split
  · right
    rw [div_mul_cancel₀ _ hz]
    ring
  · left
    have h := div_mul_cancel₀ a (neg_ne_zero.mpr hz)
    linarith

private lemma mExit_cube (q z : MPoint d) (hq : q ∈ unitCube d)
    (hz : z ≠ 0) (hsupp : ∀ j, j ∉ mMoving q → z j = 0) :
    ∃ t : ℝ, 0 < t ∧ q + t • z ∈ unitCube d ∧
      mPreserves q (q + t • z) ∧
      (mMoving (q + t • z)).card < (mMoving q).card := by
  classical
  let I := Finset.univ.filter fun j => z j ≠ 0
  have hI : I.Nonempty := by
    by_contra h
    apply hz
    funext j
    change z j = 0
    by_contra hj
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image I
    (fun j => mTravel (q j) (z j)) hI
  have hzi : z i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hmi : i ∈ mMoving q := by
    by_contra h
    exact hzi (hsupp i h)
  obtain ⟨hi0, hi1⟩ := (mMoving_mem q i).mp hmi
  let t := mTravel (q i) (z i)
  have ht : 0 < t := mTravel_pos
    (lt_of_le_of_ne (hq i).1 (Ne.symm hi0))
    (lt_of_le_of_ne (hq i).2 hi1) hzi
  have hfixed : mPreserves q (q + t • z) := by
    intro j
    by_cases hj : j ∈ mMoving q
    · obtain ⟨h0, h1⟩ := (mMoving_mem q j).mp hj
      exact ⟨fun he => (h0 he).elim, fun he => (h1 he).elim⟩
    · have he := hsupp j hj
      simp [he]
  refine ⟨t, ht, ?_, hfixed, ?_⟩
  · intro j
    change q j + t * z j ∈ Set.Icc (0 : ℝ) 1
    by_cases hj : z j = 0
    · simpa [hj] using hq j
    · exact mTravel_mem (hq j) hj ht
        (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  · have hnot : i ∉ mMoving (q + t • z) := by
      intro h
      obtain ⟨h0, h1⟩ := (mMoving_mem _ i).mp h
      rcases mTravel_endpoint (q i) (z i) hzi with he | he
      · exact h0 he
      · exact h1 he
    apply Finset.card_lt_card
    exact ⟨mPreserves_subset hfixed, fun h => hnot (h hmi)⟩

private def mExtend (I : Finset (Fin d)) : (↥I → ℝ) →ₗ[ℝ] MPoint d where
  toFun x j := if h : j ∈ I then x ⟨j, h⟩ else 0
  map_add' x y := by
    funext j
    by_cases hj : j ∈ I <;> simp [hj]
  map_smul' c x := by
    funext j
    by_cases hj : j ∈ I <;> simp [hj]

private lemma mExtend_injective (I : Finset (Fin d)) :
    Function.Injective (mExtend I) := by
  intro x y h
  funext j
  have he := congrFun h j.1
  simpa [mExtend, j.2] using he

private lemma mDescent_direction (f : MFamily d) (q : MPoint d)
    (R : Finset MRow) (hne : R.Nonempty)
    (hcard : R.card ≤ (mMoving q).card) :
    ∃ z : MPoint d, z ≠ 0 ∧
      (∀ j, j ∉ mMoving q → z j = 0) ∧
      ∀ r ∈ R, (mHeight f r).linear z ≤ 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hne
  let I := mMoving q
  let J := R.erase r₀
  let E := mExtend I
  let L : (↥I → ℝ) →ₗ[ℝ] (↥J → ℝ) :=
    { toFun := fun x r =>
        (mHeight f r.1).linear (E x) - (mHeight f r₀).linear (E x)
      map_add' := by
        intro x y
        funext r
        simp only [map_add, Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        funext r
        simp [map_smul, smul_sub, mul_sub] }
  have hdim : Module.finrank ℝ (↥J → ℝ) < Module.finrank ℝ (↥I → ℝ) := by
    simp only [Module.finrank_pi, Fintype.card_coe]
    dsimp [J, I]
    rw [Finset.card_erase_of_mem hr₀]
    have hp := Finset.card_pos.mpr ⟨r₀, hr₀⟩
    omega
  have hninj : ¬ Function.Injective L := by
    intro h
    exact (not_le_of_gt hdim) (LinearMap.finrank_le_finrank_of_injective h)
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y, L x = L y ∧ x ≠ y := by
    by_contra h
    apply hninj
    intro x y he
    by_contra hne
    exact h ⟨x, y, he, hne⟩
  let z := E x - E y
  have hz : z ≠ 0 := by
    intro he
    exact hne (mExtend_injective I (sub_eq_zero.mp he))
  have hsupp : ∀ j, j ∉ mMoving q → z j = 0 := by
    intro j hj
    have hj' : j ∉ I := hj
    simp [z, E, mExtend, hj']
  have heq : ∀ r ∈ R,
      (mHeight f r).linear z = (mHeight f r₀).linear z := by
    intro r hr
    by_cases he : r = r₀
    · rw [he]
    · have hr' : r ∈ J := Finset.mem_erase.mpr ⟨he, hr⟩
      have h := congrFun hxy ⟨r, hr'⟩
      change (mHeight f r).linear (E x) - (mHeight f r₀).linear (E x) =
        (mHeight f r).linear (E y) - (mHeight f r₀).linear (E y) at h
      dsimp [z]
      rw [map_sub, map_sub]
      linarith
  by_cases h : (mHeight f r₀).linear z ≤ 0
  · refine ⟨z, hz, hsupp, ?_⟩
    intro r hr
    rw [heq r hr]
    exact h
  · refine ⟨-z, neg_ne_zero.mpr hz, ?_, ?_⟩
    · intro j hj
      simp [hsupp j hj]
    · intro r hr
      rw [map_neg, heq r hr]
      exact neg_nonpos.mpr (le_of_not_ge h)

private lemma mTarget_reduce (f : MFamily d) (p : MPoint d)
    (hp : p ∈ slabCubeBody f) (R : Finset MRow)
    (hne : R.Nonempty) (ha : ∀ r ∈ R, mHeight f r p = 0) :
    ∃ q : MPoint d, q ∈ unitCube d ∧ mPreserves p q ∧
      (mMoving q).card < R.card ∧
      (∀ r ∈ R, mHeight f r q ≤ 0) ∧
      ∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0 := by
  classical
  let T : MPoint d → Prop := fun q =>
    q ∈ unitCube d ∧ mPreserves p q ∧ ∀ r ∈ R, mHeight f r q ≤ 0
  have hex : ∃ n : ℕ, ∃ q : MPoint d, T q ∧ (mMoving q).card = n :=
    ⟨(mMoving p).card, p,
      ⟨hp.1, mPreserves_refl p, fun r hr => (ha r hr).le⟩, rfl⟩
  obtain ⟨q, hq, hqcard⟩ := Nat.find_spec hex
  have hmin : ∀ y : MPoint d, T y → (mMoving q).card ≤ (mMoving y).card := by
    intro y hy
    rw [hqcard]
    exact Nat.find_min' hex ⟨y, hy, rfl⟩
  obtain ⟨hcube, hpres, hsub⟩ := hq
  have hno : ∀ z : MPoint d, z ≠ 0 →
      (∀ j, j ∉ mMoving q → z j = 0) →
      (∀ r ∈ R, (mHeight f r).linear z ≤ 0) → False := by
    intro z hz hs hd
    obtain ⟨t, ht, hmem, hfix, hlt⟩ := mExit_cube q z hcube hz hs
    apply (not_le_of_gt hlt)
    apply hmin
    refine ⟨hmem, mPreserves_trans hpres hfix, ?_⟩
    intro r hr
    have he := mAffine_diff (mHeight f r) (q + t • z) q
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at he
    have hmul := mul_nonpos_of_nonneg_of_nonpos ht.le (hd r hr)
    linarith [hsub r hr]
  refine ⟨q, hcube, hpres, ?_, hsub, ?_⟩
  · by_contra h
    obtain ⟨z, hz, hs, hd⟩ := mDescent_direction f q R hne (le_of_not_gt h)
    exact hno z hz hs hd
  · intro b hb
    by_contra h
    have hpos : ∀ r ∈ R, 0 < mValue f r b := by
      intro r hr
      exact lt_of_not_ge fun he => h ⟨r, hr, he⟩
    have hne' : q - cornerVec b ≠ 0 := by
      intro he
      have heq := sub_eq_zero.mp he
      obtain ⟨r, hr⟩ := hne
      have hh := hsub r hr
      rw [heq] at hh
      exact (not_lt_of_ge hh) (hpos r hr)
    apply hno (q - cornerVec b) hne'
    · intro j hj
      exact sub_eq_zero.mpr (mFits_eq_of_fixed hb hj)
    · intro r hr
      rw [mAffine_diff]
      exact sub_nonpos.mpr (le_trans (hsub r hr) (hpos r hr).le)

end MarginReduction

section MarginPrescription

variable {d : ℕ}

private def mTau (S : ℝ) : ℝ :=
  if S ≤ 8 / 15 then 0 else 3 / 50

private structure mRules (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (P : MCorner d → Finset MRow) : Prop where
  possible : ∀ b, b ≠ v → mPossible f v b (P b)
  miss : ∀ b, b ≠ v → mExterior f b → ∀ r, r ∉ P b →
    27 / 100 ≤ mValue f r b ∧ (¬ mNear v b → 49 / 100 ≤ mValue f r b)
  first : ∀ u, mNear v u → F ∈ P u
  small_zero : S ≤ 8 / 15 → ∀ u, mNear v u →
    ∀ r, mValue f r v = 0 → mValue f r u ≤ 0 →
      ∀ g, mValue f g v ≤ 0 → g ∈ P u
  small_negative : S ≤ 8 / 15 → ∀ u, mNear v u →
    ∀ g, mValue f g v < 0 →
      (0 < mValue f F u ∨ mValue f g u ≤ 0 ∨
        ∃ h : MRow, h.1 ≠ F.1 ∧ mValue f h u ≤ 0) → g ∈ P u
  small_pair : S ≤ 8 / 15 → ∀ u, mNear v u →
    ∀ g h : MRow, g.1 ≠ F.1 → h.1 ≠ F.1 → g.1 ≠ h.1 →
      mValue f g v < 0 → mValue f h v < 0 → g ∈ P u
  large_miss : 8 / 15 < S → ∀ u, mNear v u →
    ∀ g, mValue f g v ≤ 3 / 50 → g ∉ P u →
      329 / 1000 ≤ mValue f g u ∧
      (mExterior f u → 499 / 1000 ≤ mValue f g u) ∧
      (∀ h : MRow, h.1 ≠ F.1 → -17 / 100 ≤ mValue f h u) ∧
      (∀ h : MRow, h.1 ≠ F.1 →
        329 / 1000 ≤ mValue f g u + mValue f h u)
  square : ∀ (R : Finset MRow) (q : MPoint d),
    R.card = 3 → Set.InjOn Prod.fst (R : Set MRow) →
    q ∈ unitCube d → (mMoving q).card = 2 →
    (∀ r ∈ R, mHeight f r q ≤ 0) →
    (∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0) →
    (¬ mFits q v ∨ ∃ r ∈ R, mTau S < mValue f r v) →
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧ R ⊆ P b

private lemma mValue_opposite (f : MFamily d) (b : MCorner d)
    (r s : MRow) (he : r.1 = s.1) (hne : r ≠ s) :
    mValue f r b + mValue f s b = 1 := by
  rcases r with ⟨i, a⟩
  rcases s with ⟨j, c⟩
  change i = j at he
  subst j
  cases a <;> cases c
  · exact (hne rfl).elim
  · change f i (cornerVec b) + (1 - f i (cornerVec b)) = 1
    ring
  · change 1 - f i (cornerVec b) + f i (cornerVec b) = 1
    ring
  · exact (hne rfl).elim

private def mOrdinary (f : MFamily d) (b : MCorner d) : Finset MRow :=
  Finset.univ.filter fun r => mValue f r b < 1 / 2

private lemma mOrdinary_mem (f : MFamily d) (b : MCorner d) (r : MRow) :
    r ∈ mOrdinary f b ↔ mValue f r b < 1 / 2 := by
  simp [mOrdinary]

private lemma mOrdinary_possible (f : MFamily d) (v b : MCorner d)
    (he : mExterior f b) : mPossible f v b (mOrdinary f b) := by
  classical
  let R := mOrdinary f b
  have hinj : Set.InjOn Prod.fst (R : Set MRow) := by
    intro r hr s hs hrs
    by_contra hne
    have h₁ := (mOrdinary_mem f b r).mp hr
    have h₂ := (mOrdinary_mem f b s).mp hs
    linarith [mValue_opposite f b r s hrs hne]
  have hcard : R.card ≤ 3 := by
    rw [← Finset.card_image_of_injOn hinj]
    exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
  obtain ⟨r, hr⟩ := he
  have hr' : r ∈ R := (mOrdinary_mem f b r).mpr (by linarith)
  apply mPossible_of_sum
  change (∑ s ∈ R, max (0 : ℝ) (mValue f s b)) < 1
  rw [← Finset.add_sum_erase R (fun s => max (0 : ℝ) (mValue f s b)) hr',
    max_eq_left hr, zero_add]
  have hc : (R.erase r).card ≤ 2 := by
    rw [Finset.card_erase_of_mem hr']
    omega
  have hlt : ∀ s ∈ R.erase r, max (0 : ℝ) (mValue f s b) < 1 / 2 := by
    intro s hs
    exact max_lt (by norm_num)
      ((mOrdinary_mem f b s).mp (Finset.mem_erase.mp hs).2)
  by_cases hn : (R.erase r).Nonempty
  · obtain ⟨s, hs⟩ := hn
    have ht : (∑ s ∈ R.erase r, max (0 : ℝ) (mValue f s b)) <
        ∑ _s ∈ R.erase r, (1 / 2 : ℝ) :=
      Finset.sum_lt_sum (fun t ht => (hlt t ht).le) ⟨s, hs, hlt s hs⟩
    have hc' : ((R.erase r).card : ℝ) ≤ 2 := by exact_mod_cast hc
    simp only [Finset.sum_const, nsmul_eq_mul] at ht
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    norm_num

private structure mQuad (x y a b c e : ℝ) : Prop where
  xpos : 0 < x
  xlt : x < 1
  ypos : 0 < y
  ylt : y < 1
  plane : a + e = b + c
  horiz : |b - a| ≤ 667 / 1000
  vert : |c - a| ≤ 667 / 1000
  low : (1 - x - y) * a + x * b + y * c ≤ 0

private lemma mQuad_swap {x y a b c e : ℝ} (h : mQuad x y a b c e) :
    mQuad y x a c b e := by
  refine ⟨h.ypos, h.ylt, h.xpos, h.xlt, ?_, h.vert, h.horiz, ?_⟩
  · linarith only [h.plane]
  · linarith only [h.low]

private lemma mQuad_flipX {x y a b c e : ℝ} (h : mQuad x y a b c e) :
    mQuad (1 - x) y b a e c := by
  refine ⟨sub_pos.mpr h.xlt, sub_lt_self _ h.xpos,
    h.ypos, h.ylt, ?_, ?_, ?_, ?_⟩
  · linarith only [h.plane]
  · rw [abs_sub_comm]
    exact h.horiz
  · rw [show e - b = c - a by linarith only [h.plane]]
    exact h.vert
  · have hp : y * (a + e) = y * (b + c) := by rw [h.plane]
    linarith only [h.low, hp]

private lemma mQuad_flipY {x y a b c e : ℝ} (h : mQuad x y a b c e) :
    mQuad x (1 - y) c e a b :=
  mQuad_swap (mQuad_flipX (mQuad_swap h))

private lemma mQuad_diagFlip {x y a b c e : ℝ} (h : mQuad x y a b c e) :
    mQuad (1 - x) (1 - y) e c b a :=
  mQuad_flipY (mQuad_flipX h)

private lemma mQuad_edge {x y a b c e : ℝ} (h : mQuad x y a b c e) :
    (1 - x) * a + x * b ≤ 667 / 1000 * y := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp h.vert).1 h.ypos.le
  linarith only [h.low, hm]

private lemma mQuad_dist {x y a b c e : ℝ} (h : mQuad x y a b c e) :
    a ≤ 667 / 1000 * (x + y) := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp h.horiz).1 h.xpos.le
  linarith only [mQuad_edge h, hm]

private lemma mMoving_weight {q : MPoint d} (hq : q ∈ unitCube d)
    (b : MCorner d) (i : Fin d) (hi : i ∈ mMoving q) :
    0 < mWeight q b i ∧ mWeight q b i < 1 := by
  obtain ⟨h0, h1⟩ := (mMoving_mem q i).mp hi
  have h₀ := lt_of_le_of_ne (hq i).1 (Ne.symm h0)
  have h₁ := lt_of_le_of_ne (hq i).2 h1
  unfold mWeight
  split <;> constructor <;> linarith

private lemma mSquare_quad (f : MFamily d)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (q : MPoint d) (hq : q ∈ unitCube d)
    (b : MCorner d) (hb : mFits q b) (i j : Fin d)
    (hij : i ≠ j) (hfree : mMoving q = {i, j})
    (r : MRow) (hr : mHeight f r q ≤ 0) :
    mQuad (mWeight q b i) (mWeight q b j)
      (mValue f r b) (mValue f r (mFlip b i))
      (mValue f r (mFlip b j)) (mValue f r (mFlip (mFlip b i) j)) := by
  have hi := mMoving_weight hq b i (by simp [hfree])
  have hj := mMoving_weight hq b j (by simp [hfree])
  refine ⟨hi.1, hi.2, hj.1, hj.2, ?_,
    mEdge_bound f hc r b i, mEdge_bound f hc r b j, ?_⟩
  · have h₁ := mAffine_diff (mHeight f r)
      (cornerVec (mFlip (mFlip b i) j)) (cornerVec (mFlip b i))
    have h₂ := mAffine_diff (mHeight f r)
      (cornerVec (mFlip b j)) (cornerVec b)
    rw [mFlip_difference, show mFlip b i j = b j by simp [mFlip, Ne.symm hij]] at h₁
    rw [mFlip_difference] at h₂
    unfold mValue
    linarith only [h₁, h₂]
  · let L := fun k : Fin d => mWeight q b k *
      (mValue f r (mFlip b k) - mValue f r b)
    have hs := mAffine_expansion (mHeight f r) q b
    change mHeight f r q - mValue f r b = ∑ k : Fin d, L k at hs
    have he : (∑ k ∈ mMoving q, L k) = ∑ k : Fin d, L k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      dsimp only [L]
      rw [mWeight_zero (mFits_eq_of_fixed hb hk), zero_mul]
    rw [← he, hfree, Finset.sum_insert (by simp [hij]),
      Finset.sum_singleton] at hs
    dsimp only [L] at hs
    linarith only [hs, hr]

private def mDrop (t x y : ℝ) : Prop :=
  t ≤ 667 / 1000 * x + (t - 133 / 1000) * y ∨
  t ≤ 667 / 1000 * y + (t - 133 / 1000) * x

private lemma mQuad_drop {x y a b c e t : ℝ}
    (h : mQuad x y a b c e) (ha : t ≤ a) (he : -(534 / 1000) ≤ e) :
    mDrop t x y := by
  have hbc : a - 534 / 1000 ≤ b + c := by linarith only [h.plane, he]
  rcases le_total y x with hy | hx
  · left
    have h₁ := mul_le_mul_of_nonneg_left hbc h.ypos.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h.horiz).1
      (sub_nonneg.mpr hy)
    have h₃ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.ylt.le)
    linarith only [h.low, h₁, h₂, h₃]
  · right
    have h₁ := mul_le_mul_of_nonneg_left hbc h.xpos.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h.vert).1
      (sub_nonneg.mpr hx)
    have h₃ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.xlt.le)
    linarith only [h.low, h₁, h₂, h₃]

private lemma mDrop_swap {t x y : ℝ} (h : mDrop t x y) :
    mDrop t y x :=
  Or.symm h

private lemma mQuad_diagonal {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (ha : 333 / 1000 ≤ a) (he : 1 / 2 ≤ e) :
    1 / 2 ≤ b ∨ 1 / 2 ≤ c := by
  by_contra hn
  have hb : b < 1 / 2 := lt_of_not_ge fun hh => hn (Or.inl hh)
  have hc : c < 1 / 2 := lt_of_not_ge fun hh => hn (Or.inr hh)
  have hb' : 0 < b := by linarith only [h.plane, ha, he, hc]
  have hc' : 0 < c := by linarith only [h.plane, ha, he, hb]
  rcases le_total (x + y) 1 with hl | hl
  · have h₁ := mul_nonneg (show 0 ≤ 1 - x - y by linarith)
      (show 0 ≤ a by linarith)
    linarith only [h.low, h₁, mul_pos h.xpos hb', mul_pos h.ypos hc']
  · have h₁ := mul_nonneg (show 0 ≤ x + y - 1 by linarith)
      (show 0 ≤ b + c - a by linarith only [h.plane, he])
    have h₂ := mul_pos (sub_pos.mpr h.ylt) hb'
    have h₃ := mul_pos (sub_pos.mpr h.xlt) hc'
    linarith only [h.low, h₁, h₂, h₃]

private lemma mSmall_no_band {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (ha : mDrop (333 / 1000) x y)
    (hb : mDrop (1 / 2) (1 - x) y)
    (hc : mDrop (1 / 2) x (1 - y))
    (he : mDrop (1 / 2) (1 - x) (1 - y)) :
    ¬ (333 / 1000 ≤ a ∧ 1 / 2 ≤ b) ∧
    ¬ (1 / 2 ≤ c ∧ 1 / 2 ≤ e) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hl := mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr h.xlt).le
    have hr := mul_le_mul_of_nonneg_left h₂ h.xpos.le
    have hxy : 333 / 1000 + 167 / 1000 * x ≤ 667 / 1000 * y := by
      linarith only [hl, hr, mQuad_edge h]
    rcases hc with hc | hc <;> rcases he with he | he <;>
      linarith only [hc, he, hxy, h.xpos, h.xlt]
  · rintro ⟨h₁, h₂⟩
    have hl := mul_le_mul_of_nonneg_left h₁ (sub_pos.mpr h.xlt).le
    have hr := mul_le_mul_of_nonneg_left h₂ h.xpos.le
    have hxy : 1 / 2 ≤ 667 / 1000 * (1 - y) := by
      linarith only [hl, hr, mQuad_edge (mQuad_flipY h)]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      linarith only [ha, hb, hxy, h.xpos, h.xlt]

private lemma mSmall_avoiding_impossible
    (R : Finset MRow) (hcard : R.card = 3)
    (A B C D : MRow → ℝ) (x y : ℝ)
    (hq : ∀ r ∈ R, mQuad x y (A r) (B r) (C r) (D r))
    (hbound : ∀ r ∈ R, -(534 / 1000) ≤ A r ∧ -(534 / 1000) ≤ B r ∧
      -(534 / 1000) ≤ C r ∧ -(534 / 1000) ≤ D r)
    (hA : ∃ r ∈ R, 333 / 1000 ≤ A r)
    (hB : ∃ r ∈ R, 1 / 2 ≤ B r)
    (hC : ∃ r ∈ R, 1 / 2 ≤ C r)
    (hD : ∃ r ∈ R, 1 / 2 ≤ D r) : False := by
  classical
  obtain ⟨a, ha, ha'⟩ := hA
  obtain ⟨b, hb, hb'⟩ := hB
  obtain ⟨c, hc, hc'⟩ := hC
  obtain ⟨e, he, he'⟩ := hD
  have da := mQuad_drop (hq a ha) ha' (hbound a ha).2.2.2
  have db := mQuad_drop (mQuad_flipX (hq b hb)) hb' (hbound b hb).2.2.1
  have dc := mQuad_drop (mQuad_flipY (hq c hc)) hc' (hbound c hc).2.1
  have de := mQuad_drop (mQuad_diagFlip (hq e he)) he' (hbound e he).1
  have hor := fun r hr => mSmall_no_band (hq r hr) da db dc de
  have ver := fun r hr => mSmall_no_band (mQuad_swap (hq r hr))
    (mDrop_swap da) (mDrop_swap dc) (mDrop_swap db) (mDrop_swap de)
  have hab : a ≠ b := by
    intro h
    apply (hor a ha).1
    exact ⟨ha', h.symm ▸ hb'⟩
  have hac : a ≠ c := by
    intro h
    apply (ver a ha).1
    exact ⟨ha', h.symm ▸ hc'⟩
  have hbe : b ≠ e := by
    intro h
    apply (ver b hb).2
    exact ⟨hb', h.symm ▸ he'⟩
  have hce : c ≠ e := by
    intro h
    apply (hor c hc).2
    exact ⟨hc', h.symm ▸ he'⟩
  have hae : a ≠ e := by
    intro h
    have hd : 1 / 2 ≤ D a := h.symm ▸ he'
    rcases mQuad_diagonal (hq a ha) ha' hd with hl | hl
    · exact (hor a ha).1 ⟨ha', hl⟩
    · exact (ver a ha).1 ⟨ha', hl⟩
  have hbc : b ≠ c := by
    intro h
    have hd : 1 / 2 ≤ C b := h.symm ▸ hc'
    rcases mQuad_diagonal (mQuad_flipX (hq b hb))
        (by linarith only [hb']) hd with hl | hl
    · exact (hor b hb).1 ⟨by linarith only [hl], hb'⟩
    · exact (ver b hb).2 ⟨hb', hl⟩
  have hsub : ({a, b, c, e} : Finset MRow) ⊆ R := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  simp [hab, hac, hae, hbc, hbe, hce, hcard] at hle

private structure mSmallNeighbor (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (u : MCorner d) (T : Finset MRow) : Prop where
  possible : mPossible f v u T
  first : F ∈ T
  zero : ∀ r, mValue f r v = 0 → mValue f r u ≤ 0 →
    ∀ g, mValue f g v ≤ 0 → g ∈ T
  negative : ∀ g, mValue f g v < 0 →
    (0 < mValue f F u ∨ mValue f g u ≤ 0 ∨
      ∃ h : MRow, h.1 ≠ F.1 ∧ mValue f h u ≤ 0) → g ∈ T
  pair : ∀ g h : MRow, g.1 ≠ F.1 → h.1 ≠ F.1 → g.1 ≠ h.1 →
    mValue f g v < 0 → mValue f h v < 0 → g ∈ T
  miss : mExterior f u → ∀ g, g ∉ T → 333 / 1000 ≤ mValue f g u
  weak : mExterior f u → ∀ g, g ∉ T → mValue f g u < 1 / 2 →
    713 / 1000 ≤ mValue f g v ∨ 333 / 1000 + S ≤ mValue f g u
  nonpos : mExterior f u → ∀ g, g ∉ T → mValue f g v ≤ 0 →
    ∀ h : MRow, h.1 ≠ F.1 → h.1 ≠ g.1 →
      0 ≤ mValue f h v ∧ 333 / 1000 ≤ mValue f h u
  priority : mExterior f u → ∀ g, g ∉ T →
    38 / 100 < S → mValue f g v ≤ 282 / 1000 →
    mValue f g u ≤ 667 / 1000 →
    ∀ h : MRow, h.1 ≠ F.1 → h.1 ≠ g.1 → -17 / 100 ≤ mValue f h u

private lemma mQuad_first_bound {x y a b c e : ℝ}
    (h : mQuad x y a b c e) (hy : y ≤ x)
    (hd : x + y ≤ 1251 / 1000) (hb : 333 / 1000 ≤ b) :
    a ≤ 562 / 1000 := by
  by_contra hn
  have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (sub_pos.mpr h.xlt)
  have h₂ := mul_le_mul_of_nonneg_left hb h.xpos.le
  linarith only [h₁, h₂, mQuad_edge h, hy, hd]

private lemma mQuad_positive_first {x y a b c e S : ℝ}
    (h : mQuad x y a b c e) (hy : y ≤ x)
    (hd : x + y ≤ 1251 / 1000)
    (ha : 0 < a) (hb : 333 / 1000 ≤ b)
    (hw : b < 1 / 2 → 713 / 1000 ≤ a ∨ 333 / 1000 + S ≤ b)
    (hc : -S ≤ c) :
    1 / 2 ≤ b ∧ a ≤ 282 / 1000 ∧ b ≤ 667 / 1000 ∧
    c < -(38 / 100) ∧ 38 / 100 < S ∧ x - y ≤ 251 / 1000 := by
  have ha' := mQuad_first_bound h hy hd hb
  have hr : x + y - 1 ≤ 402 / 1000 * x := by linarith only [hy, hd]
  have hmul := mul_le_mul_of_nonneg_right hr ha.le
  have hb' : 1 / 2 ≤ b := by
    by_contra hn
    rcases hw (lt_of_not_ge hn) with hk | hk
    · linarith only [ha', hk]
    · have h₁ := mul_le_mul_of_nonneg_left hk h.xpos.le
      have h₂ := mul_le_mul_of_nonneg_left hc h.ypos.le
      have h₃ := mul_le_mul_of_nonneg_left ha' h.xpos.le
      have h₄ := mul_nonneg (sub_nonneg.mpr hy)
        (show 0 ≤ S by
          by_contra hs
          have hcp : 0 < c := by linarith only [hc, hs]
          have hbp := mul_le_mul_of_nonneg_left hb h.xpos.le
          have hap := mul_le_mul_of_nonneg_left ha' h.xpos.le
          linarith only [h.low, hmul, hbp, hap, mul_pos h.ypos hcp, h.xpos])
      linarith only [h.low, hmul, h₁, h₂, h₃, h₄, h.xpos]
  have ha'' : a ≤ 282 / 1000 := by
    by_contra hn
    have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (sub_pos.mpr h.xlt)
    have h₂ := mul_le_mul_of_nonneg_left hb' h.xpos.le
    linarith only [h₁, h₂, mQuad_edge h, hy, hd]
  have hbu : b ≤ 667 / 1000 := by
    by_contra hn
    have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) h.xpos
    have h₂ := mul_pos (sub_pos.mpr h.xlt) ha
    linarith only [h₁, h₂, mQuad_edge h, hy]
  have hcl : c < -(38 / 100) := by
    by_contra hn
    have h₁ := mul_le_mul_of_nonneg_left hb' h.xpos.le
    have h₂ := mul_le_mul_of_nonneg_left (le_of_not_gt hn) h.ypos.le
    have h₃ := mul_le_mul_of_nonneg_left ha'' h.xpos.le
    linarith only [h.low, hmul, h₁, h₂, h₃, hy, h.xpos]
  have hdiff : x - y ≤ 251 / 1000 := by
    linarith only [mQuad_dist (mQuad_flipX h), hb']
  exact ⟨hb', ha'', hbu, hcl, by linarith only [hc, hcl], hdiff⟩

private lemma mQuad_nonpos_other {x y a b c e : ℝ}
    (h : mQuad x y a b c e) (hy : y ≤ x)
    (hd : x + y ≤ 1251 / 1000) (ha : 0 ≤ a)
    (hb : 333 / 1000 ≤ b) : c < 0 := by
  have ha' := mQuad_first_bound h hy hd hb
  have hr : x + y - 1 ≤ 402 / 1000 * x := by linarith only [hy, hd]
  have h₁ := mul_le_mul_of_nonneg_right hr ha
  have h₂ := mul_le_mul_of_nonneg_left ha' h.xpos.le
  have h₃ := mul_le_mul_of_nonneg_left hb h.xpos.le
  by_contra hn
  have h₄ := mul_nonneg h.ypos.le (le_of_not_gt hn)
  linarith only [h.low, h₁, h₂, h₃, h₄, h.xpos]

private lemma mQuad_second_strong {x y a b c e S : ℝ}
    (h : mQuad x y a b c e)
    (hd : x + y ≤ 1251 / 1000) (hdiff : x - y ≤ 251 / 1000)
    (hs : 38 / 100 < S) (hc : 333 / 1000 ≤ c)
    (hw : c < 1 / 2 → 713 / 1000 ≤ a ∨ 333 / 1000 + S ≤ c) :
    1 / 2 ≤ c := by
  by_contra hn
  rcases hw (lt_of_not_ge hn) with ha | ha
  · have h₁ := mul_le_mul_of_nonneg_left ha (sub_pos.mpr h.ylt).le
    have h₂ := mul_le_mul_of_nonneg_left hc h.ypos.le
    linarith only [h₁, h₂, mQuad_edge (mQuad_swap h), hd, hdiff]
  · linarith only [ha, hs, hn]

private lemma mQuad_two_misses {x y a b c e A B C E : ℝ}
    (hg : mQuad x y a b c e) (hh : mQuad x y A B C E)
    (hd : x + y ≤ 1251 / 1000)
    (ha : 0 < a) (ha' : a ≤ 282 / 1000)
    (hb : 1 / 2 ≤ b) (hc : -(534 / 1000) ≤ c)
    (hA : 0 < A) (hB : -17 / 100 ≤ B) (hC : 1 / 2 ≤ C) :
    False := by
  have h₁ := mul_le_mul_of_nonneg_left hb hg.xpos.le
  have h₂ := mul_le_mul_of_nonneg_left hC hg.ypos.le
  rcases le_total (x + y) 1 with hl | hl
  · have h₃ := mul_nonneg (show 0 ≤ 1 - x - y by linarith) hA.le
    have h₄ := mul_le_mul_of_nonneg_left hB hg.xpos.le
    have h₅ := mul_pos (sub_pos.mpr hg.xlt) ha
    linarith only [h₁, h₂, h₃, h₄, h₅, hh.low, mQuad_edge hg, hg.xpos]
  · have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hh.horiz).1
      (show 0 ≤ x + y - 1 by linarith)
    have h₄ := mul_le_mul_of_nonneg_left hB (sub_pos.mpr hg.ylt).le
    have hx : 745 / 1000 ≤ x := by
      linarith only [hh.low, h₂, h₃, h₄, hg.ypos]
    have h₅ := mul_le_mul_of_nonneg_left ha'
      (show 0 ≤ x + y - 1 by linarith)
    have h₆ := mul_le_mul_of_nonneg_left hc hg.ypos.le
    linarith only [hg.low, h₁, h₅, h₆, hd, hx]

private lemma mThird_row (R : Finset MRow)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (F g : MRow) :
    ∃ h ∈ R, h.1 ≠ F.1 ∧ h.1 ≠ g.1 := by
  classical
  by_contra hn
  have hsub : R.image Prod.fst ⊆ ({F.1, g.1} : Finset (Fin 3)) := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : r.1 = F.1
    · exact Or.inl h
    · right
      by_contra h'
      exact hn ⟨r, hr, h, h'⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, hcard] at hle
  by_cases he : F.1 = g.1
  · simp [he] at hle
  · simp [he] at hle

private lemma mSmall_through_impossible (f : MFamily d)
    (v u w z : MCorner d) (S : ℝ) (F : MRow)
    (hS : 0 < S) (hs : S ≤ 8 / 15) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ p ∈ unitCube d, -S ≤ mHeight f r p)
    (R : Finset MRow) (hcard : R.card = 3)
    (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (x y : ℝ) (hy : y ≤ x)
    (hq : ∀ r ∈ R, mQuad x y (mValue f r v) (mValue f r u)
      (mValue f r w) (mValue f r z))
    (U W : Finset MRow)
    (hu : mSmallNeighbor f v S F u U)
    (hw : mSmallNeighbor f v S F w W)
    (heu : mExterior f u) (hew : mExterior f w)
    (hmu : ∃ r ∈ R, r ∉ U) (hmw : ∃ r ∈ R, r ∉ W)
    (hmz : ∃ r ∈ R, 1 / 2 ≤ mValue f r z) : False := by
  obtain ⟨k, hk, hk'⟩ := hmz
  have hd : x + y ≤ 1251 / 1000 := by
    linarith only [mQuad_dist (mQuad_diagFlip (hq k hk)), hk']
  have hother : ∀ r ∈ R, r ≠ F → r.1 ≠ F.1 := by
    intro r hr hne he
    have hop := mValue_opposite f v r F he hne
    linarith only [hop, hF, hS, mQuad_dist (hq r hr), hd]
  obtain ⟨g, hg, hgu⟩ := hmu
  obtain ⟨t, ht, htw⟩ := hmw
  have hgF := hother g hg (fun h => hgu (h.symm ▸ hu.first))
  have htF := hother t ht (fun h => htw (h.symm ▸ hw.first))
  have hgu' := hu.miss heu g hgu
  have htw' := hw.miss hew t htw
  have hgv : 0 < mValue f g v := by
    by_contra hn
    have hg0 := le_of_not_gt hn
    have hneg : ∀ r ∈ R, r.1 ≠ F.1 → r.1 ≠ g.1 → mValue f r w < 0 := by
      intro r hr hrF hrg
      obtain ⟨hrv, hru⟩ := hu.nonpos heu g hgu hg0 r hrF hrg
      exact mQuad_nonpos_other (hq r hr) hy hd hrv hru
    by_cases he : t.1 = g.1
    · have heq : t = g := hinj ht hg he
      subst t
      obtain ⟨r, hr, hrF, hrg⟩ := mThird_row R hcard hinj F g
      have h₁ := (hw.nonpos hew g htw hg0 r hrF hrg).2
      linarith only [h₁, hneg r hr hrF hrg]
    · linarith only [htw', hneg t ht htF he]
  have hgw : -S ≤ mValue f g w := hbound g _ (cornerVec_mem_unitCube w)
  obtain ⟨hgb, hga, hguu, hgw', hs', hdiff⟩ :=
    mQuad_positive_first (hq g hg) hy hd hgv hgu' (hu.weak heu g hgu) hgw
  have htg : t.1 ≠ g.1 := by
    intro he
    have heq : t = g := hinj ht hg he
    subst t
    linarith only [htw', hgw']
  have htv : 0 < mValue f t v := by
    by_contra hn
    have h₁ := (hw.nonpos hew t htw (le_of_not_gt hn) g hgF (Ne.symm htg)).2
    linarith only [h₁, hgw']
  have htu := hu.priority heu g hgu hs' hga hguu t htF htg
  have htw'' := mQuad_second_strong (hq t ht) hd hdiff hs' htw'
    (hw.weak hew t htw)
  exact mQuad_two_misses (hq g hg) (hq t ht) hd hgv hga hgb
    (by linarith only [hs, hgw]) htv htu htw''

private lemma mNear_unique_on_face (q : MPoint d) (v b c : MCorner d)
    (hv : ¬ mFits q v) (hb : mFits q b) (hc : mFits q c)
    (hnb : mNear v b) (hnc : mNear v c) : b = c := by
  obtain ⟨i, rfl⟩ := hnb
  obtain ⟨j, rfl⟩ := hnc
  by_cases hij : i = j
  · rw [hij]
  have hi : i ∉ mMoving q := by
    intro h
    apply hv
    simpa only [mFlip_twice] using mFits_flip hb h
  have he := (mFits_eq_of_fixed hb hi).symm.trans (mFits_eq_of_fixed hc hi)
  cases h : v i <;> simp [cornerVec, mFlip, hij, h] at he

private lemma mSmall_square (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (P : MCorner d → Finset MRow)
    (hS : 0 < S) (hs : S ≤ 8 / 15) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ p ∈ unitCube d, -S ≤ mHeight f r p)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hnear : ∀ u, mNear v u → mSmallNeighbor f v S F u (P u))
    (hfar : ∀ b, ¬ mNear v b → mExterior f b →
      ∀ r, r ∉ P b → 1 / 2 ≤ mValue f r b)
    (R : Finset MRow) (q : MPoint d) (hcard : R.card = 3)
    (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (hq : q ∈ unitCube d) (hdim : (mMoving q).card = 2)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0)
    (hext : ∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0) :
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧ R ⊆ P b := by
  classical
  by_contra hn
  have hfail : ∀ b, b ≠ v → mFits q b → ∃ r ∈ R, r ∉ P b := by
    intro b hne hb
    by_contra h
    apply hn
    refine ⟨b, hne, hb, ?_⟩
    intro r hr
    by_contra hm
    exact h ⟨r, hr, hm⟩
  have he : ∀ b, mFits q b → mExterior f b := by
    intro b hb
    obtain ⟨r, _, hr⟩ := hext b hb
    exact ⟨r, hr⟩
  obtain ⟨b, hb, hbase⟩ : ∃ b : MCorner d, mFits q b ∧
      (b = v ∨ (¬ mFits q v ∧ ∀ c, mFits q c → c ≠ b → ¬ mNear v c)) := by
    by_cases hv : mFits q v
    · exact ⟨v, hv, Or.inl rfl⟩
    · by_cases hex : ∃ b, mFits q b ∧ mNear v b
      · obtain ⟨b, hb, hnb⟩ := hex
        refine ⟨b, hb, Or.inr ⟨hv, ?_⟩⟩
        intro c hc hne hnc
        exact hne (mNear_unique_on_face q v c b hv hc hb hnc hnb)
      · obtain ⟨b, hb⟩ := mFits_exists q
        exact ⟨b, hb, Or.inr ⟨hv, fun c hc _ hnc => hex ⟨c, hc, hnc⟩⟩⟩
  obtain ⟨i, j, hij, hfree, horder⟩ :
      ∃ i j : Fin d, i ≠ j ∧ mMoving q = {i, j} ∧
        mWeight q b j ≤ mWeight q b i := by
    obtain ⟨i, j, hij, hfree⟩ := Finset.card_eq_two.mp hdim
    rcases le_total (mWeight q b j) (mWeight q b i) with h | h
    · exact ⟨i, j, hij, hfree, h⟩
    · exact ⟨j, i, Ne.symm hij, hfree.trans (Finset.pair_comm _ _), h⟩
  let u := mFlip b i
  let w := mFlip b j
  let z := mFlip u j
  have hi : i ∈ mMoving q := by simp [hfree]
  have hj : j ∈ mMoving q := by simp [hfree]
  have hu : mFits q u := mFits_flip hb hi
  have hw : mFits q w := mFits_flip hb hj
  have hz : mFits q z := mFits_flip hu hj
  have hzb : z ≠ b := by
    intro h
    have heq := congrFun h j
    cases hbj : b j <;> simp [z, u, mFlip, Ne.symm hij, hbj] at heq
  have hquad : ∀ r ∈ R, mQuad (mWeight q b i) (mWeight q b j)
      (mValue f r b) (mValue f r u) (mValue f r w) (mValue f r z) :=
    fun r hr => mSquare_quad f hc q hq b hb i j hij hfree r (hsub r hr)
  have hstrong : ∀ c, c ≠ v → mFits q c → ¬ mNear v c →
      ∃ r ∈ R, 1 / 2 ≤ mValue f r c := by
    intro c hne hfit hnf
    obtain ⟨r, hr, hm⟩ := hfail c hne hfit
    exact ⟨r, hr, hfar c hnf (he c hfit) r hm⟩
  rcases hbase with hbase | ⟨hv, hbase⟩
  · subst b
    have hnu : mNear v u := ⟨i, rfl⟩
    have hnw : mNear v w := ⟨j, rfl⟩
    have hnz : ¬ mNear v z := mNear_no_triangle (i := j) hnu
    exact mSmall_through_impossible f v u w z S F hS hs hF hbound R hcard
      hinj _ _ horder hquad (P u) (P w) (hnear u hnu) (hnear w hnw)
      (he u hu) (he w hw) (hfail u (mFlip_ne v i) hu)
      (hfail w (mFlip_ne v j) hw) (hstrong z hzb hz hnz)
  · have hne : ∀ c, mFits q c → c ≠ v := by
      intro c hfit heq
      subst c
      exact hv hfit
    have hA : ∃ r ∈ R, 333 / 1000 ≤ mValue f r b := by
      obtain ⟨r, hr, hm⟩ := hfail b (hne b hb) hb
      refine ⟨r, hr, ?_⟩
      by_cases hnb : mNear v b
      · exact (hnear b hnb).miss (he b hb) r hm
      · linarith only [hfar b hnb (he b hb) r hm]
    have hB := hstrong u (hne u hu) hu (hbase u hu (mFlip_ne b i))
    have hC := hstrong w (hne w hw) hw (hbase w hw (mFlip_ne b j))
    have hD := hstrong z (hne z hz) hz (hbase z hz hzb)
    have hl : ∀ r : MRow, ∀ c : MCorner d, -(534 / 1000) ≤ mValue f r c := by
      intro r c
      have hh : -S ≤ mValue f r c := hbound r _ (cornerVec_mem_unitCube c)
      linarith only [hh, hs]
    exact mSmall_avoiding_impossible R hcard
      (fun r => mValue f r b) (fun r => mValue f r u)
      (fun r => mValue f r w) (fun r => mValue f r z)
      _ _ hquad (fun r _ => ⟨hl r b, hl r u, hl r w, hl r z⟩)
      hA hB hC hD

private lemma mSmall_rules (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hS : 0 < S)
    (hs : S ≤ 8 / 15) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ p ∈ unitCube d, -S ≤ mHeight f r p)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hlocal : ∀ u, mNear v u → ∃ T, mSmallNeighbor f v S F u T) :
    ∃ P : MCorner d → Finset MRow, mRules f v S F P := by
  classical
  have hex : ∀ b : MCorner d, ∃ T : Finset MRow,
      (mNear v b → mSmallNeighbor f v S F b T) ∧
      (¬ mNear v b → mExterior f b → T = mOrdinary f b) ∧
      (¬ mNear v b → ¬ mExterior f b → T = ∅) := by
    intro b
    by_cases hn : mNear v b
    · obtain ⟨T, hT⟩ := hlocal b hn
      exact ⟨T, fun _ => hT, fun h => (h hn).elim, fun h => (h hn).elim⟩
    · by_cases he : mExterior f b
      · exact ⟨mOrdinary f b, fun h => (hn h).elim, fun _ _ => rfl,
          fun _ h => (h he).elim⟩
      · exact ⟨∅, fun h => (hn h).elim, fun _ h => (he h).elim, fun _ _ => rfl⟩
  choose P hP using hex
  have hnear : ∀ u, mNear v u → mSmallNeighbor f v S F u (P u) :=
    fun u => (hP u).1
  have hfar : ∀ b, ¬ mNear v b → mExterior f b →
      ∀ r, r ∉ P b → 1 / 2 ≤ mValue f r b := by
    intro b hn he r hm
    rw [(hP b).2.1 hn he, mOrdinary_mem] at hm
    exact le_of_not_gt hm
  refine ⟨P, ?_⟩
  constructor
  · intro b _
    by_cases hn : mNear v b
    · exact (hnear b hn).possible
    · by_cases he : mExterior f b
      · rw [(hP b).2.1 hn he]
        exact mOrdinary_possible f v b he
      · rw [(hP b).2.2 hn he]
        exact mPossible_of_sum f v b ∅ (by simp)
  · intro b _ he r hm
    constructor
    · by_cases hn : mNear v b
      · linarith only [(hnear b hn).miss he r hm]
      · linarith only [hfar b hn he r hm]
    · intro hn
      linarith only [hfar b hn he r hm]
  · exact fun u hu => (hnear u hu).first
  · exact fun _ u hu => (hnear u hu).zero
  · exact fun _ u hu => (hnear u hu).negative
  · exact fun _ u hu => (hnear u hu).pair
  · intro h
    exact (not_lt_of_ge hs h).elim
  · intro R q hcard hinj hq hdim hsub hext _
    exact mSmall_square f v S F P hS hs hF hbound hc hnear hfar
      R q hcard hinj hq hdim hsub hext

private lemma mRow_card (R : Finset MRow)
    (hinj : Set.InjOn Prod.fst (R : Set MRow)) : R.card ≤ 3 := by
  rw [← Finset.card_image_of_injOn hinj]
  exact le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)

private lemma mSum_one_bound (R : Finset MRow) (A : MRow → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (hcard : R.card ≤ 1)
    (h : ∀ r ∈ R, A r ≤ c) :
    ∑ r ∈ R, A r ≤ c := by
  by_cases hn : R.Nonempty
  · obtain ⟨r, hr⟩ := hn
    have he : R = {r} := by
      ext s
      rw [Finset.mem_singleton]
      exact ⟨fun hs => Finset.card_le_one.mp hcard s hs r hr,
        fun hs => hs.symm ▸ hr⟩
    rw [he, Finset.sum_singleton]
    exact h r hr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty]
    exact hc

private lemma mNeighbor_bound (f : MFamily d)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (v u : MCorner d) (hu : mNear v u) (r : MRow) :
    mValue f r u ≤ mValue f r v + 667 / 1000 := by
  obtain ⟨i, rfl⟩ := hu
  linarith only [(abs_le.mp (mEdge_bound f hc r v i)).2]

private def mAntipode (x : MPoint d) : MPoint d :=
  fun i => 1 - x i

private lemma mAntipode_mem (x : MPoint d) (hx : x ∈ unitCube d) :
    mAntipode x ∈ unitCube d := by
  intro i
  change 1 - x i ∈ Set.Icc (0 : ℝ) 1
  constructor <;> linarith [(hx i).1, (hx i).2]

private lemma mAntipode_sum (A : MHeight d) (x y : MPoint d) :
    A x + A (mAntipode x) = A y + A (mAntipode y) := by
  have he : x - y = mAntipode y - mAntipode x := by
    funext i
    change x i - y i = (1 - y i) - (1 - x i)
    ring
  have h := mAffine_diff A x y
  rw [he, mAffine_diff] at h
  linarith

private lemma mHeight_attains_one (f : MFamily d)
    (hn : IsNormalizedSlabCube f) (r : MRow) :
    ∃ x ∈ slabCubeBody f, mHeight f r x = 1 := by
  rcases r with ⟨i, s⟩
  cases s
  · exact (hn.2.2.2 i).2
  · obtain ⟨x, hx, he⟩ := (hn.2.2.2 i).1
    exact ⟨x, hx, by rw [mHeight_true, he, sub_zero]⟩

private lemma mAntipode_lower (f : MFamily d)
    (hn : IsNormalizedSlabCube f) (S : ℝ)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (v : MCorner d) (r : MRow) :
    1 - S - mValue f r v ≤ mHeight f r (mAntipode (cornerVec v)) := by
  obtain ⟨x, hx, he⟩ := mHeight_attains_one f hn r
  have h := mAntipode_sum (mHeight f r) (cornerVec v) x
  have hl := hbound r _ (mAntipode_mem x hx.1)
  unfold mValue
  linarith

private lemma mOutside_numeric {S a b c l m n : ℝ}
    (hS : 0 < S) (ha : a ≤ 667 / 1000 - S)
    (hb : b ≤ 667 / 1000) (hc : c ≤ 0)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hn : 0 ≤ n) (hn' : n ≤ 1)
    (hsum : 1 ≤ n * c + (m * b + l * a))
    (hout : n * (-S) + (m * (1 - S) + l * 1) ≤
      n * c + (m * b + l * a)) : False := by
  have hnc := mul_nonpos_of_nonneg_of_nonpos hn hc
  have hma := mul_le_mul_of_nonneg_left ha hl
  have hmb := mul_le_mul_of_nonneg_left hb hm
  have hla : 333 / 1000 ≤ l * a := by
    linarith only [hsum, hnc, hmb, hm']
  have hla' : 0 < a := by
    by_contra h
    linarith only [hla, mul_nonpos_of_nonneg_of_nonpos hl (le_of_not_gt h)]
  have hs : S ≤ 334 / 1000 := by
    linarith only [hla, ha, mul_le_of_le_one_left hla'.le hl']
  have hns := mul_le_mul_of_nonneg_right hn' hS.le
  have hle : l * (333 / 1000 + S) + m * (333 / 1000 - S) ≤ S := by
    linarith only [hout, hnc, hma, hmb, hns]
  by_cases h : S ≤ 1 / 4
  · have hl₀ : 49 / 100 ≤ l := by
      linarith only [hla, hma, mul_nonneg hl hS.le]
    have h₁ := mul_le_mul_of_nonneg_right hl₀
      (show 0 ≤ 333 / 1000 + S by linarith)
    have h₂ := mul_nonneg hm (show 0 ≤ 333 / 1000 - S by linarith)
    linarith only [hle, h₁, h₂, h]
  · have hl₀ : 79 / 100 ≤ l := by
      have ht := mul_le_mul_of_nonneg_left (le_of_not_ge h) hl
      linarith only [hla, hma, ht]
    have h₁ := mul_le_mul_of_nonneg_right hl₀
      (show 0 ≤ 333 / 1000 + S by linarith)
    have h₂ := mul_le_mul_of_nonneg_left
      (show -(1 / 1000) ≤ 333 / 1000 - S by linarith) hm
    linarith only [hle, h₁, h₂, hm', hs]

private lemma mOutside_loss (f : MFamily d) (hn : IsNormalizedSlabCube f)
    (v u : MCorner d) (S : ℝ) (F g k : MRow)
    (hS : 0 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (ha : mValue f F u ≤ 667 / 1000 - S)
    (hb : mValue f g u ≤ 667 / 1000) (hc : mValue f k u ≤ 0)
    (lam : MRow → ℝ)
    (hl : 0 ≤ lam F) (hl' : lam F ≤ 1)
    (hm : 0 ≤ lam g) (hm' : lam g ≤ 1)
    (hk : 0 ≤ lam k) (hk' : lam k ≤ 1)
    (hsum : 1 ≤ lam k * mValue f k u +
      (lam g * mValue f g u + lam F * mValue f F u))
    (hmax : ∀ x ∈ unitCube d,
      lam k * mHeight f k x + (lam g * mHeight f g x + lam F * mHeight f F x) ≤
      lam k * mValue f k u + (lam g * mValue f g u + lam F * mValue f F u)) :
    0 < mValue f g v := by
  by_contra h
  let y := mAntipode (cornerVec v)
  have hy : y ∈ unitCube d := mAntipode_mem _ (cornerVec_mem_unitCube v)
  have hfy : 1 ≤ mHeight f F y := by
    have hh := mAntipode_lower f hn S hbound v F
    change 1 - S - mValue f F v ≤ mHeight f F y at hh
    linarith only [hh, hF]
  have hgy : 1 - S ≤ mHeight f g y := by
    have hh := mAntipode_lower f hn S hbound v g
    change 1 - S - mValue f g v ≤ mHeight f g y at hh
    linarith only [hh, h]
  apply mOutside_numeric hS ha hb hc hl hl' hm hm' hk hk' hsum
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hbound k y hy) hk)
    (add_le_add (mul_le_mul_of_nonneg_left hgy hm)
      (mul_le_mul_of_nonneg_left hfy hl))) (hmax y hy)

private def mSmallWant (S a b : ℝ) : Prop :=
  a ≤ 0 ∨ b < 333 / 1000 ∨
    (a < 713 / 1000 ∧ b < 1 / 2) ∨
    (38 / 100 < S ∧ a ≤ 282 / 1000 ∧ b ≤ 667 / 1000)

private lemma mSmallWant_cap {S a b : ℝ} (h : mSmallWant S a b)
    (he : b ≤ a + 667 / 1000) : b ≤ 667 / 1000 := by
  rcases h with h | h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> linarith

private lemma mSmallWant_unique {S a b c e : ℝ}
    (h : mSmallWant S a b) (h' : mSmallWant S c e)
    (ha : a + c = 1) (hb : b + e = 1)
    (hu : b ≤ 667 / 1000) (hu' : e ≤ 667 / 1000) : False := by
  rcases h with h | h | ⟨h, h₁⟩ | ⟨_, h, h₁⟩ <;>
    rcases h' with h' | h' | ⟨h', h₂⟩ | ⟨_, h', h₂⟩ <;> linarith

private def mSmallLoss (f : MFamily d) (v u : MCorner d)
    (S : ℝ) (F g : MRow) : Prop :=
  (0 < mValue f g v ∧ 333 / 1000 + S ≤ mValue f g u ∧ S ≤ 167 / 1000) ∨
  (mValue f F u ≤ 0 ∧ 1 / 2 ≤ mValue f g u ∧
    (∀ r : MRow, r.1 ≠ F.1 → 333 / 1000 ≤ mValue f r u) ∧
    (mValue f g v ≤ 0 → ∀ r : MRow, r.1 ≠ F.1 → r.1 ≠ g.1 →
      0 ≤ mValue f r v))

private lemma mSmall_finish (f : MFamily d) (v u : MCorner d)
    (S : ℝ) (F : MRow) (hS : 0 < S) (hF : mValue f F v = -S)
    (T : Finset MRow) (hposs : mPossible f v u T) (hfirst : F ∈ T)
    (hloss : ∀ g, mSmallWant S (mValue f g v) (mValue f g u) →
      g ∉ T → mSmallLoss f v u S F g) :
    mSmallNeighbor f v S F u T := by
  constructor
  · exact hposs
  · exact hfirst
  · intro r hr hr' g hg
    by_contra hm
    rcases hloss g (Or.inl hg) hm with ⟨h, _⟩ | ⟨_, _, hu, _⟩
    · linarith
    · have hne : r.1 ≠ F.1 := by
        intro he
        by_cases heq : r = F
        · subst r
          linarith
        · linarith [mValue_opposite f v r F he heq]
      linarith [hu r hne]
  · intro g hg hcase
    by_contra hm
    rcases hloss g (Or.inl hg.le) hm with ⟨h, _⟩ | ⟨hf, hgu, hu, _⟩
    · linarith
    · rcases hcase with h | h | ⟨r, hr, h⟩
      · linarith
      · linarith
      · linarith [hu r hr]
  · intro g h _ hh hgh hg' hh'
    by_contra hm
    rcases hloss g (Or.inl hg'.le) hm with ⟨h₁, _⟩ | ⟨_, _, _, h₁⟩
    · linarith
    · exact (not_lt_of_ge (h₁ hg'.le h hh (Ne.symm hgh))) hh'
  · intro _ g hm
    by_contra h
    have hw : mSmallWant S (mValue f g v) (mValue f g u) :=
      Or.inr (Or.inl (lt_of_not_ge h))
    rcases hloss g hw hm with ⟨_, h₁, _⟩ | ⟨_, h₁, _⟩ <;> linarith
  · intro _ g hm hgu
    by_cases hv : 713 / 1000 ≤ mValue f g v
    · exact Or.inl hv
    have hw : mSmallWant S (mValue f g v) (mValue f g u) :=
      Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge hv, hgu⟩))
    rcases hloss g hw hm with ⟨_, h₁, _⟩ | ⟨_, h₁, _⟩
    · exact Or.inr h₁
    · linarith
  · intro _ g hm hg h hh hgh
    rcases hloss g (Or.inl hg) hm with ⟨h₁, _⟩ | ⟨_, _, hu, hv⟩
    · linarith
    · exact ⟨hv hg h hh hgh, hu h hh⟩
  · intro _ g hm hs hg hgu h hh _
    have hw : mSmallWant S (mValue f g v) (mValue f g u) :=
      Or.inr (Or.inr (Or.inr ⟨hs, hg, hgu⟩))
    rcases hloss g hw hm with ⟨_, _, h₁⟩ | ⟨_, _, hu, _⟩
    · linarith
    · linarith [hu h hh]

private lemma mSmall_interior_neighbor (f : MFamily d) (v u : MCorner d)
    (S : ℝ) (F : MRow) (hS : 0 < S) (hF : mValue f F v = -S)
    (hu : mNear v u) (he : ¬ mExterior f u) :
    ∃ T, mSmallNeighbor f v S F u T := by
  classical
  let T := Finset.univ.filter fun g : MRow => mValue f g v < 0
  have hmem : ∀ g, g ∈ T ↔ mValue f g v < 0 := by
    intro g
    simp [T]
  refine ⟨T, ?_⟩
  constructor
  · exact mPossible_of_negative f v u T hu (fun g hg => (hmem g).mp hg)
  · exact (hmem F).mpr (by linarith)
  · intro r _ hr
    exact (he ⟨r, hr⟩).elim
  · exact fun g hg _ => (hmem g).mpr hg
  · exact fun g _ _ _ _ hg _ => (hmem g).mpr hg
  · exact fun h => (he h).elim
  · exact fun h => (he h).elim
  · exact fun h => (he h).elim
  · exact fun h => (he h).elim

private lemma mSmall_order_pair (f : MFamily d) (u : MCorner d)
    (F : MRow) (D : Finset MRow) (hD : D.card = 2) :
    ∃ g h : MRow, g ≠ h ∧ D = {g, h} ∧ g ≠ F ∧
      (h = F ∨ mValue f h u ≤ mValue f g u) := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hD
  by_cases ha : a = F
  · subst a
    exact ⟨b, F, Ne.symm hab, he.trans (Finset.pair_comm _ _),
      Ne.symm hab, Or.inl rfl⟩
  by_cases hb : b = F
  · exact ⟨a, b, hab, he, ha, Or.inl hb⟩
  rcases le_total (mValue f b u) (mValue f a u) with h | h
  · exact ⟨a, b, hab, he, ha, Or.inr h⟩
  · exact ⟨b, a, Ne.symm hab, he.trans (Finset.pair_comm _ _), hb, Or.inr h⟩

private lemma mSmall_discard_loss (f : MFamily d)
    (hn : IsNormalizedSlabCube f) (v u : MCorner d) (S : ℝ)
    (F k g h : MRow) (hS : 0 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hu : mNear v u) (hk : mValue f k u ≤ 0)
    (hg : mValue f g u ≤ 667 / 1000)
    (hh : mValue f h u ≤ 667 / 1000)
    (hwant : mSmallWant S (mValue f g v) (mValue f g u))
    (hall : ∀ r, mSmallWant S (mValue f r v) (mValue f r u) →
      r = k ∨ r = g ∨ r = h)
    (hgF : g ≠ F) (horder : h = F ∨ mValue f h u ≤ mValue f g u)
    (lam : MRow → ℝ)
    (hlk : 0 ≤ lam k) (huk : lam k ≤ 1)
    (hlg : 0 ≤ lam g) (hug : lam g ≤ 1)
    (hlh : 0 ≤ lam h) (huh : lam h ≤ 1)
    (hsum : 1 ≤ lam k * mValue f k u +
      (lam g * mValue f g u + lam h * mValue f h u))
    (hzero : 0 ≤ lam k * mValue f k v +
      (lam g * mValue f g v + lam h * mValue f h v))
    (hmax : ∀ x ∈ unitCube d,
      lam k * mHeight f k x + (lam g * mHeight f g x + lam h * mHeight f h x) ≤
      lam k * mValue f k u + (lam g * mValue f g u + lam h * mValue f h u)) :
    mSmallLoss f v u S F g := by
  have hnk := mul_nonpos_of_nonneg_of_nonpos hlk hk
  have hgu := mul_le_mul_of_nonneg_left hg hlg
  have hhu := mul_le_mul_of_nonneg_left hh hlh
  have hgp : 333 / 1000 ≤ lam g * mValue f g u := by
    linarith only [hsum, hnk, hhu, huh]
  have hhp : 333 / 1000 ≤ lam h * mValue f h u := by
    linarith only [hsum, hnk, hgu, hug]
  have hg₀ : 0 < mValue f g u := by
    by_contra hn'
    linarith only [hgp, mul_nonpos_of_nonneg_of_nonpos hlg (le_of_not_gt hn')]
  have hh₀ : 0 < mValue f h u := by
    by_contra hn'
    linarith only [hhp, mul_nonpos_of_nonneg_of_nonpos hlh (le_of_not_gt hn')]
  have hgle := mul_le_of_le_one_left hg₀.le hug
  have hhle := mul_le_of_le_one_left hh₀.le huh
  have hpair : 1 ≤ mValue f g u + mValue f h u := by
    linarith only [hsum, hnk, hgle, hhle]
  by_cases he : h = F
  · subst h
    have hfu : mValue f F u ≤ 667 / 1000 - S := by
      linarith only [mNeighbor_bound f hc v u hu F, hF]
    have hgv := mOutside_loss f hn v u S F g k hS hF hbound hfu hg hk lam
      hlh huh hlg hug hlk huk hsum hmax
    have hgl : 333 / 1000 + S ≤ mValue f g u := by
      linarith only [hpair, hfu]
    have hs : S ≤ 334 / 1000 := by linarith only [hgl, hg]
    left
    refine ⟨hgv, hgl, ?_⟩
    rcases hwant with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  · have hfk : F = k := by
      rcases hall F (Or.inl (by linarith only [hF, hS])) with heq | heq | heq
      · exact heq
      · exact (hgF heq.symm).elim
      · exact (he heq.symm).elim
    subst k
    have hbig := horder.resolve_left he
    right
    refine ⟨hk, by linarith only [hpair, hbig], ?_, ?_⟩
    · intro r hr
      by_contra hn'
      have hw : mSmallWant S (mValue f r v) (mValue f r u) :=
        Or.inr (Or.inl (lt_of_not_ge hn'))
      rcases hall r hw with heq | heq | heq
      · exact hr (congrArg Prod.fst heq)
      · subst r
        linarith only [hgp, hgle, hn']
      · subst r
        linarith only [hhp, hhle, hn']
    · intro hgv r hrF hrg
      by_contra hn'
      have hrv := lt_of_not_ge hn'
      have hrh : r = h := by
        rcases hall r (Or.inl hrv.le) with heq | heq | heq
        · exact (hrF (congrArg Prod.fst heq)).elim
        · exact (hrg (congrArg Prod.fst heq)).elim
        · exact heq
      subst r
      have hlhp : 0 < lam h := by
        apply lt_of_le_of_ne hlh
        intro heq
        rw [← heq, zero_mul] at hhp
        norm_num at hhp
      have h₁ := mul_nonpos_of_nonneg_of_nonpos hlk
        (show mValue f F v ≤ 0 by linarith only [hF, hS])
      have h₂ := mul_nonpos_of_nonneg_of_nonpos hlg hgv
      have h₃ := mul_neg_of_pos_of_neg hlhp hrv
      linarith only [hzero, h₁, h₂, h₃]

private lemma mSmall_exterior_neighbor (f : MFamily d)
    (hn : IsNormalizedSlabCube f) (v u : MCorner d) (S : ℝ)
    (F : MRow) (hS : 0 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hu : mNear v u) (he : mExterior f u) :
    ∃ T, mSmallNeighbor f v S F u T := by
  classical
  let R := Finset.univ.filter fun r : MRow =>
    mSmallWant S (mValue f r v) (mValue f r u)
  have hmem : ∀ r, r ∈ R ↔ mSmallWant S (mValue f r v) (mValue f r u) := by
    intro r
    simp [R]
  have hfirst : F ∈ R := (hmem F).mpr (Or.inl (by linarith))
  have hcap : ∀ r ∈ R, mValue f r u ≤ 667 / 1000 :=
    fun r hr => mSmallWant_cap ((hmem r).mp hr) (mNeighbor_bound f hc v u hu r)
  have hinj : Set.InjOn Prod.fst (R : Set MRow) := by
    intro r hr s hs hrs
    by_contra hne
    exact mSmallWant_unique ((hmem r).mp hr) ((hmem s).mp hs)
      (mValue_opposite f v r s hrs hne) (mValue_opposite f u r s hrs hne)
      (hcap r hr) (hcap s hs)
  obtain ⟨k, hk⟩ := he
  have hkR : k ∈ R := (hmem k).mpr (Or.inr (Or.inl (by linarith)))
  by_contra hnone
  apply hnone
  refine ⟨R, mSmall_finish f v u S F hS hF R ?_ hfirst
    (fun g hw hm => (hm ((hmem g).mpr hw)).elim)⟩
  intro lam hl _ hle hmax hzero
  by_contra hnot
  have hsum := le_of_not_gt hnot
  let D := R.erase k
  have hcard : D.card ≤ 2 := by
    have hr := mRow_card R hinj
    dsimp [D]
    rw [Finset.card_erase_of_mem hkR]
    omega
  have hD : D.card = 2 := by
    by_contra hne
    have hd : D.card ≤ 1 := by omega
    have hb : (∑ r ∈ D, lam r * mValue f r u) ≤ 667 / 1000 := by
      apply mSum_one_bound D _ _ (by norm_num) hd
      intro r hr
      have hr' : r ∈ R := (Finset.mem_erase.mp hr).2
      have hm := mul_le_mul_of_nonneg_left (hcap r hr') (hl r hr')
      linarith only [hm, hle r hr']
    rw [← Finset.add_sum_erase R (fun r => lam r * mValue f r u) hkR] at hsum
    change 1 ≤ lam k * mValue f k u + ∑ r ∈ D, lam r * mValue f r u at hsum
    linarith only [hsum, hb, mul_nonpos_of_nonneg_of_nonpos (hl k hkR) hk]
  obtain ⟨g, h, hgh, heq, hgF, horder⟩ := mSmall_order_pair f u F D hD
  have hgD : g ∈ D := by simp [heq]
  have hhD : h ∈ D := by simp [heq]
  have hgR : g ∈ R := (Finset.mem_erase.mp hgD).2
  have hhR : h ∈ R := (Finset.mem_erase.mp hhD).2
  have hsplit : ∀ A : MRow → ℝ, (∑ r ∈ R, A r) = A k + (A g + A h) := by
    intro A
    rw [← Finset.add_sum_erase R A hkR]
    change A k + ∑ r ∈ D, A r = _
    rw [heq, Finset.sum_insert (by simp [hgh]), Finset.sum_singleton]
  have hall : ∀ r, mSmallWant S (mValue f r v) (mValue f r u) →
      r = k ∨ r = g ∨ r = h := by
    intro r hr
    by_cases he : r = k
    · exact Or.inl he
    · have hd : r ∈ D := Finset.mem_erase.mpr ⟨he, (hmem r).mpr hr⟩
      right
      simpa [heq] using hd
  have hzero' := hzero hu
  rw [hsplit] at hsum hzero'
  have hmax' : ∀ x ∈ unitCube d,
      lam k * mHeight f k x + (lam g * mHeight f g x + lam h * mHeight f h x) ≤
      lam k * mValue f k u + (lam g * mValue f g u + lam h * mValue f h u) := by
    intro x hx
    have hm := hmax x hx
    rw [hsplit, hsplit] at hm
    exact hm
  have hloss := mSmall_discard_loss f hn v u S F k g h hS hF hbound hc hu hk
    (hcap g hgR) (hcap h hhR) ((hmem g).mp hgR) hall hgF horder lam
    (hl k hkR) (hle k hkR) (hl g hgR) (hle g hgR) (hl h hhR) (hle h hhR)
    hsum hzero' hmax'
  have hposs : mPossible f v u (R.erase g) := by
    apply mPossible_of_sum
    let A := fun r : MRow => max (0 : ℝ) (mValue f r u)
    have h₁ := hsplit A
    have h₂ := Finset.add_sum_erase R A hgR
    have hk₀ : A k = 0 := max_eq_left hk
    have hh₀ : A h ≤ 667 / 1000 := max_le (by norm_num) (hcap h hhR)
    change (∑ r ∈ R.erase g, A r) < 1
    linarith only [h₁, h₂, hk₀, hh₀]
  apply hnone
  refine ⟨R.erase g, mSmall_finish f v u S F hS hF _ hposs
    (Finset.mem_erase.mpr ⟨Ne.symm hgF, hfirst⟩) ?_⟩
  intro r hr hm
  have he : r = g := by
    by_contra hne
    exact hm (Finset.mem_erase.mpr ⟨hne, (hmem r).mpr hr⟩)
  subst r
  exact hloss

private lemma mSmall_neighbor_exists (f : MFamily d)
    (hn : IsNormalizedSlabCube f) (v : MCorner d) (S : ℝ)
    (F : MRow) (hS : 0 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (u : MCorner d) (hu : mNear v u) :
    ∃ T, mSmallNeighbor f v S F u T := by
  by_cases he : mExterior f u
  · exact mSmall_exterior_neighbor f hn v u S F hS hF hbound hc hu he
  · exact mSmall_interior_neighbor f v u S F hS hF hu he

private def mBand (f : MFamily d) (b : MCorner d) (i : Fin 3) (z : ℝ) : Prop :=
  499 / 1000 ≤ z ∧ z ≤ 501 / 1000 ∧
    ∀ s : MRow, s.1 ≠ i →
      (mValue f s b < z ∧ mValue f s b < 1 - z) ∨
      (z < mValue f s b ∧ 1 - z < mValue f s b)

open scoped Classical in
private def mLevel (f : MFamily d) (b : MCorner d)
    (t : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if mBand f b i (t i) then t i else 1 / 2

private def mCut (f : MFamily d) (b : MCorner d)
    (t : Fin 3 → ℝ) (r : MRow) : ℝ :=
  if r.2 then 1 - mLevel f b t r.1 else mLevel f b t r.1

private lemma mCut_bounds (f : MFamily d) (b : MCorner d)
    (t : Fin 3 → ℝ) (r : MRow) :
    499 / 1000 ≤ mCut f b t r ∧ mCut f b t r ≤ 501 / 1000 := by
  have hl : 499 / 1000 ≤ mLevel f b t r.1 ∧
      mLevel f b t r.1 ≤ 501 / 1000 := by
    unfold mLevel
    split
    · rename_i h
      exact ⟨h.1, h.2.1⟩
    · constructor <;> norm_num
  unfold mCut
  split
  · constructor <;> linarith [hl.1, hl.2]
  · exact hl

private lemma mCut_opposite (f : MFamily d) (b : MCorner d)
    (t : Fin 3 → ℝ) (r s : MRow) (he : r.1 = s.1) (hne : r ≠ s) :
    mCut f b t r + mCut f b t s = 1 := by
  rcases r with ⟨i, a⟩
  rcases s with ⟨j, c⟩
  change i = j at he
  subst j
  cases a <;> cases c
  · exact (hne rfl).elim
  · simp [mCut]
  · simp [mCut]
  · exact (hne rfl).elim

private lemma mCut_order (f : MFamily d) (b : MCorner d)
    (t : Fin 3 → ℝ) (r s : MRow) (hne : s.1 ≠ r.1)
    (hr : mValue f r b < mCut f b t r)
    (ha : 1 / 2 ≤ mValue f r b)
    (hsum : 1 ≤ mValue f r b + mValue f s b) :
    mValue f r b < mValue f s b := by
  have hband : mBand f b r.1 (t r.1) := by
    by_contra hn
    have he : mLevel f b t r.1 = 1 / 2 := if_neg hn
    unfold mCut at hr
    rw [he] at hr
    split at hr <;> linarith
  have he : mLevel f b t r.1 = t r.1 := if_pos hband
  unfold mCut at hr
  rw [he] at hr
  rcases hband.2.2 s hne with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    split at hr <;> linarith

private lemma mCut_pair (f : MFamily d) (b : MCorner d)
    (t : Fin 3 → ℝ) (r s : MRow) (hne : r.1 ≠ s.1)
    (hr : mValue f r b < mCut f b t r)
    (hs : mValue f s b < mCut f b t s) :
    mValue f r b + mValue f s b < 1 := by
  by_contra hn
  have hsum := le_of_not_gt hn
  have hsum' : 1 ≤ mValue f s b + mValue f r b := by linarith
  by_cases ha : 1 / 2 ≤ mValue f r b
  · have h₁ := mCut_order f b t r s (Ne.symm hne) hr ha hsum
    have h₂ := mCut_order f b t s r hne hs (by linarith) hsum'
    linarith
  · have h₁ := mCut_order f b t s r hne hs (by linarith) hsum'
    linarith

private def mTrigger (f : MFamily d) (v b : MCorner d) (F : MRow) : Prop :=
  mNear v b ∧ ∃ h : MRow, h.1 ≠ F.1 ∧ mValue f h b < -17 / 100

private def mForce (f : MFamily d) (v b : MCorner d) (r : MRow) : Prop :=
  mValue f r v ≤ 3 / 50 ∨
    (mValue f r v ≤ 282 / 1000 ∧ mValue f r b ≤ 667 / 1000)

private def mChosen (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) (r : MRow) : Prop :=
  (mTrigger f v b F ∧ mForce f v b r) ∨
    (mValue f r b < mCut f b t r ∧
      ∀ s : MRow, s.1 = r.1 → s ≠ r → mTrigger f v b F → ¬ mForce f v b s)

private lemma mForce_v (f : MFamily d) (v b : MCorner d) (r : MRow)
    (h : mForce f v b r) : mValue f r v ≤ 282 / 1000 := by
  rcases h with h | ⟨h, _⟩ <;> linarith

private lemma mForce_cap (f : MFamily d) (v b : MCorner d) (r : MRow)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hn : mNear v b) (h : mForce f v b r) :
    mValue f r b ≤ 727 / 1000 := by
  rcases h with h | ⟨_, h⟩ <;>
    linarith [mNeighbor_bound f hc v b hn r]

private lemma mChosen_inj (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) (r s : MRow)
    (hr : mChosen f v b F t r) (hs : mChosen f v b F t s)
    (he : r.1 = s.1) : r = s := by
  by_contra hne
  rcases hr with ⟨htr, hfr⟩ | ⟨hr, hnr⟩ <;>
    rcases hs with ⟨hts, hfs⟩ | ⟨hs, hns⟩
  · linarith only [mForce_v f v b r hfr, mForce_v f v b s hfs,
      mValue_opposite f v r s he hne]
  · exact hns r he hne htr hfr
  · exact hnr s he.symm (Ne.symm hne) hts hfs
  · linarith only [hr, hs, mValue_opposite f b r s he hne,
      mCut_opposite f b t r s he hne]

private lemma mChosen_miss (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) (r : MRow)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hm : ¬ mChosen f v b F t r) :
    499 / 1000 ≤ mValue f r b ∨
      (mTrigger f v b F ∧ 718 / 1000 ≤ mValue f r v ∧
        273 / 1000 ≤ mValue f r b) := by
  by_cases h : mValue f r b < mCut f b t r
  · right
    obtain ⟨s, he, hne, ht, hs⟩ :
        ∃ s : MRow, s.1 = r.1 ∧ s ≠ r ∧ mTrigger f v b F ∧ mForce f v b s := by
      by_contra hn
      apply hm
      exact Or.inr ⟨h, fun s he hne ht hs => hn ⟨s, he, hne, ht, hs⟩⟩
    refine ⟨ht, ?_, ?_⟩
    · linarith only [mForce_v f v b s hs, mValue_opposite f v s r he hne]
    · linarith only [mForce_cap f v b s hc ht.1 hs, mValue_opposite f b s r he hne]
  · exact Or.inl ((mCut_bounds f b t r).1.trans (le_of_not_gt h))

private lemma mChosen_cap (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) (r : MRow)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hr : mChosen f v b F t r) : mValue f r b ≤ 727 / 1000 := by
  rcases hr with ⟨ht, h⟩ | ⟨h, _⟩
  · exact mForce_cap f v b r hc ht.1 h
  · linarith only [h, (mCut_bounds f b t r).2]

private lemma mChosen_low (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) (r : MRow)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hr : mValue f r b < 273 / 1000) :
    mChosen f v b F t r := by
  by_contra hm
  rcases mChosen_miss f v b F t r hc hm with h | ⟨_, _, h⟩ <;> linarith

private lemma mLarge_first_bound (f : MFamily d) (v u : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hu : mNear v u) : mValue f F u ≤ 134 / 1000 := by
  linarith only [mNeighbor_bound f hc v u hu F, hF, hs]

private lemma mPositive_pair_sum {a b : ℝ}
    (ha : a ≤ 727 / 1000) (hb : b ≤ 727 / 1000) (hab : a + b < 1) :
    max 0 a + max 0 b < 1 := by
  rcases max_choice (0 : ℝ) a with h | h <;>
    rcases max_choice (0 : ℝ) b with h' | h' <;>
    rw [h, h'] <;> linarith

private lemma mChosen_possible (f : MFamily d) (v b : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (t : Fin 3 → ℝ) (he : mExterior f b)
    (R : Finset MRow) (hmem : ∀ r, r ∈ R ↔ mChosen f v b F t r) :
    mPossible f v b R := by
  classical
  have hinj : Set.InjOn Prod.fst (R : Set MRow) := by
    intro r hr s hs' heq
    exact mChosen_inj f v b F t r s ((hmem r).mp hr) ((hmem s).mp hs') heq
  have hcap : ∀ r ∈ R, mValue f r b ≤ 727 / 1000 :=
    fun r hr => mChosen_cap f v b F t r hc ((hmem r).mp hr)
  obtain ⟨k, hk, hkt⟩ : ∃ k : MRow, mValue f k b ≤ 0 ∧
      (mTrigger f v b F → k.1 ≠ F.1) := by
    by_cases ht : mTrigger f v b F
    · obtain ⟨k, hk, hk'⟩ := ht.2
      exact ⟨k, by linarith, fun _ => hk⟩
    · obtain ⟨k, hk⟩ := he
      exact ⟨k, hk, fun h => (ht h).elim⟩
  have hkR : k ∈ R :=
    (hmem k).mpr (mChosen_low f v b F t k hc (by linarith))
  let D := R.erase k
  have hD : D.card ≤ 2 := by
    have h := mRow_card R hinj
    dsimp [D]
    rw [Finset.card_erase_of_mem hkR]
    omega
  apply mPossible_of_sum
  rw [← Finset.add_sum_erase R (fun r => max (0 : ℝ) (mValue f r b)) hkR,
    max_eq_left hk, zero_add]
  change (∑ r ∈ D, max (0 : ℝ) (mValue f r b)) < 1
  by_cases hd : D.card = 2
  · obtain ⟨r, s, hrs, heq⟩ := Finset.card_eq_two.mp hd
    have hr : r ∈ R := (Finset.mem_erase.mp
      (show r ∈ D by simp [heq])).2
    have hs' : s ∈ R := (Finset.mem_erase.mp
      (show s ∈ D by simp [heq])).2
    rw [heq, Finset.sum_insert (by simp [hrs]), Finset.sum_singleton]
    apply mPositive_pair_sum (hcap r hr) (hcap s hs')
    by_cases ht : mTrigger f v b F
    · have hfu := mLarge_first_bound f v b S F hs hF hc ht.1
      have hfR : F ∈ R :=
        (hmem F).mpr (mChosen_low f v b F t F hc (by linarith))
      have hfk : F ≠ k := fun h => hkt ht (congrArg Prod.fst h.symm)
      have hfD : F ∈ D := Finset.mem_erase.mpr ⟨hfk, hfR⟩
      have hf : F = r ∨ F = s := by simpa [heq] using hfD
      rcases hf with hf | hf
      · rw [hf] at hfu
        linarith only [hfu, hcap s hs']
      · rw [hf] at hfu
        linarith only [hfu, hcap r hr]
    · have hr' : mValue f r b < mCut f b t r := by
        rcases (hmem r).mp hr with ⟨h, _⟩ | ⟨h, _⟩
        · exact (ht h).elim
        · exact h
      have hs'' : mValue f s b < mCut f b t s := by
        rcases (hmem s).mp hs' with ⟨h, _⟩ | ⟨h, _⟩
        · exact (ht h).elim
        · exact h
      exact mCut_pair f b t r s (fun h => hrs (hinj hr hs' h)) hr' hs''
  · have h₁ : D.card ≤ 1 := by omega
    apply lt_of_le_of_lt _ (show (727 / 1000 : ℝ) < 1 by norm_num)
    apply mSum_one_bound D _ _ (by norm_num) h₁
    intro r hr
    exact max_le (by norm_num) (hcap r (Finset.mem_erase.mp hr).2)

open scoped Classical in
private def mLargeList (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) : Finset MRow :=
  if mExterior f b then
    Finset.univ.filter (mChosen f v b F t)
  else if mNear v b then
    Finset.univ.filter fun r : MRow =>
      mValue f r v ≤ 3 / 50 ∧ mValue f r b < 329 / 1000
  else ∅

private lemma mLargeList_ext (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) (he : mExterior f b) (r : MRow) :
    r ∈ mLargeList f v b F t ↔ mChosen f v b F t r := by
  classical
  simp [mLargeList, he]

private lemma mLargeList_int (f : MFamily d) (v b : MCorner d) (F : MRow)
    (t : Fin 3 → ℝ) (he : ¬ mExterior f b) (hn : mNear v b) (r : MRow) :
    r ∈ mLargeList f v b F t ↔
      mValue f r v ≤ 3 / 50 ∧ mValue f r b < 329 / 1000 := by
  classical
  simp [mLargeList, he, hn]

private lemma mLargeList_possible (f : MFamily d) (v b : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (t : Fin 3 → ℝ) : mPossible f v b (mLargeList f v b F t) := by
  classical
  by_cases he : mExterior f b
  · exact mChosen_possible f v b S F hs hF hc t he _
      (mLargeList_ext f v b F t he)
  by_cases hn : mNear v b
  · let R := mLargeList f v b F t
    have hmem : ∀ r, r ∈ R ↔
        mValue f r v ≤ 3 / 50 ∧ mValue f r b < 329 / 1000 :=
      mLargeList_int f v b F t he hn
    have hinj : Set.InjOn Prod.fst (R : Set MRow) := by
      intro r hr s hs' heq
      by_contra hne
      linarith only [((hmem r).mp hr).1, ((hmem s).mp hs').1,
        mValue_opposite f v r s heq hne]
    have hcard : (R.card : ℝ) ≤ 3 := by exact_mod_cast mRow_card R hinj
    apply mPossible_of_sum
    change (∑ r ∈ R, max (0 : ℝ) (mValue f r b)) < 1
    calc
      _ ≤ ∑ _r ∈ R, (329 / 1000 : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        exact max_le (by norm_num) ((hmem r).mp hr).2.le
      _ = (R.card : ℝ) * (329 / 1000) := by simp
      _ < 1 := by linarith
  · have hempty : mLargeList f v b F t = ∅ := by simp [mLargeList, he, hn]
    rw [hempty]
    exact mPossible_of_sum f v b ∅ (by simp)

private lemma mLargeList_miss (f : MFamily d) (v u : MCorner d) (F : MRow)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (t : Fin 3 → ℝ) (hu : mNear v u)
    (g : MRow) (hg : mValue f g v ≤ 3 / 50)
    (hm : g ∉ mLargeList f v u F t) :
    329 / 1000 ≤ mValue f g u ∧
      (mExterior f u → 499 / 1000 ≤ mValue f g u) ∧
      (∀ h : MRow, h.1 ≠ F.1 → -17 / 100 ≤ mValue f h u) ∧
      (∀ h : MRow, h.1 ≠ F.1 →
        329 / 1000 ≤ mValue f g u + mValue f h u) := by
  by_cases he : mExterior f u
  · have hmiss : ¬ mChosen f v u F t g :=
      fun h => hm ((mLargeList_ext f v u F t he g).mpr h)
    have hgu : 499 / 1000 ≤ mValue f g u := by
      rcases mChosen_miss f v u F t g hc hmiss with h | ⟨_, h, _⟩
      · exact h
      · linarith
    have hl : ∀ h : MRow, h.1 ≠ F.1 → -17 / 100 ≤ mValue f h u := by
      intro h hh
      by_contra hn
      exact hmiss (Or.inl ⟨⟨hu, h, hh, lt_of_not_ge hn⟩, Or.inl hg⟩)
    refine ⟨by linarith, fun _ => hgu, hl, ?_⟩
    intro h hh
    linarith [hl h hh]
  · have hgu : 329 / 1000 ≤ mValue f g u := by
      by_contra hn
      exact hm ((mLargeList_int f v u F t he hu g).mpr ⟨hg, lt_of_not_ge hn⟩)
    have hl : ∀ h : MRow, 0 < mValue f h u :=
      fun h => lt_of_not_ge fun h' => he ⟨h, h'⟩
    refine ⟨hgu, fun h => (he h).elim, ?_, ?_⟩
    · intro h _
      linarith [hl h]
    · intro h _
      linarith [hl h]

private def mLargeSquare (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (t : MCorner d → Fin 3 → ℝ) : Prop :=
  ∀ (R : Finset MRow) (q : MPoint d),
    R.card = 3 → Set.InjOn Prod.fst (R : Set MRow) →
    q ∈ unitCube d → (mMoving q).card = 2 →
    (∀ r ∈ R, mHeight f r q ≤ 0) →
    (∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0) →
    (¬ mFits q v ∨ ∃ r ∈ R, mTau S < mValue f r v) →
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧
      ∀ r ∈ R, mChosen f v b F (t b) r

private lemma mLarge_rules (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (t : MCorner d → Fin 3 → ℝ) (hsquare : mLargeSquare f v S F t) :
    ∃ P : MCorner d → Finset MRow, mRules f v S F P := by
  let P := fun b => mLargeList f v b F (t b)
  refine ⟨P, ?_⟩
  constructor
  · exact fun b _ => mLargeList_possible f v b S F hs hF hc (t b)
  · intro b _ he r hm
    have hmiss : ¬ mChosen f v b F (t b) r :=
      fun h => hm ((mLargeList_ext f v b F (t b) he r).mpr h)
    rcases mChosen_miss f v b F (t b) r hc hmiss with h | ⟨ht, _, h⟩
    · exact ⟨by linarith, fun _ => by linarith⟩
    · exact ⟨by linarith, fun hn => (hn ht.1).elim⟩
  · intro u hu
    have hfu := mLarge_first_bound f v u S F hs hF hc hu
    by_cases he : mExterior f u
    · exact (mLargeList_ext f v u F (t u) he F).mpr
        (mChosen_low f v u F (t u) F hc (by linarith))
    · exact (mLargeList_int f v u F (t u) he hu F).mpr
        ⟨by linarith, by linarith⟩
  · intro h
    exact (not_lt_of_ge h hs).elim
  · intro h
    exact (not_lt_of_ge h hs).elim
  · intro h
    exact (not_lt_of_ge h hs).elim
  · intro _ u hu g hg hm
    exact mLargeList_miss f v u F hc (t u) hu g hg hm
  · intro R q hcard hinj hq hdim hsub hext hcase
    obtain ⟨b, hne, hb, hserve⟩ :=
      hsquare R q hcard hinj hq hdim hsub hext hcase
    obtain ⟨r, _, hr⟩ := hext b hb
    have he : mExterior f b := ⟨r, hr⟩
    refine ⟨b, hne, hb, ?_⟩
    intro s hs'
    exact (mLargeList_ext f v b F (t b) he s).mpr (hserve s hs')

private def mSharp (f : MFamily d) : Prop :=
  ∀ i j, |slabCoeff f i j| ≤ 666666667 / 1000000000

private lemma mSharp_coarse (f : MFamily d) (hc : mSharp f) :
    ∀ i j, |slabCoeff f i j| ≤ 667 / 1000 := by
  intro i j
  linarith only [hc i j]

private lemma mSharp_edge (f : MFamily d) (hc : mSharp f)
    (r : MRow) (b : MCorner d) (i : Fin d) :
    |mValue f r (mFlip b i) - mValue f r b| ≤
      666666667 / 1000000000 := by
  rcases r with ⟨k, s⟩
  have h : |f k (cornerVec (mFlip b i)) - f k (cornerVec b)| ≤
      666666667 / 1000000000 := by
    rw [← mAffine_diff, mFlip_difference]
    cases hb : b i
    · simpa [slabCoeff, hb] using hc k i
    · simpa [slabCoeff, hb, map_neg] using hc k i
  cases s
  · exact h
  · change |(1 - f k (cornerVec (mFlip b i))) -
        (1 - f k (cornerVec b))| ≤ 666666667 / 1000000000
    rw [show (1 - f k (cornerVec (mFlip b i))) -
        (1 - f k (cornerVec b)) =
        -(f k (cornerVec (mFlip b i)) - f k (cornerVec b)) by ring,
      abs_neg]
    exact h

private structure mPanel (x y a b c e : ℝ) : Prop where
  quad : mQuad x y a b c e
  horiz : |b - a| ≤ 666666667 / 1000000000
  vert : |c - a| ≤ 666666667 / 1000000000

private lemma mPanel_swap {x y a b c e : ℝ}
    (h : mPanel x y a b c e) : mPanel y x a c b e :=
  ⟨mQuad_swap h.quad, h.vert, h.horiz⟩

private lemma mPanel_flipX {x y a b c e : ℝ}
    (h : mPanel x y a b c e) : mPanel (1 - x) y b a e c := by
  refine ⟨mQuad_flipX h.quad, ?_, ?_⟩
  · rw [abs_sub_comm]
    exact h.horiz
  · rw [show e - b = c - a by linarith only [h.quad.plane]]
    exact h.vert

private lemma mPanel_flipY {x y a b c e : ℝ}
    (h : mPanel x y a b c e) : mPanel x (1 - y) c e a b :=
  mPanel_swap (mPanel_flipX (mPanel_swap h))

private lemma mPanel_edge {x y a b c e : ℝ}
    (h : mPanel x y a b c e) :
    (1 - x) * a + x * b ≤ 666666667 / 1000000000 * y := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp h.vert).1 h.quad.ypos.le
  linarith only [h.quad.low, hm]

private lemma mSquare_panel (f : MFamily d) (hc : mSharp f)
    (q : MPoint d) (hq : q ∈ unitCube d)
    (b : MCorner d) (hb : mFits q b) (i j : Fin d)
    (hij : i ≠ j) (hfree : mMoving q = {i, j})
    (r : MRow) (hr : mHeight f r q ≤ 0) :
    mPanel (mWeight q b i) (mWeight q b j)
      (mValue f r b) (mValue f r (mFlip b i))
      (mValue f r (mFlip b j)) (mValue f r (mFlip (mFlip b i) j)) :=
  ⟨mSquare_quad f (mSharp_coarse f hc) q hq b hb i j hij hfree r hr,
    mSharp_edge f hc r b i, mSharp_edge f hc r b j⟩

private def mParity (R : Finset MRow) : ℝ :=
  ∏ r ∈ R, if r.2 then (-1 : ℝ) else 1

private lemma mParity_sign (R : Finset MRow) :
    mParity R = 1 ∨ mParity R = -1 := by
  classical
  induction R using Finset.induction_on with
  | empty => simp [mParity]
  | @insert r R hr ih =>
    have he : mParity (insert r R) =
        (if r.2 then (-1 : ℝ) else 1) * mParity R := by
      simp only [mParity, Finset.prod_insert hr]
    rw [he]
    rcases ih with h | h <;> rw [h] <;> split <;> norm_num

private def mWindowArg (p q : ℝ) : ℝ :=
  p + q + 3 * (666666667 / 1000000000)

private def mWindowCurve (z : ℝ) : ℝ :=
  max (1 / 2) (min (500002 / 1000000)
    (500001 / 1000000 - (z - 1) / 32))

private def mWindowBase (p q : ℝ) : ℝ :=
  if p < -1 / 4 ∨ q < -1 / 4 then mWindowCurve (mWindowArg p q)
  else 499999 / 1000000

private lemma mWindowBase_bounds (p q : ℝ) :
    499 / 1000 ≤ mWindowBase p q ∧ mWindowBase p q ≤ 501 / 1000 := by
  unfold mWindowBase
  split
  · unfold mWindowCurve
    constructor
    · exact le_trans (by norm_num : (499 / 1000 : ℝ) ≤ 1 / 2)
        (le_max_left _ _)
    · exact max_le (by norm_num)
        ((min_le_left _ _).trans (by norm_num))
  · constructor <;> norm_num

private lemma mWindowCurve_even (z : ℝ) (hz : 999998 / 1000000 ≤ z) :
    500001 / 1000000 - (z - 1) / 32 ≤ mWindowCurve z := by
  unfold mWindowCurve
  apply le_trans _ (le_max_right _ _)
  exact le_min (by linarith) le_rfl

private lemma mWindowCurve_odd (z : ℝ) (hz : 1000002 / 1000000 ≤ z) :
    mWindowCurve z ≤ 500001 / 1000000 - (2 / 1000000) / 32 := by
  unfold mWindowCurve
  apply max_le
  · norm_num
  · exact le_trans (min_le_right _ _) (by linarith)

private def mWindowOthers (f : MFamily d) (b : MCorner d) (i : Fin 3) :
    Finset MRow :=
  Finset.univ.filter fun s : MRow => s.1 ≠ i ∧ mValue f s b < 0

open scoped Classical in
private def mWindowRaw (f : MFamily d) (b : MCorner d) (K : Finset MRow) : ℝ :=
  if ∃ s ∈ K, mValue f s b < -1 / 4 then
    mWindowCurve ((∑ s ∈ K, mValue f s b) +
      3 * (666666667 / 1000000000))
  else 499999 / 1000000

private def mWindowTable (f : MFamily d) (b : MCorner d) (i : Fin 3) : ℝ :=
  let K := mWindowOthers f b i
  1 / 2 + mParity K * (mWindowRaw f b K - 1 / 2)

private lemma mWindow_other_labels (r s t w : MRow)
    (hrs : r.1 ≠ s.1) (hrt : r.1 ≠ t.1) (hst : s.1 ≠ t.1)
    (hw : w.1 ≠ r.1) : w.1 = s.1 ∨ w.1 = t.1 := by
  omega

private lemma mWindow_other_values (f : MFamily d) (b : MCorner d)
    (r s t : MRow)
    (hrs : r.1 ≠ s.1) (hrt : r.1 ≠ t.1) (hst : s.1 ≠ t.1)
    (hs : mValue f s b < 0) (ht : mValue f t b < 0) :
    ∀ w : MRow, w.1 ≠ r.1 →
      (w = s ∨ w = t) ∨ 1 < mValue f w b := by
  intro w hw
  rcases mWindow_other_labels r s t w hrs hrt hst hw with he | he
  · by_cases h : w = s
    · exact Or.inl (Or.inl h)
    · right
      linarith only [hs, mValue_opposite f b w s he h]
  · by_cases h : w = t
    · exact Or.inl (Or.inr h)
    · right
      linarith only [ht, mValue_opposite f b w t he h]

private lemma mWindow_cut (f : MFamily d) (b : MCorner d)
    (R : Finset MRow) (r s t : MRow)
    (hR : R = {r, s, t})
    (hrs : r.1 ≠ s.1) (hrt : r.1 ≠ t.1) (hst : s.1 ≠ t.1)
    (hs : mValue f s b < 0) (ht : mValue f t b < 0) :
    mCut f b (mWindowTable f b) r =
      1 / 2 + mParity R *
        (mWindowBase (mValue f s b) (mValue f t b) - 1 / 2) := by
  classical
  have hrs' : r ≠ s := fun h => hrs (congrArg Prod.fst h)
  have hrt' : r ≠ t := fun h => hrt (congrArg Prod.fst h)
  have hst' : s ≠ t := fun h => hst (congrArg Prod.fst h)
  have ho := mWindow_other_values f b r s t hrs hrt hst hs ht
  have hK : mWindowOthers f b r.1 = {s, t} := by
    ext w
    simp only [mWindowOthers, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hw'⟩
      rcases ho w hw with h | h
      · exact h
      · linarith
    · rintro (rfl | rfl)
      · exact ⟨Ne.symm hrs, hs⟩
      · exact ⟨Ne.symm hrt, ht⟩
  have hraw : mWindowRaw f b {s, t} =
      mWindowBase (mValue f s b) (mValue f t b) := by
    simp [mWindowRaw, mWindowBase, mWindowArg, hst']
  have htab : mWindowTable f b r.1 =
      1 / 2 + mParity {s, t} *
        (mWindowBase (mValue f s b) (mValue f t b) - 1 / 2) := by
    simp only [mWindowTable, hK, hraw]
  obtain ⟨hl, hu⟩ := mWindowBase_bounds (mValue f s b) (mValue f t b)
  have hb : 499 / 1000 ≤ mWindowTable f b r.1 ∧
      mWindowTable f b r.1 ≤ 501 / 1000 := by
    rw [htab]
    rcases mParity_sign {s, t} with h | h <;> rw [h] <;>
      constructor <;> linarith
  have hband : mBand f b r.1 (mWindowTable f b r.1) := by
    refine ⟨hb.1, hb.2, ?_⟩
    intro w hw
    rcases ho w hw with (h | h) | h
    · subst w
      left
      constructor <;> linarith [hb.1, hb.2]
    · subst w
      left
      constructor <;> linarith [hb.1, hb.2]
    · right
      constructor <;> linarith [hb.1, hb.2]
  have hlevel : mLevel f b (mWindowTable f b) r.1 =
      mWindowTable f b r.1 := if_pos hband
  have hpar : mParity R =
      (if r.2 then (-1 : ℝ) else 1) * mParity {s, t} := by
    rw [hR]
    simp only [mParity, Finset.prod_insert (by simp [hrs', hrt'] :
      r ∉ ({s, t} : Finset MRow))]
  unfold mCut
  rw [hlevel, htab, hpar]
  cases h : r.2 <;> simp [h] <;> ring

private lemma mPanel_bottom_bounds {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (hx : x ≤ 504 / 1000) (hy : y ≤ 752 / 1000)
    (ha : 499 / 1000 ≤ a) (hb : 499 / 1000 ≤ b) :
    a ≤ 51 / 100 ∧ -1 / 4 ≤ c ∧ c < 0 := by
  have hb' := mul_le_mul_of_nonneg_left hb h.xpos.le
  have ha' := mul_le_mul_of_nonneg_left ha (sub_pos.mpr h.xlt).le
  have hau : a ≤ 51 / 100 := by
    by_contra hn
    have hm := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (sub_pos.mpr h.xlt)
    linarith only [hm, hb', hx, hy, mQuad_edge h]
  have hc : c < 0 := by
    by_contra hn
    have hm := mul_nonneg h.ypos.le (le_of_not_gt hn)
    have hm' := mul_le_mul_of_nonneg_left hau h.ypos.le
    linarith only [h.low, hm, hm', ha', hb', hy]
  exact ⟨hau, by linarith only [ha, (abs_le.mp h.vert).1], hc⟩

private lemma mPanel_top_bounds {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (hx : 496 / 1000 ≤ x) (hx' : x ≤ 504 / 1000)
    (hy : 248 / 1000 ≤ y) (hy' : y ≤ 252 / 1000)
    (ha : 499 / 1000 ≤ a) :
    a ≤ 505 / 1000 ∧ -1 / 4 ≤ b ∧ b < 0 ∧
      -1 / 4 ≤ c ∧ c < 0 ∧ e < -1 / 4 := by
  have hb := (abs_le.mp h.horiz).1
  have hc := (abs_le.mp h.vert).1
  have h₁ := mul_nonneg
    (show 0 ≤ x - 24 / 100 by linarith only [hx])
    (show 0 ≤ b - a + 667 / 1000 by linarith only [hb])
  have h₂ := mul_nonneg
    (show 0 ≤ y - 24 / 100 by linarith only [hy])
    (show 0 ≤ c - a + 667 / 1000 by linarith only [hc])
  have h₃ : b - a + 667 / 1000 + (c - a + 667 / 1000) ≤ 23 / 1000 := by
    linarith only [h.low, h₁, h₂, ha, hx', hy']
  have hu : a ≤ 505 / 1000 := by
    linarith only [mQuad_dist h, hx', hy']
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [ha, hb, hc, hu, h₃, h.plane]

private lemma mPanel_positions {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (ha : 499 / 1000 ≤ a) (hb : 499 / 1000 ≤ b)
    (hl : 499 / 1000 ≤ 667 / 1000 * (x + (1 - y)))
    (hr : 499 / 1000 ≤ 667 / 1000 * ((1 - x) + (1 - y))) :
    496 / 1000 ≤ x ∧ x ≤ 504 / 1000 ∧
      748 / 1000 ≤ y ∧ y ≤ 752 / 1000 := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_pos.mpr h.xlt).le
  have h₂ := mul_le_mul_of_nonneg_left hb h.xpos.le
  have hy : 499 / 1000 ≤ 667 / 1000 * y := by
    linarith only [h₁, h₂, mQuad_edge h]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hl, hr, hy]

private lemma mWindow_arguments {x y p u l l' v q r' r : ℝ}
    (hL : mPanel x y p u l l') (hR : mPanel x y v q r' r) :
    l + r ≤ mWindowArg p v ∧ l + r ≤ mWindowArg u q := by
  have h₁ := (abs_le.mp hL.vert).2
  have h₂ := (abs_le.mp hR.vert).2
  have h₃ := (abs_le.mp hL.horiz).1
  have h₄ := (abs_le.mp hR.horiz).2
  unfold mWindowArg
  constructor <;> linarith only [h₁, h₂, h₃, h₄, hR.quad.plane]

private lemma mWindow_weighted_bounds {x y p u l l' v q r' r : ℝ}
    (hL : mPanel x y p u l l') (hR : mPanel x y v q r' r)
    (hy : y ≤ 752 / 1000) :
    ∃ Y : ℝ, 0 ≤ Y ∧
      l + r + 24 / 100 * Y ≤
        666666667 / 1000000000 * (3 - 2 * y) ∧
      (1 - x) * mWindowArg p v + x * mWindowArg u q ≤
        666666667 / 1000000000 * (3 - 2 * y) + Y := by
  let Y := 2 * (666666667 / 1000000000 : ℝ) - (l - p) - (r - q)
  have h₁ := (abs_le.mp hL.vert).2
  have h₂ : r - q ≤ 666666667 / 1000000000 := by
    linarith only [(abs_le.mp hR.vert).2, hR.quad.plane]
  have hY : 0 ≤ Y := by
    dsimp [Y]
    linarith only [h₁, h₂]
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hL.horiz).1
    hL.quad.xpos.le
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hR.horiz).2
    (sub_pos.mpr hL.quad.xlt).le
  have h₅ : y * (v + r) = y * (q + r') := by rw [hR.quad.plane]
  have h₆ := mul_le_mul_of_nonneg_right
    (show 24 / 100 ≤ 1 - y by linarith only [hy]) hY
  have h₇ := mul_le_of_le_one_left hY hL.quad.ylt.le
  refine ⟨Y, hY, ?_, ?_⟩
  · dsimp [Y] at h₆ ⊢
    linarith only [hL.quad.low, hR.quad.low, h₃, h₄, h₅, h₆]
  · unfold mWindowArg
    dsimp [Y] at h₇ ⊢
    linarith only [hL.quad.low, hR.quad.low, h₅, h₇]

private lemma mWindow_numeric {x y a b c e p u l l' v q r' r σ : ℝ}
    (hJ : mPanel x y a b c e)
    (hL : mPanel x y p u l l') (hR : mPanel x y v q r' r)
    (hy : y ≤ 752 / 1000)
    (hσ : σ = 1 ∨ σ = -1)
    (ha : 1 / 2 + σ * (mWindowCurve (mWindowArg p v) - 1 / 2) ≤ a)
    (hb : 1 / 2 + σ * (mWindowCurve (mWindowArg u q) - 1 / 2) ≤ b)
    (hl : 1 / 2 + σ * (499999 / 1000000 - 1 / 2) ≤ l)
    (hr : 1 / 2 + σ * (499999 / 1000000 - 1 / 2) ≤ r) :
    False := by
  obtain ⟨hE₀, hE₁⟩ := mWindow_arguments hL hR
  obtain ⟨Y, hY, hsum, harg⟩ := mWindow_weighted_bounds hL hR hy
  have hj := mPanel_edge hJ
  rcases hσ with hσ | hσ
  · rw [hσ] at ha hb hl hr
    have hlr : 999998 / 1000000 ≤ l + r := by linarith only [hl, hr]
    have ha' : 500001 / 1000000 - (mWindowArg p v - 1) / 32 ≤ a := by
      linarith only [ha, mWindowCurve_even _ (hlr.trans hE₀)]
    have hb' : 500001 / 1000000 - (mWindowArg u q - 1) / 32 ≤ b := by
      linarith only [hb, mWindowCurve_even _ (hlr.trans hE₁)]
    have h₁ := mul_le_mul_of_nonneg_left ha' (sub_pos.mpr hJ.quad.xlt).le
    have h₂ := mul_le_mul_of_nonneg_left hb' hJ.quad.xpos.le
    linarith only [h₁, h₂, hj, hlr, hY, hsum, harg]
  · rw [hσ] at ha hb hl hr
    have hlr : 1000002 / 1000000 ≤ l + r := by linarith only [hl, hr]
    have ha' : 499999 / 1000000 + (2 / 1000000) / 32 ≤ a := by
      linarith only [ha, mWindowCurve_odd _ (hlr.trans hE₀)]
    have hb' : 499999 / 1000000 + (2 / 1000000) / 32 ≤ b := by
      linarith only [hb, mWindowCurve_odd _ (hlr.trans hE₁)]
    have h₁ := mul_le_mul_of_nonneg_left ha' (sub_pos.mpr hJ.quad.xlt).le
    have h₂ := mul_le_mul_of_nonneg_left hb' hJ.quad.xpos.le
    linarith only [h₁, h₂, hj, hlr, hY, hsum]

private def mWindowMiss (f : MFamily d) (R : Finset MRow)
    (b : MCorner d) : Prop :=
  ∃ r ∈ R, mCut f b (mWindowTable f b) r ≤ mValue f r b

private def mHigh (f : MFamily d) (R : Finset MRow) (b : MCorner d) : Prop :=
  ∃ r ∈ R, 499 / 1000 ≤ mValue f r b

private lemma mWindowMiss_high (f : MFamily d) (R : Finset MRow)
    (b : MCorner d) (h : mWindowMiss f R b) : mHigh f R b := by
  obtain ⟨r, hr, hu⟩ := h
  exact ⟨r, hr, (mCut_bounds f b (mWindowTable f b) r).1.trans hu⟩

private lemma mThree_rows_eq (R : Finset MRow) (hcard : R.card = 3)
    (r s t : MRow) (hr : r ∈ R) (hs : s ∈ R) (ht : t ∈ R)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    R = {r, s, t} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · simp [hcard, hrs, hrt, hst]

private lemma mWindow_designated (f : MFamily d) (b : MCorner d)
    (R : Finset MRow) (hcard : R.card = 3)
    (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (r s t : MRow) (hr : r ∈ R) (hs : s ∈ R) (ht : t ∈ R)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hs' : mValue f s b < 0) (ht' : mValue f t b < 0)
    (hm : mWindowMiss f R b) :
    1 / 2 + mParity R *
      (mWindowBase (mValue f s b) (mValue f t b) - 1 / 2) ≤
        mValue f r b := by
  have hR := mThree_rows_eq R hcard r s t hr hs ht hrs hrt hst
  rw [← mWindow_cut f b R r s t hR
    (fun he => hrs (hinj hr hs he)) (fun he => hrt (hinj hr ht he))
    (fun he => hst (hinj hs ht he)) hs' ht']
  obtain ⟨w, hw, hcut⟩ := hm
  have hlow := (mCut_bounds f b (mWindowTable f b) w).1
  rw [hR] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with he | he | he
  · subst w
    exact hcut
  · subst w
    linarith
  · subst w
    linarith

set_option maxHeartbeats 800000 in
private lemma mWindow_no_band (f : MFamily d) (R : Finset MRow)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (A B C D : MCorner d) (x y : ℝ)
    (hq : ∀ r ∈ R, mPanel x y (mValue f r A) (mValue f r B)
      (mValue f r C) (mValue f r D))
    (hA : mWindowMiss f R A) (hB : mWindowMiss f R B)
    (hC : mWindowMiss f R C) (hD : mWindowMiss f R D)
    (J : MRow) (hJ : J ∈ R)
    (ha : 499 / 1000 ≤ mValue f J A)
    (hb : 499 / 1000 ≤ mValue f J B) : False := by
  obtain ⟨L, hL, hl⟩ := mWindowMiss_high f R C hC
  obtain ⟨G, hG, hg⟩ := mWindowMiss_high f R D hD
  have qJ := hq J hJ
  have qL := hq L hL
  have qG := hq G hG
  have hl' := hl.trans (mQuad_dist (mQuad_flipY qL.quad))
  have hg' := hg.trans (mQuad_dist (mQuad_diagFlip qG.quad))
  obtain ⟨hx, hx', hy, hy'⟩ := mPanel_positions qJ.quad ha hb hl' hg'
  have hx₀ : 496 / 1000 ≤ 1 - x := by linarith only [hx']
  have hx₁ : 1 - x ≤ 504 / 1000 := by linarith only [hx]
  have hy₀ : 248 / 1000 ≤ 1 - y := by linarith only [hy']
  have hy₁ : 1 - y ≤ 252 / 1000 := by linarith only [hy]
  obtain ⟨_, hjc, hjc'⟩ := mPanel_bottom_bounds qJ.quad hx' hy' ha hb
  obtain ⟨_, hjd, hjd'⟩ :=
    mPanel_bottom_bounds (mQuad_flipX qJ.quad) hx₁ hy' hb ha
  obtain ⟨_, hld, hld', _, hla, hlb⟩ :=
    mPanel_top_bounds (mQuad_flipY qL.quad) hx hx' hy₀ hy₁ hl
  obtain ⟨_, hgc, hgc', _, hgb, hga⟩ :=
    mPanel_top_bounds (mQuad_diagFlip qG.quad) hx₀ hx₁ hy₀ hy₁ hg
  have hjl : J ≠ L := by
    intro he
    subst L
    linarith only [hjc', hl]
  have hjg : J ≠ G := by
    intro he
    subst G
    linarith only [hjd', hg]
  have hlg : L ≠ G := by
    intro he
    subst G
    linarith only [hld', hg]
  have h₁ := mWindow_designated f A R hcard hinj J L G hJ hL hG
    hjl hjg hlg hla (by linarith only [hga]) hA
  have h₂ := mWindow_designated f B R hcard hinj J L G hJ hL hG
    hjl hjg hlg (by linarith only [hlb]) hgb hB
  have h₃ := mWindow_designated f C R hcard hinj L J G hL hJ hG
    (Ne.symm hjl) hlg hjg hjc' hgc' hC
  have h₄ := mWindow_designated f D R hcard hinj G J L hG hJ hL
    (Ne.symm hjg) (Ne.symm hlg) hjl hjd' hld' hD
  rw [mWindowBase, if_pos (Or.inr hga)] at h₁
  rw [mWindowBase, if_pos (Or.inl hlb)] at h₂
  rw [mWindowBase, if_neg (not_or.mpr ⟨not_lt.mpr hjc, not_lt.mpr hgc⟩)] at h₃
  rw [mWindowBase, if_neg (not_or.mpr ⟨not_lt.mpr hjd, not_lt.mpr hld⟩)] at h₄
  exact mWindow_numeric qJ qL qG hy' (mParity_sign R) h₁ h₂ h₃ h₄

private lemma mWindow_diagonal {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (ha : 499 / 1000 ≤ a) (he : 499 / 1000 ≤ e) :
    499 / 1000 ≤ b ∨ 499 / 1000 ≤ c := by
  by_contra hn
  have hb : b < 499 / 1000 := lt_of_not_ge fun hh => hn (Or.inl hh)
  have hc : c < 499 / 1000 := lt_of_not_ge fun hh => hn (Or.inr hh)
  have hb' : 0 < b := by linarith only [h.plane, ha, he, hc]
  have hc' : 0 < c := by linarith only [h.plane, ha, he, hb]
  rcases le_total (x + y) 1 with hl | hl
  · have h₁ := mul_nonneg (show 0 ≤ 1 - x - y by linarith)
      (show 0 ≤ a by linarith)
    linarith only [h.low, h₁, mul_pos h.xpos hb', mul_pos h.ypos hc']
  · have h₁ := mul_nonneg (show 0 ≤ x + y - 1 by linarith)
      (show 0 ≤ b + c - a by linarith only [h.plane, he])
    have h₂ := mul_pos (sub_pos.mpr h.ylt) hb'
    have h₃ := mul_pos (sub_pos.mpr h.xlt) hc'
    linarith only [h.low, h₁, h₂, h₃]

private lemma mWindow_impossible (f : MFamily d) (R : Finset MRow)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (A B C D : MCorner d) (x y : ℝ)
    (hq : ∀ r ∈ R, mPanel x y (mValue f r A) (mValue f r B)
      (mValue f r C) (mValue f r D))
    (hA : mWindowMiss f R A) (hB : mWindowMiss f R B)
    (hC : mWindowMiss f R C) (hD : mWindowMiss f R D) : False := by
  classical
  have ab := mWindow_no_band f R hcard hinj A B C D x y hq hA hB hC hD
  have ac := mWindow_no_band f R hcard hinj A C B D y x
    (fun r hr => mPanel_swap (hq r hr)) hA hC hB hD
  have bd := mWindow_no_band f R hcard hinj B D A C y (1 - x)
    (fun r hr => mPanel_swap (mPanel_flipX (hq r hr))) hB hD hA hC
  have cd := mWindow_no_band f R hcard hinj C D A B x (1 - y)
    (fun r hr => mPanel_flipY (hq r hr)) hC hD hA hB
  obtain ⟨a, ha, ha'⟩ := mWindowMiss_high f R A hA
  obtain ⟨b, hb, hb'⟩ := mWindowMiss_high f R B hB
  obtain ⟨c, hc, hc'⟩ := mWindowMiss_high f R C hC
  obtain ⟨e, he, he'⟩ := mWindowMiss_high f R D hD
  have hab : a ≠ b := by
    intro h
    subst b
    exact ab a ha ha' hb'
  have hac : a ≠ c := by
    intro h
    subst c
    exact ac a ha ha' hc'
  have hbe : b ≠ e := by
    intro h
    subst e
    exact bd b hb hb' he'
  have hce : c ≠ e := by
    intro h
    subst e
    exact cd c hc hc' he'
  have hae : a ≠ e := by
    intro h
    subst e
    rcases mWindow_diagonal (hq a ha).quad ha' he' with h | h
    · exact ab a ha ha' h
    · exact ac a ha ha' h
  have hbc : b ≠ c := by
    intro h
    subst c
    rcases mWindow_diagonal (mQuad_flipX (hq b hb).quad) hb' hc' with h | h
    · exact ab b hb h hb'
    · exact bd b hb hb' h
  have hsub : ({a, b, c, e} : Finset MRow) ⊆ R := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  simp [hab, hac, hae, hbc, hbe, hce, hcard] at hle

private lemma mFull_row (R : Finset MRow) (hcard : R.card = 3)
    (hinj : Set.InjOn Prod.fst (R : Set MRow)) (i : Fin 3) :
    ∃ r ∈ R, r.1 = i := by
  have he : R.image Prod.fst = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn hinj, hcard]
    simp
  have hi : i ∈ R.image Prod.fst := by rw [he]; exact Finset.mem_univ _
  exact Finset.mem_image.mp hi

private lemma mNeighbor_increase (f : MFamily d) (v b : MCorner d)
    (S : ℝ) (F : MRow) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hn : mNear v b) (i : Fin d) (hne : mFlip b i ≠ v) :
    mValue f F b ≤ mValue f F (mFlip b i) := by
  obtain ⟨j, rfl⟩ := hn
  have hij : i ≠ j := by
    intro he
    subst j
    exact hne (mFlip_twice v i)
  have h₁ := mAffine_diff (mHeight f F)
    (cornerVec (mFlip (mFlip v j) i)) (cornerVec (mFlip v j))
  have h₂ := mAffine_diff (mHeight f F) (cornerVec (mFlip v i)) (cornerVec v)
  rw [mFlip_difference, show mFlip v j i = v i by simp [mFlip, hij]] at h₁
  rw [mFlip_difference] at h₂
  have h₃ := hbound F _ (cornerVec_mem_unitCube (mFlip v i))
  unfold mValue at hF ⊢
  linarith only [h₁, h₂, h₃, hF]

private lemma mPriority_same {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (hd : x + y ≤ 1252 / 1000)
    (hd' : 409 / 1000 ≤ x + y)
    (ha : a ≤ 501 / 1000)
    (hb : 499 / 1000 ≤ b) (hc : 499 / 1000 ≤ c) : False := by
  have h₁ := mul_le_mul_of_nonneg_left hb h.xpos.le
  have h₂ := mul_le_mul_of_nonneg_left hc h.ypos.le
  rcases le_total (x + y) 1 with hl | hl
  · have h₃ := mul_le_mul_of_nonneg_left
      (show -(168 / 1000) ≤ a by
        linarith only [hb, (abs_le.mp h.horiz).2])
      (show 0 ≤ 1 - x - y by linarith only [hl])
    linarith only [h.low, h₁, h₂, h₃, hd']
  · have h₃ := mul_le_mul_of_nonneg_left ha
      (show 0 ≤ x + y - 1 by linarith only [hl])
    linarith only [h.low, h₁, h₂, h₃, hd]

private lemma mPriority_mixed {x y a b c e p u w z : ℝ}
    (hF : mQuad x y a b c e) (hg : mQuad x y p u w z)
    (hmono : a ≤ c) (hb : 499 / 1000 ≤ b)
    (hp : 273 / 1000 ≤ p) (hw : 499 / 1000 ≤ w) : False := by
  have h₁ := mul_le_mul_of_nonneg_left hmono hF.ypos.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hF.horiz).2
    (sub_pos.mpr hF.xlt).le
  have hx : x ≤ 252 / 1000 := by
    linarith only [hF.low, h₁, h₂, hb]
  have h₃ := mul_le_mul_of_nonneg_left hp (sub_pos.mpr hg.ylt).le
  have h₄ := mul_le_mul_of_nonneg_left hw hg.ypos.le
  linarith only [mQuad_edge (mQuad_swap hg), h₃, h₄, hx, hg.ypos]

set_option maxHeartbeats 800000 in
private lemma mPriority_impossible (f : MFamily d) (v A B C D : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (R : Finset MRow) (hcard : R.card = 3)
    (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (x y : ℝ) (hq : ∀ r ∈ R, mQuad x y (mValue f r A) (mValue f r B)
      (mValue f r C) (mValue f r D))
    (hmonoB : mValue f F A ≤ mValue f F B)
    (hmonoC : mValue f F A ≤ mValue f F C)
    (hB : mHigh f R B) (hC : mHigh f R C) (hD : mHigh f R D)
    (t : Fin 3 → ℝ) (g : MRow) (hg : g ∈ R)
    (hcut : mValue f g A < mCut f A t g)
    (hm : ¬ mChosen f v A F t g) : False := by
  obtain ⟨s, he, hne, htr, hforce⟩ :
      ∃ s : MRow, s.1 = g.1 ∧ s ≠ g ∧ mTrigger f v A F ∧ mForce f v A s := by
    by_contra hn
    exact hm (Or.inr ⟨hcut, fun s he hne ht hf => hn ⟨s, he, hne, ht, hf⟩⟩)
  have hga : 273 / 1000 ≤ mValue f g A := by
    linarith only [mForce_cap f v A s hc htr.1 hforce,
      mValue_opposite f A s g he hne]
  have hga' := hcut.le.trans (mCut_bounds f A t g).2
  obtain ⟨k, hk, hk'⟩ := hD
  have hd : x + y ≤ 1252 / 1000 := by
    linarith only [hk', mQuad_dist (mQuad_diagFlip (hq k hk))]
  have hd' : 409 / 1000 ≤ x + y := by
    linarith only [hga, mQuad_dist (hq g hg)]
  have hfa := mLarge_first_bound f v A S F hs hF hc htr.1
  obtain ⟨h, hhF, hha⟩ := htr.2
  have hmem : ∀ r : MRow, mValue f r A ≤ 134 / 1000 → r ∈ R := by
    intro r hr
    obtain ⟨w, hw, heq⟩ := mFull_row R hcard hinj r.1
    by_cases he' : w = r
    · rwa [← he']
    · have hop := mValue_opposite f A w r heq he'
      linarith only [hop, hr, mQuad_dist (hq w hw), hd]
  have hFR := hmem F hfa
  have hhR := hmem h (by linarith only [hha])
  have hFg : F ≠ g := by
    intro he'
    rw [he'] at hfa
    linarith only [hfa, hga]
  have hFh : F ≠ h := fun he' => hhF (congrArg Prod.fst he'.symm)
  have hgh : g ≠ h := by
    intro he'
    rw [he'] at hga
    linarith only [hha, hga]
  have hR := mThree_rows_eq R hcard F g h hFR hg hhR hFg hFh hgh
  have hB' : 499 / 1000 ≤ mValue f F B ∨ 499 / 1000 ≤ mValue f g B := by
    obtain ⟨r, hr, hr'⟩ := hB
    rw [hR] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl hr'
    · exact Or.inr hr'
    · linarith only [hr', hha, (abs_le.mp (hq r hhR).horiz).2]
  have hC' : 499 / 1000 ≤ mValue f F C ∨ 499 / 1000 ≤ mValue f g C := by
    obtain ⟨r, hr, hr'⟩ := hC
    rw [hR] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact Or.inl hr'
    · exact Or.inr hr'
    · linarith only [hr', hha, (abs_le.mp (hq r hhR).vert).2]
  rcases hB' with hB' | hB' <;> rcases hC' with hC' | hC'
  · exact mPriority_same (hq F hFR) hd hd'
      (by linarith only [hfa]) hB' hC'
  · exact mPriority_mixed (hq F hFR) (hq g hg) hmonoC hB' hga hC'
  · exact mPriority_mixed (mQuad_swap (hq F hFR)) (mQuad_swap (hq g hg))
      hmonoB hC' hga hB'
  · exact mPriority_same (hq g hg) hd hd' hga' hB' hC'

private def mSafeWindows (f : MFamily d) (v : MCorner d)
    (t : MCorner d → Fin 3 → ℝ) : Prop :=
  ∀ (R : Finset MRow) (b : MCorner d) (i j : Fin d) (x y : ℝ),
    R.card = 3 → Set.InjOn Prod.fst (R : Set MRow) → i ≠ j →
    b ≠ v → mFlip b i ≠ v → mFlip b j ≠ v → mFlip (mFlip b i) j ≠ v →
    (∀ r ∈ R, mPanel x y (mValue f r b) (mValue f r (mFlip b i))
      (mValue f r (mFlip b j)) (mValue f r (mFlip (mFlip b i) j))) →
    mHigh f R b → mHigh f R (mFlip b i) → mHigh f R (mFlip b j) →
    mHigh f R (mFlip (mFlip b i) j) →
    ∀ r ∈ R, mValue f r b < mCut f b (mWindowTable f b) r →
      mValue f r b < mCut f b (t b) r

private lemma mWindowTable_safe (f : MFamily d) (v : MCorner d) :
    mSafeWindows f v (mWindowTable f) := by
  intro R b i j x y _ _ _ _ _ _ _ _ _ _ _ _ r _ h
  exact h

private def mThroughWindows (f : MFamily d) (v : MCorner d)
    (F : MRow) (t : MCorner d → Fin 3 → ℝ) : Prop :=
  ∀ (R : Finset MRow) (i j : Fin d) (x y : ℝ),
    R.card = 3 → Set.InjOn Prod.fst (R : Set MRow) → i ≠ j → y ≤ x →
    (∀ r ∈ R, mPanel x y (mValue f r v) (mValue f r (mFlip v i))
      (mValue f r (mFlip v j)) (mValue f r (mFlip (mFlip v i) j))) →
    (∃ r ∈ R, 3 / 50 < mValue f r v) →
    (∀ r ∈ R, mChosen f v (mFlip v i) F (t (mFlip v i)) r) ∨
    (∀ r ∈ R, mChosen f v (mFlip v j) F (t (mFlip v j)) r) ∨
    (∀ r ∈ R, mChosen f v (mFlip (mFlip v i) j) F
      (t (mFlip (mFlip v i) j)) r)

private lemma mDouble_flip_ne (b : MCorner d) (i j : Fin d) (hij : i ≠ j) :
    mFlip (mFlip b i) j ≠ b := by
  intro h
  have he := congrFun h j
  cases hb : b j <;> simp [mFlip, Ne.symm hij, hb] at he

private lemma mAvoiding_high (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : mSharp f) (t : MCorner d → Fin 3 → ℝ)
    (R : Finset MRow) (q : MPoint d)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (hq : q ∈ unitCube d) (hdim : (mMoving q).card = 2)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0)
    (hv : ¬ mFits q v)
    (hfail : ∀ b, mFits q b → ∃ r ∈ R, ¬ mChosen f v b F (t b) r)
    (b : MCorner d) (hb : mFits q b) :
    ∃ r ∈ R, mCut f b (t b) r ≤ mValue f r b := by
  obtain ⟨g, hg, hm⟩ := hfail b hb
  by_cases hcut : mValue f g b < mCut f b (t b) g
  · exfalso
    have hnear : mNear v b := by
      by_contra hn
      exact hm (Or.inr ⟨hcut, fun _ _ _ ht => (hn ht.1).elim⟩)
    have hne : ∀ c, mFits q c → c ≠ v := by
      intro c hfit he
      subst c
      exact hv hfit
    have hhigh : ∀ c, mFits q c → c ≠ b → mHigh f R c := by
      intro c hfit hcb
      have hn : ¬ mNear v c := fun h =>
        hcb (mNear_unique_on_face q v c b hv hfit hb h hnear)
      obtain ⟨r, hr, hr'⟩ := hfail c hfit
      rcases mChosen_miss f v c F (t c) r (mSharp_coarse f hc) hr' with h | h
      · exact ⟨r, hr, h⟩
      · exact (hn h.1.1).elim
    obtain ⟨i, j, hij, hfree⟩ := Finset.card_eq_two.mp hdim
    have hi : i ∈ mMoving q := by simp [hfree]
    have hj : j ∈ mMoving q := by simp [hfree]
    have hu := mFits_flip hb hi
    have hw := mFits_flip hb hj
    have hz := mFits_flip hu hj
    exact mPriority_impossible f v b (mFlip b i) (mFlip b j)
      (mFlip (mFlip b i) j) S F hs hF (mSharp_coarse f hc) R hcard hinj
      (mWeight q b i) (mWeight q b j)
      (fun r hr => mSquare_quad f (mSharp_coarse f hc) q hq b hb i j hij hfree r
        (hsub r hr))
      (mNeighbor_increase f v b S F hF hbound hnear i (hne _ hu))
      (mNeighbor_increase f v b S F hF hbound hnear j (hne _ hw))
      (hhigh _ hu (mFlip_ne b i)) (hhigh _ hw (mFlip_ne b j))
      (hhigh _ hz (mDouble_flip_ne b i j hij)) (t b) g hg hcut hm
  · exact ⟨g, hg, le_of_not_gt hcut⟩

private lemma mAvoiding_windows (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : mSharp f) (t : MCorner d → Fin 3 → ℝ)
    (hsafe : mSafeWindows f v t)
    (R : Finset MRow) (q : MPoint d)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (hq : q ∈ unitCube d) (hdim : (mMoving q).card = 2)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0) (hv : ¬ mFits q v) :
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧
      ∀ r ∈ R, mChosen f v b F (t b) r := by
  classical
  by_contra hn
  have hne : ∀ b, mFits q b → b ≠ v := by
    intro b hb he
    subst b
    exact hv hb
  have hfail : ∀ b, mFits q b → ∃ r ∈ R, ¬ mChosen f v b F (t b) r := by
    intro b hb
    by_contra h
    apply hn
    refine ⟨b, hne b hb, hb, ?_⟩
    intro r hr
    by_contra hm
    exact h ⟨r, hr, hm⟩
  have hcut := mAvoiding_high f v S F hs hF hbound hc t R q hcard hinj
    hq hdim hsub hv hfail
  have hhigh : ∀ b, mFits q b → mHigh f R b := by
    intro b hb
    obtain ⟨r, hr, hr'⟩ := hcut b hb
    exact ⟨r, hr, (mCut_bounds f b (t b) r).1.trans hr'⟩
  obtain ⟨i, j, hij, hfree⟩ := Finset.card_eq_two.mp hdim
  have hi : i ∈ mMoving q := by simp [hfree]
  have hj : j ∈ mMoving q := by simp [hfree]
  have hmiss : ∀ b, mFits q b → mWindowMiss f R b := by
    intro b hb
    have hu := mFits_flip hb hi
    have hw := mFits_flip hb hj
    have hz := mFits_flip hu hj
    obtain ⟨r, hr, hr'⟩ := hcut b hb
    refine ⟨r, hr, le_of_not_gt ?_⟩
    intro h
    exact (not_lt_of_ge hr') (hsafe R b i j (mWeight q b i) (mWeight q b j)
      hcard hinj hij (hne _ hb) (hne _ hu) (hne _ hw) (hne _ hz)
      (fun s hs' => mSquare_panel f hc q hq b hb i j hij hfree s (hsub s hs'))
      (hhigh _ hb) (hhigh _ hu) (hhigh _ hw) (hhigh _ hz) r hr h)
  obtain ⟨b, hb⟩ := mFits_exists q
  have hu := mFits_flip hb hi
  have hw := mFits_flip hb hj
  have hz := mFits_flip hu hj
  exact mWindow_impossible f R hcard hinj b (mFlip b i) (mFlip b j)
    (mFlip (mFlip b i) j) (mWeight q b i) (mWeight q b j)
    (fun r hr => mSquare_panel f hc q hq b hb i j hij hfree r (hsub r hr))
    (hmiss _ hb) (hmiss _ hu) (hmiss _ hw) (hmiss _ hz)

private lemma mWindows_suffice (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : mSharp f) (t : MCorner d → Fin 3 → ℝ)
    (hsafe : mSafeWindows f v t) (hthrough : mThroughWindows f v F t) :
    mLargeSquare f v S F t := by
  intro R q hcard hinj hq hdim hsub _ hcase
  by_cases hv : mFits q v
  · have hpos := hcase.resolve_left (not_not.mpr hv)
    rw [mTau, if_neg (not_le.mpr hs)] at hpos
    obtain ⟨i, j, hij, hfree, horder⟩ :
        ∃ i j : Fin d, i ≠ j ∧ mMoving q = {i, j} ∧
          mWeight q v j ≤ mWeight q v i := by
      obtain ⟨i, j, hij, hfree⟩ := Finset.card_eq_two.mp hdim
      rcases le_total (mWeight q v j) (mWeight q v i) with h | h
      · exact ⟨i, j, hij, hfree, h⟩
      · exact ⟨j, i, Ne.symm hij, hfree.trans (Finset.pair_comm _ _), h⟩
    have hi : i ∈ mMoving q := by simp [hfree]
    have hj : j ∈ mMoving q := by simp [hfree]
    have hu := mFits_flip hv hi
    have hw := mFits_flip hv hj
    have hz := mFits_flip hu hj
    rcases hthrough R i j (mWeight q v i) (mWeight q v j) hcard hinj hij
        horder (fun r hr => mSquare_panel f hc q hq v hv i j hij hfree r
          (hsub r hr)) hpos with h | h | h
    · exact ⟨_, mFlip_ne v i, hu, h⟩
    · exact ⟨_, mFlip_ne v j, hw, h⟩
    · exact ⟨_, mDouble_flip_ne v i j hij, hz, h⟩
  · exact mAvoiding_windows f v S F hs hF hbound hc t hsafe
      R q hcard hinj hq hdim hsub hv

private lemma mWindowRaw_narrow (f : MFamily d) (b : MCorner d)
    (K : Finset MRow) :
    499998 / 1000000 ≤ mWindowRaw f b K ∧
      mWindowRaw f b K ≤ 500002 / 1000000 := by
  unfold mWindowRaw
  split
  · unfold mWindowCurve
    constructor
    · exact le_trans (by norm_num : (499998 / 1000000 : ℝ) ≤ 1 / 2)
        (le_max_left _ _)
    · exact max_le (by norm_num) (min_le_left _ _)
  · constructor <;> norm_num

private lemma mWindowCut_narrow (f : MFamily d) (b : MCorner d)
    (r : MRow) :
    499998 / 1000000 ≤ mCut f b (mWindowTable f b) r ∧
      mCut f b (mWindowTable f b) r ≤ 500002 / 1000000 := by
  have ht : 499998 / 1000000 ≤ mWindowTable f b r.1 ∧
      mWindowTable f b r.1 ≤ 500002 / 1000000 := by
    let K := mWindowOthers f b r.1
    have h := mWindowRaw_narrow f b K
    change 499998 / 1000000 ≤
        1 / 2 + mParity K * (mWindowRaw f b K - 1 / 2) ∧
      1 / 2 + mParity K * (mWindowRaw f b K - 1 / 2) ≤
        500002 / 1000000
    rcases mParity_sign K with he | he <;> rw [he] <;>
      constructor <;> linarith only [h.1, h.2]
  have hl : 499998 / 1000000 ≤ mLevel f b (mWindowTable f b) r.1 ∧
      mLevel f b (mWindowTable f b) r.1 ≤ 500002 / 1000000 := by
    unfold mLevel
    split
    · exact ht
    · constructor <;> norm_num
  unfold mCut
  split
  · constructor <;> linarith only [hl.1, hl.2]
  · exact hl

private lemma mPanel_dist {x y a b c e : ℝ}
    (h : mPanel x y a b c e) :
    a ≤ 666666667 / 1000000000 * (x + y) := by
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp h.horiz).1 h.quad.xpos.le
  linarith only [mPanel_edge h, hm]

private lemma mPanel_diagFlip {x y a b c e : ℝ}
    (h : mPanel x y a b c e) : mPanel (1 - x) (1 - y) e c b a :=
  mPanel_flipY (mPanel_flipX h)

private lemma mPanel_reverse {x y a b c e : ℝ}
    (h : mPanel x y a b c e) (ha : 718 / 1000 ≤ a)
    (hb : 333 / 1000 ≤ b) :
    718 / 1000 - 385 / 1000 * x ≤ 667 / 1000 * y := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_pos.mpr h.quad.xlt).le
  have h₂ := mul_le_mul_of_nonneg_left hb h.quad.xpos.le
  linarith only [h₁, h₂, mQuad_edge h.quad]

private lemma mPanel_first_hit {x y a b c e : ℝ}
    (h : mPanel x y a b c e) (hy : y ≤ x)
    (hd : x + y ≤ 125001 / 100000)
    (hm : 499998 / 1000000 ≤ b ∨
      (718 / 1000 ≤ a ∧ 333 / 1000 ≤ b) ∨
      (4 / 10 ≤ a ∧ 495 / 1000 ≤ b)) :
    499998 / 1000000 ≤ b ∧ a ≤ 282 / 1000 ∧
      b ≤ 667 / 1000 ∧ x - y ≤ 25001 / 100000 := by
  have hb : 499998 / 1000000 ≤ b := by
    rcases hm with hm | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hm
    · linarith only [mPanel_reverse h ha hb, hy, hd]
    · have h₁ := mul_le_mul_of_nonneg_left ha (sub_pos.mpr h.quad.xlt).le
      have h₂ := mul_le_mul_of_nonneg_left hb h.quad.xpos.le
      linarith only [h₁, h₂, mQuad_edge h.quad, hy, hd]
  have ha : a ≤ 282 / 1000 := by
    by_contra hn
    have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (sub_pos.mpr h.quad.xlt)
    have h₂ := mul_le_mul_of_nonneg_left hb h.quad.xpos.le
    linarith only [h₁, h₂, mQuad_edge h.quad, hy, hd]
  have hb' : b ≤ 667 / 1000 := by
    by_cases ha' : a ≤ 0
    · linarith only [ha', (abs_le.mp h.quad.horiz).2]
    · by_contra hn
      have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) h.quad.xpos
      have h₂ := mul_nonneg (sub_pos.mpr h.quad.xlt).le (le_of_not_ge ha')
      linarith only [h₁, h₂, mQuad_edge h.quad, hy]
  exact ⟨hb, ha, hb', by
    linarith only [hb, mPanel_dist (mPanel_flipX h)]⟩

private lemma mPanel_second_hit {x y a b c e : ℝ}
    (h : mPanel x y a b c e)
    (hd : x + y ≤ 125001 / 100000)
    (hdiff : x - y ≤ 25001 / 100000)
    (hm : 499998 / 1000000 ≤ c ∨
      (718 / 1000 ≤ a ∧ 333 / 1000 ≤ c) ∨
      (4 / 10 ≤ a ∧ 495 / 1000 ≤ c)) :
    495 / 1000 ≤ c := by
  rcases hm with hm | ⟨ha, hc⟩ | ⟨_, hc⟩
  · linarith
  · linarith only [mPanel_reverse (mPanel_swap h) ha hc, hd, hdiff]
  · exact hc

private lemma mPanel_same_hit {x y a b c e A B C E : ℝ}
    (hg : mPanel x y a b c e) (hh : mPanel x y A B C E)
    (ha : a ≤ 282 / 1000)
    (hb : 499998 / 1000000 ≤ b) (hc : 495 / 1000 ≤ c)
    (hB : -17 / 100 ≤ B) (hC : -17 / 100 ≤ C)
    (hpos : 3 / 50 < a ∨ 3 / 50 < A) : False := by
  have h₁ := mul_le_mul_of_nonneg_left hb hg.quad.xpos.le
  have h₂ := mul_le_mul_of_nonneg_left hc hg.quad.ypos.le
  have hd : x + y < 26 / 100 := by
    rcases le_total (x + y) 1 with hd | hd
    · have ha' : -(168 / 1000) ≤ a := by
        linarith only [hb, (abs_le.mp hg.quad.horiz).2]
      have h₃ := mul_le_mul_of_nonneg_left ha'
        (show 0 ≤ 1 - x - y by linarith only [hd])
      linarith only [hg.quad.low, h₁, h₂, h₃, hg.quad.xpos]
    · have h₃ := mul_le_mul_of_nonneg_left ha
        (show 0 ≤ x + y - 1 by linarith only [hd])
      linarith only [hg.quad.low, h₁, h₂, h₃, hg.quad.xpos, hg.quad.ypos]
  have hnon : 0 < 1 - x - y := by linarith only [hd]
  rcases hpos with hpos | hpos
  · have h₃ := mul_lt_mul_of_pos_left hpos hnon
    linarith only [hg.quad.low, h₁, h₂, h₃, hg.quad.xpos, hg.quad.ypos]
  · have h₃ := mul_lt_mul_of_pos_left hpos hnon
    have h₄ := mul_le_mul_of_nonneg_left hB hh.quad.xpos.le
    have h₅ := mul_le_mul_of_nonneg_left hC hh.quad.ypos.le
    linarith only [hh.quad.low, h₃, h₄, h₅, hd]

private lemma mPanel_short_hit {x y a b c e A B C E : ℝ}
    (hg : mPanel x y a b c e) (hh : mPanel x y A B C E)
    (hy : y ≤ x) (hd : x + y ≤ 1)
    (hdiff : x - y ≤ 25001 / 100000)
    (hb : 499998 / 1000000 ≤ b)
    (hB : -17 / 100 ≤ B) (hC : 495 / 1000 ≤ C)
    (hpos : 3 / 50 < a ∨ 3 / 50 < A)
    (hforce : A ≤ 0 → -17 / 100 ≤ c) : False := by
  have h₁ := mul_le_mul_of_nonneg_left hb hg.quad.xpos.le
  have h₂ := mul_le_mul_of_nonneg_left hC hh.quad.ypos.le
  have h₃ := mul_le_mul_of_nonneg_left hB hh.quad.xpos.le
  have hnon : 0 ≤ 1 - x - y := by linarith only [hd]
  by_cases hA : A ≤ 0
  · have ha := hpos.resolve_right (by linarith only [hA])
    have h₄ := mul_nonneg hnon (show 0 ≤ a by linarith only [ha])
    have h₅ := mul_le_mul_of_nonneg_left (hforce hA) hg.quad.ypos.le
    linarith only [hg.quad.low, h₁, h₄, h₅, hy, hg.quad.xpos]
  have h₄ := mul_nonneg hnon (le_of_not_ge hA)
  have hxy : 495 / 1000 * y ≤ 17 / 100 * x := by
    linarith only [hh.quad.low, h₂, h₃, h₄]
  have ha : a ≤ 0 := by
    by_contra hn
    have h₅ := mul_nonneg (sub_pos.mpr hg.quad.xlt).le (le_of_not_ge hn)
    linarith only [mQuad_edge hg.quad, h₁, h₅, hxy, hg.quad.xpos]
  have ha' := hpos.resolve_left (by linarith only [ha])
  have h₅ := mul_le_mul_of_nonneg_left ha'.le hnon
  linarith only [hh.quad.low, h₂, h₃, h₅, hdiff, hh.quad.ypos]

private lemma mPanel_long_position {x y A B C E : ℝ}
    (hh : mPanel x y A B C E)
    (hy : y ≤ x) (hd : 1 ≤ x + y)
    (hd' : x + y ≤ 125001 / 100000)
    (hdiff : x - y ≤ 25001 / 100000)
    (hB : -17 / 100 ≤ B) (hC : 495 / 1000 ≤ C) :
    743 / 1000 ≤ x ∧ x ≤ 75001 / 100000 ∧
      492 / 1000 ≤ y ∧ y ≤ 508 / 1000 := by
  have h₁ := mul_le_mul_of_nonneg_left hC hh.quad.ypos.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hh.quad.horiz).1
    (show 0 ≤ x + y - 1 by linarith only [hd])
  have h₃ := mul_le_mul_of_nonneg_left hB (sub_pos.mpr hh.quad.ylt).le
  have hx : 743 / 1000 ≤ x := by
    linarith only [hh.quad.low, h₁, h₂, h₃, hy, hd']
  exact ⟨hx, by linarith only [hd', hdiff],
    by linarith only [hx, hdiff], by linarith only [hx, hd']⟩

private lemma mPanel_long_h {x y A B C E : ℝ}
    (hh : mPanel x y A B C E)
    (hx : 743 / 1000 ≤ x) (hx' : x ≤ 75001 / 100000)
    (hy : 492 / 1000 ≤ y) (hy' : y ≤ 508 / 1000)
    (hB : -17 / 100 ≤ B) (hC : 495 / 1000 ≤ C) :
    4 / 10 ≤ A ∧ A ≤ 6 / 10 ∧
      C ≤ 505 / 1000 ∧ B ≤ -15 / 100 ∧
      -2 / 10 ≤ E ∧ E < 0 := by
  have hd : 235 / 1000 ≤ x + y - 1 := by linarith only [hx, hy]
  have h₁ := mul_le_mul_of_nonneg_left hC hh.quad.ypos.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hh.quad.horiz).1
    (show 0 ≤ x + y - 1 by linarith only [hd])
  have h₃ := mul_le_mul_of_nonneg_left hB (sub_pos.mpr hh.quad.ylt).le
  have hCu : C ≤ 505 / 1000 := by
    by_contra hn
    have h₄ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hh.quad.ypos
    linarith only [hh.quad.low, h₂, h₃, h₄, hx', hy]
  have hBu : B ≤ -15 / 100 := by
    by_contra hn
    have h₄ := mul_lt_mul_of_pos_left (lt_of_not_ge hn)
      (sub_pos.mpr hh.quad.ylt)
    linarith only [hh.quad.low, h₁, h₂, h₄, hx', hy']
  have hAl : 46 / 100 ≤ A := by
    by_contra hn
    have h₄ := mul_le_mul_of_nonneg_left (le_of_not_ge hn)
      (show 0 ≤ x + y - 1 by linarith only [hd])
    have h₅ := mul_le_mul_of_nonneg_left hB hh.quad.xpos.le
    linarith only [hh.quad.low, h₁, h₄, h₅, hx', hy]
  refine ⟨by linarith only [hAl], ?_, hCu, hBu, ?_, ?_⟩
  · linarith only [hBu, (abs_le.mp hh.quad.horiz).1]
  · linarith only [hh.quad.plane, hC, (abs_le.mp hh.quad.horiz).1]
  · linarith only [hh.quad.plane, hAl, hBu, hCu]

private lemma mPanel_long_g {x y a b c e : ℝ}
    (hg : mPanel x y a b c e)
    (hx : 743 / 1000 ≤ x) (hx' : x ≤ 75001 / 100000)
    (hy : 492 / 1000 ≤ y) (hy' : y ≤ 508 / 1000)
    (hb : 499998 / 1000000 ≤ b) :
    c ≤ -74 / 100 ∧ -2 / 10 ≤ e ∧ e < 0 ∧ 4 / 10 < e - c := by
  have h := mQuad_flipX hg.quad
  have h₁ := (abs_le.mp h.horiz).1
  have h₂ := (abs_le.mp h.vert).1
  have h₃ := mul_nonneg
    (show 0 ≤ 1 - x - 24 / 100 by linarith only [hx'])
    (show 0 ≤ a - b + 667 / 1000 by linarith only [h₁])
  have h₄ := mul_nonneg
    (show 0 ≤ y - 24 / 100 by linarith only [hy])
    (show 0 ≤ e - b + 667 / 1000 by linarith only [h₂])
  have h₅ : a - b + 667 / 1000 + (e - b + 667 / 1000) ≤ 5 / 100 := by
    linarith only [h.low, h₃, h₄, hb, hx, hy']
  have hbu : b ≤ 511 / 1000 := by
    linarith only [mQuad_dist h, hx, hy']
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith only [h.plane, h₁, h₂, h₅, hbu, hb]

private lemma mPanel_long_f {x y a b c e : ℝ}
    (hf : mPanel x y a b c e)
    (hx : 743 / 1000 ≤ x) (hx' : x ≤ 75001 / 100000)
    (hy : 4929 / 10000 ≤ y) (hy' : y ≤ 508 / 1000)
    (he : 499998 / 1000000 ≤ e) :
    e ≤ 51 / 100 ∧ -2 / 10 ≤ c ∧ c < 0 ∧
      6 / 10 ≤ b - a ∧ 6 / 10 ≤ c - a ∧
      -(835 / 1000) ≤ a := by
  have h := mQuad_diagFlip hf.quad
  have h₁ := (abs_le.mp h.horiz).1
  have h₂ := (abs_le.mp h.vert).1
  have h₃ := mul_nonneg
    (show 0 ≤ 1 - x - 24 / 100 by linarith only [hx'])
    (show 0 ≤ c - e + 667 / 1000 by linarith only [h₁])
  have h₄ := mul_nonneg
    (show 0 ≤ 1 - y - 24 / 100 by linarith only [hy'])
    (show 0 ≤ b - e + 667 / 1000 by linarith only [h₂])
  have h₅ : c - e + 667 / 1000 + (b - e + 667 / 1000) ≤ 5 / 100 := by
    linarith only [h.low, h₃, h₄, he, hx, hy]
  have heu : e ≤ 51 / 100 := by
    linarith only [mQuad_dist h, hx, hy]
  refine ⟨heu, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [h.plane, h₁, h₂, h₅, heu, he]

private def mRise (f : MFamily d) (v : MCorner d)
    (r : MRow) (i : Fin d) : ℝ :=
  mValue f r (mFlip v i) - mValue f r v

private lemma mRise_nonneg (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (i : Fin d) : 0 ≤ mRise f v F i := by
  have h : -S ≤ mValue f F (mFlip v i) :=
    hbound F _ (cornerVec_mem_unitCube _)
  unfold mRise
  linarith only [h, hF]

private lemma mRise_eq (f : MFamily d) (v b : MCorner d)
    (r : MRow) (i : Fin d) (he : b i = v i) :
    mRise f b r i = mRise f v r i := by
  unfold mRise mValue
  rw [← mAffine_diff, ← mAffine_diff, mFlip_difference, mFlip_difference, he]

private lemma mRise_neg (f : MFamily d) (v b : MCorner d)
    (r : MRow) (i : Fin d) (he : b i ≠ v i) :
    mRise f b r i = -mRise f v r i := by
  unfold mRise mValue
  rw [← mAffine_diff, ← mAffine_diff, mFlip_difference, mFlip_difference]
  cases hb : b i <;> cases hv : v i <;>
    simp [hb, hv, map_neg] at he ⊢

private lemma mRise_opposite (f : MFamily d) (v : MCorner d)
    (r s : MRow) (he : r.1 = s.1) (hne : r ≠ s) (i : Fin d) :
    mRise f v r i = -mRise f v s i := by
  unfold mRise
  linarith only [mValue_opposite f v r s he hne,
    mValue_opposite f (mFlip v i) r s he hne]

private lemma mRise_total (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x) :
    ∑ i : Fin d, mRise f v F i ≤ 1 + 2 * S := by
  let y := mAntipode (cornerVec v)
  have hy : y ∈ unitCube d := mAntipode_mem _ (cornerVec_mem_unitCube _)
  have hw : ∀ i, mWeight y v i = 1 := by
    intro i
    cases h : v i <;> simp [mWeight, y, mAntipode, cornerVec, h]
  have he := mAffine_expansion (mHeight f F) y v
  simp only [hw, one_mul] at he
  change mHeight f F y - mValue f F v = ∑ i : Fin d, mRise f v F i at he
  have hu : mHeight f F y ≤ 1 + S := by
    rcases F with ⟨i, s⟩
    cases s
    · rw [mHeight_false]
      have h := hbound (i, true) y hy
      rw [mHeight_true] at h
      linarith only [h]
    · rw [mHeight_true]
      have h := hbound (i, false) y hy
      rw [mHeight_false] at h
      linarith only [h]
  linarith only [he, hu, hF]

private structure mTrace (f : MFamily d) (v : MCorner d)
    (F g h : MRow) (i j : Fin d) : Prop where
  distinct : i ≠ j
  fg : F.1 ≠ g.1
  fh : F.1 ≠ h.1
  gh : g.1 ≠ h.1
  fi : 6 / 10 ≤ mRise f v F i
  fj : 6 / 10 ≤ mRise f v F j
  gi : 4 / 10 < mRise f v g i
  hi : mRise f v h i < 0
  hv₁ : 4 / 10 ≤ mValue f h v
  hv₂ : mValue f h v ≤ 6 / 10
  fw₁ : -2 / 10 ≤ mValue f F (mFlip v j)
  fw₂ : mValue f F (mFlip v j) < 0
  gw : mValue f g (mFlip v j) ≤ -74 / 100
  hw₁ : 495 / 1000 ≤ mValue f h (mFlip v j)
  hw₂ : mValue f h (mFlip v j) ≤ 505 / 1000
  fz₁ : 499998 / 1000000 ≤ mValue f F (mFlip (mFlip v i) j)
  fz₂ : mValue f F (mFlip (mFlip v i) j) ≤ 51 / 100
  gz₁ : -2 / 10 ≤ mValue f g (mFlip (mFlip v i) j)
  gz₂ : mValue f g (mFlip (mFlip v i) j) < 0
  hz₁ : -2 / 10 ≤ mValue f h (mFlip (mFlip v i) j)
  hz₂ : mValue f h (mFlip (mFlip v i) j) < 0
  fv : -(835 / 1000) ≤ mValue f F v

private def mObstacle (f : MFamily d) (v : MCorner d)
    (F g h : MRow) (k : Fin d) : Prop :=
  47 / 100 ≤ mRise f v F k ∧
    (mRise f v g k ≤ 4 / 10 ∨ mRise f v h k ≤ 0)

private def mDanger (f : MFamily d) (v : MCorner d)
    (F g h : MRow) (i j : Fin d) : Prop :=
  ∃ k l : Fin d, k ≠ l ∧ k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧
    mObstacle f v F g h k ∧ mObstacle f v F g h l

private lemma mTrace_conflict (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F g h g' h' : MRow) (i j i' : Fin d)
    (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (ht : mTrace f v F g h i j)
    (ht' : mTrace f v F g' h' i' j)
    (hdanger : mDanger f v F g h i j)
    (hne : h ≠ h') : False := by
  classical
  have hlabels : h'.1 = h.1 := by
    rcases mWindow_other_labels F g h h' ht.fg ht.fh ht.gh
        (Ne.symm ht'.fh) with he | he
    · by_cases heq : h' = g
      · subst h'
        linarith only [ht.gw, ht'.hw₁]
      · linarith only [ht.gw, ht'.hw₂,
          mValue_opposite f (mFlip v j) h' g he heq]
    · exact he
  have hglabels : g'.1 = g.1 := by
    rcases mWindow_other_labels F g h g' ht.fg ht.fh ht.gh
        (Ne.symm ht'.fg) with he | he
    · exact he
    · exact (ht'.gh (he.trans hlabels.symm)).elim
  have hgeq : g' = g := by
    by_contra hn
    linarith only [ht.gw, ht'.gw,
      mValue_opposite f (mFlip v j) g' g hglabels hn]
  subst g'
  have hi' : 0 < mRise f v h i' := by
    have he := mRise_opposite f v h h' hlabels.symm hne i'
    linarith only [he, ht'.hi]
  have hii' : i ≠ i' := by
    intro he
    subst i'
    linarith only [hi', ht.hi]
  obtain ⟨k, l, hkl, hki, hkj, hli, hlj, hk, hl⟩ := hdanger
  have hki' : k ≠ i' := by
    intro he
    subst k
    rcases hk.2 with h | h
    · linarith only [h, ht'.gi]
    · linarith only [h, hi']
  have hli' : l ≠ i' := by
    intro he
    subst l
    rcases hl.2 with h | h
    · linarith only [h, ht'.gi]
    · linarith only [h, hi']
  let I : Finset (Fin d) := {k, l, i, i', j}
  have hle : ∑ a ∈ I, mRise f v F a ≤ ∑ a : Fin d, mRise f v F a := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
      (fun a _ _ => mRise_nonneg f v S F hF hbound a)
  have he : (∑ a ∈ I, mRise f v F a) =
      mRise f v F k + (mRise f v F l +
        (mRise f v F i + (mRise f v F i' + mRise f v F j))) := by
    simp [I, hkl, hki, hki', hkj, hli, hli', hlj, hii',
      ht.distinct, ht'.distinct]
  rw [he] at hle
  have htotal := mRise_total f v S F hF hbound
  linarith only [hle, htotal, hk.1, hl.1, ht.fi, ht.fj, ht'.fi, ht.fv, hF]

private lemma mFlip_injective (v : MCorner d) {i j : Fin d}
    (he : mFlip v i = mFlip v j) : i = j := by
  by_contra hn
  have h := congrFun he i
  cases hv : v i <;> simp [mFlip, hn, hv] at h

private def mRepair (f : MFamily d) (v : MCorner d)
    (F : MRow) (b : MCorner d) (r : MRow) : Prop :=
  (∃ (i j : Fin d) (g : MRow), b = mFlip v j ∧
    mTrace f v F g r i j ∧ mDanger f v F g r i j) ∨
  (r = F ∧ ∃ (i j : Fin d) (g h : MRow),
    b = mFlip (mFlip v i) j ∧ mTrace f v F g h i j ∧
    ¬ mDanger f v F g h i j)

private lemma mRepair_near (f : MFamily d) (v : MCorner d)
    (F : MRow) (b : MCorner d) (r : MRow)
    (hb : mNear v b) (hr : mRepair f v F b r) :
    ∃ (i j : Fin d) (g : MRow), b = mFlip v j ∧
      mTrace f v F g r i j ∧ mDanger f v F g r i j := by
  rcases hr with hr | ⟨_, i, j, g, h, he, _⟩
  · exact hr
  · subst b
    exact (mNear_no_triangle (i := j)
      (show mNear v (mFlip v i) from ⟨i, rfl⟩) hb).elim

private lemma mRepair_far (f : MFamily d) (v : MCorner d)
    (F : MRow) (b : MCorner d) (r : MRow)
    (hb : ¬ mNear v b) (hr : mRepair f v F b r) :
    r = F ∧ ∃ (i j : Fin d) (g h : MRow),
      b = mFlip (mFlip v i) j ∧ mTrace f v F g h i j ∧
      ¬ mDanger f v F g h i j := by
  rcases hr with ⟨i, j, g, he, _⟩ | hr
  · exact (hb ⟨j, he⟩).elim
  · exact hr

private lemma mRepair_unique (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (b : MCorner d) (r s : MRow)
    (hr : mRepair f v F b r) (hs : mRepair f v F b s) : r = s := by
  by_cases hb : mNear v b
  · obtain ⟨i, j, g, he, ht, hd⟩ := mRepair_near f v F b r hb hr
    obtain ⟨i', j', g', he', ht', _⟩ := mRepair_near f v F b s hb hs
    have hj := mFlip_injective v (he.symm.trans he')
    subst j'
    by_contra hn
    exact mTrace_conflict f v S F g r g' s i j i' hF hbound ht ht' hd hn
  · exact (mRepair_far f v F b r hb hr).1.trans
      (mRepair_far f v F b s hb hs).1.symm

private lemma mRepair_info (f : MFamily d) (v : MCorner d)
    (F : MRow) (b : MCorner d) (r : MRow)
    (hr : mRepair f v F b r) :
    49 / 100 ≤ mValue f r b ∧ mValue f r b ≤ 51 / 100 ∧
      ∃ s t : MRow, r.1 ≠ s.1 ∧ r.1 ≠ t.1 ∧ s.1 ≠ t.1 ∧
        mValue f s b < 0 ∧ mValue f t b < 0 := by
  rcases hr with ⟨i, j, g, he, ht, _⟩ | ⟨he, i, j, g, h, hb, ht, _⟩
  · subst b
    exact ⟨by linarith only [ht.hw₁], by linarith only [ht.hw₂],
      F, g, Ne.symm ht.fh, Ne.symm ht.gh, ht.fg,
      ht.fw₂, by linarith only [ht.gw]⟩
  · subst r
    subst b
    exact ⟨by linarith only [ht.fz₁], ht.fz₂, g, h,
      ht.fg, ht.fh, ht.gh, ht.gz₂, ht.hz₂⟩

open scoped Classical in
private def mCorrected (f : MFamily d) (v : MCorner d)
    (F : MRow) (b : MCorner d) : Finset MRow :=
  if ∃ r, mRepair f v F b r then
    Finset.univ.filter fun r : MRow => mRepair f v F b r ∨ mValue f r b ≤ 0
  else mLargeList f v b F (mWindowTable f b)

private lemma mCorrected_repair (f : MFamily d) (v : MCorner d)
    (F : MRow) (b : MCorner d) (r : MRow)
    (hr : mRepair f v F b r) :
    r ∈ mCorrected f v F b := by
  classical
  unfold mCorrected
  rw [if_pos (show ∃ s, mRepair f v F b s from ⟨r, hr⟩)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hr⟩

private lemma mCorrected_possible (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (b : MCorner d) :
    mPossible f v b (mCorrected f v F b) := by
  classical
  by_cases he : ∃ r, mRepair f v F b r
  · obtain ⟨r, hr⟩ := he
    have hr' := mCorrected_repair f v F b r hr
    have hu := (mRepair_info f v F b r hr).2.1
    apply mPossible_of_sum
    rw [← Finset.add_sum_erase (mCorrected f v F b)
      (fun s => max (0 : ℝ) (mValue f s b)) hr']
    have hz : ∑ s ∈ (mCorrected f v F b).erase r,
        max (0 : ℝ) (mValue f s b) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs'
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hs'
      unfold mCorrected at hmem
      rw [if_pos (show ∃ t, mRepair f v F b t from ⟨r, hr⟩)] at hmem
      rcases (Finset.mem_filter.mp hmem).2 with h | h
      · exact (hne (mRepair_unique f v S F hF hbound b s r h hr)).elim
      · exact max_eq_left h
    rw [hz, add_zero]
    exact max_lt (by norm_num) (by linarith only [hu])
  · unfold mCorrected
    rw [if_neg he]
    exact mLargeList_possible f v b S F hs hF hc (mWindowTable f b)

private lemma mCorrected_loss (f : MFamily d) (v : MCorner d)
    (F : MRow) (b : MCorner d) (r : MRow)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hr : r ∈ mLargeList f v b F (mWindowTable f b))
    (hm : r ∉ mCorrected f v F b) :
    ∃ s : MRow, mRepair f v F b s ∧ r.1 = s.1 ∧ r ≠ s := by
  classical
  by_cases he : ∃ s, mRepair f v F b s
  · obtain ⟨s, hs⟩ := he
    obtain ⟨_, _, p, q, hsp, hsq, hpq, hp, hq⟩ :=
      mRepair_info f v F b s hs
    have hext : mExterior f b := ⟨p, hp.le⟩
    have hcap := mChosen_cap f v b F (mWindowTable f b) r hc
      ((mLargeList_ext f v b F (mWindowTable f b) hext r).mp hr)
    have hpos : 0 < mValue f r b := by
      by_contra h
      apply hm
      unfold mCorrected
      rw [if_pos (show ∃ t, mRepair f v F b t from ⟨s, hs⟩)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (le_of_not_gt h)⟩
    refine ⟨s, hs, ?_, ?_⟩
    · by_contra hn
      rcases mWindow_other_values f b s p q hsp hsq hpq hp hq r hn with
        (h | h) | h
      · subst r
        linarith only [hp, hpos]
      · subst r
        linarith only [hq, hpos]
      · linarith only [h, hcap]
    · intro h
      subst r
      exact hm (mCorrected_repair f v F b s hs)
  · unfold mCorrected at hm
    rw [if_neg he] at hm
    exact (hm hr).elim

private lemma mCorrected_keep_near (f : MFamily d) (v u : MCorner d)
    (F : MRow) (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hu : mNear v u) (r : MRow) (hv : mValue f r v ≤ 3 / 50)
    (hr : r ∈ mLargeList f v u F (mWindowTable f u)) :
    r ∈ mCorrected f v F u := by
  by_contra hm
  obtain ⟨s, hs, he, hne⟩ := mCorrected_loss f v F u r hc hr hm
  obtain ⟨i, j, g, _, ht, _⟩ := mRepair_near f v F u s hu hs
  linarith only [hv, ht.hv₂, mValue_opposite f v r s he hne]

private lemma mCorrected_miss (f : MFamily d) (v b : MCorner d)
    (F : MRow) (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (he : mExterior f b) (r : MRow) (hm : r ∉ mCorrected f v F b) :
    27 / 100 ≤ mValue f r b ∧ (¬ mNear v b → 49 / 100 ≤ mValue f r b) := by
  by_cases hr : r ∈ mLargeList f v b F (mWindowTable f b)
  · obtain ⟨s, hs, heq, hne⟩ := mCorrected_loss f v F b r hc hr hm
    have h := (mRepair_info f v F b s hs).2.1
    have hop := mValue_opposite f b r s heq hne
    exact ⟨by linarith only [h, hop], fun _ => by linarith only [h, hop]⟩
  · have hmiss : ¬ mChosen f v b F (mWindowTable f b) r :=
      fun h => hr ((mLargeList_ext f v b F (mWindowTable f b) he r).mpr h)
    rcases mChosen_miss f v b F (mWindowTable f b) r hc hmiss with h | ⟨ht, _, h⟩
    · exact ⟨by linarith only [h], fun _ => by linarith only [h]⟩
    · exact ⟨by linarith only [h], fun hn => (hn ht.1).elim⟩

private lemma mCorrected_near_hit (f : MFamily d) (v u : MCorner d)
    (F : MRow) (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hu : mNear v u) (he : mExterior f u)
    (r : MRow) (hv : mValue f r v ≤ 9 / 10)
    (hm : r ∉ mCorrected f v F u) :
    (499998 / 1000000 ≤ mValue f r u ∨
      (718 / 1000 ≤ mValue f r v ∧ 333 / 1000 ≤ mValue f r u) ∨
      (4 / 10 ≤ mValue f r v ∧ 495 / 1000 ≤ mValue f r u)) ∧
    (mForce f v u r → ¬ mTrigger f v u F) := by
  by_cases hr : r ∈ mLargeList f v u F (mWindowTable f u)
  · obtain ⟨s, hs, heq, hne⟩ := mCorrected_loss f v F u r hc hr hm
    obtain ⟨i, j, g, hu', ht, _⟩ := mRepair_near f v F u s hu hs
    have hop := mValue_opposite f v r s heq hne
    have hop' := mValue_opposite f u r s heq hne
    rw [hu'] at hop'
    refine ⟨Or.inr (Or.inr ⟨by linarith only [hop, ht.hv₂], ?_⟩), ?_⟩
    · rw [hu']
      linarith only [hop', ht.hw₂]
    · intro hf _
      linarith only [hop, ht.hv₂, mForce_v f v u r hf]
  · have hn : ¬ mChosen f v u F (mWindowTable f u) r :=
      fun h => hr ((mLargeList_ext f v u F (mWindowTable f u) he r).mpr h)
    refine ⟨?_, fun hf ht => hn (Or.inl ⟨ht, hf⟩)⟩
    by_cases hcut : mValue f r u < mCut f u (mWindowTable f u) r
    · obtain ⟨s, heq, hne, ht, hf⟩ :
          ∃ s : MRow, s.1 = r.1 ∧ s ≠ r ∧ mTrigger f v u F ∧
            mForce f v u s := by
        by_contra h
        exact hn (Or.inr ⟨hcut, fun s heq hne ht hf =>
          h ⟨s, heq, hne, ht, hf⟩⟩)
      have hop := mValue_opposite f v s r heq hne
      have hop' := mValue_opposite f u s r heq hne
      right
      left
      constructor
      · linarith only [hop, mForce_v f v u s hf]
      · rcases hf with hf | ⟨_, hf⟩
        · linarith only [hop, hv, hf]
        · linarith only [hop', hf]
    · exact Or.inl ((mWindowCut_narrow f u r).1.trans (le_of_not_gt hcut))

private lemma mCorrected_far_hit (f : MFamily d) (v b : MCorner d)
    (F : MRow) (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hb : ¬ mNear v b) (he : mExterior f b)
    (R : Finset MRow) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (hFR : F ∈ R) (r : MRow) (hr : r ∈ R)
    (hm : r ∉ mCorrected f v F b) :
    499998 / 1000000 ≤ mValue f r b := by
  by_cases ho : r ∈ mLargeList f v b F (mWindowTable f b)
  · obtain ⟨s, hs, heq, hne⟩ := mCorrected_loss f v F b r hc ho hm
    have hsF := (mRepair_far f v F b s hb hs).1
    subst s
    exact (hne (hinj hr hFR heq)).elim
  · have hn : ¬ mChosen f v b F (mWindowTable f b) r :=
      fun h => ho ((mLargeList_ext f v b F (mWindowTable f b) he r).mpr h)
    apply le_trans (mWindowCut_narrow f b r).1
    apply le_of_not_gt
    intro h
    exact hn (Or.inr ⟨h, fun _ _ _ ht => (hb ht.1).elim⟩)

private lemma mTrace_of_hits (f : MFamily d) (v : MCorner d)
    (F g h : MRow) (i j : Fin d) (hij : i ≠ j)
    (hfg : F.1 ≠ g.1) (hfh : F.1 ≠ h.1) (hgh : g.1 ≠ h.1)
    (x y : ℝ) (hy : y ≤ x)
    (hd : 1 ≤ x + y) (hd' : x + y ≤ 125001 / 100000)
    (hdiff : x - y ≤ 25001 / 100000)
    (qF : mPanel x y (mValue f F v) (mValue f F (mFlip v i))
      (mValue f F (mFlip v j)) (mValue f F (mFlip (mFlip v i) j)))
    (qg : mPanel x y (mValue f g v) (mValue f g (mFlip v i))
      (mValue f g (mFlip v j)) (mValue f g (mFlip (mFlip v i) j)))
    (qh : mPanel x y (mValue f h v) (mValue f h (mFlip v i))
      (mValue f h (mFlip v j)) (mValue f h (mFlip (mFlip v i) j)))
    (hgu : 499998 / 1000000 ≤ mValue f g (mFlip v i))
    (hhu : -17 / 100 ≤ mValue f h (mFlip v i))
    (hhw : 495 / 1000 ≤ mValue f h (mFlip v j))
    (hz : 499998 / 1000000 ≤ mValue f F (mFlip (mFlip v i) j) ∨
      499998 / 1000000 ≤ mValue f g (mFlip (mFlip v i) j) ∨
      499998 / 1000000 ≤ mValue f h (mFlip (mFlip v i) j)) :
    mTrace f v F g h i j := by
  obtain ⟨hx, hx', hy₀, hy₁⟩ :=
    mPanel_long_position qh hy hd hd' hdiff hhu hhw
  obtain ⟨hhv, hhv', hhw', hhu', hhz, hhz'⟩ :=
    mPanel_long_h qh hx hx' hy₀ hy₁ hhu hhw
  obtain ⟨hgw, hgz, hgz', hgi⟩ :=
    mPanel_long_g qg hx hx' hy₀ hy₁ hgu
  have hfz : 499998 / 1000000 ≤ mValue f F (mFlip (mFlip v i) j) := by
    rcases hz with hz | hz | hz
    · exact hz
    · linarith only [hz, hgz']
    · linarith only [hz, hhz']
  have hy₂ : 4929 / 10000 ≤ y := by
    linarith only [hx, hdiff]
  obtain ⟨hfz', hfw, hfw', hfi, hfj, hfv⟩ :=
    mPanel_long_f qF hx hx' hy₂ hy₁ hfz
  refine ⟨hij, hfg, hfh, hgh, hfi, hfj, ?_, ?_, hhv, hhv',
    hfw, hfw', hgw, hhw, hhw', hfz, hfz', hgz, hgz', hhz, hhz', hfv⟩
  · unfold mRise
    linarith only [qg.quad.plane, hgi]
  · unfold mRise
    linarith only [hhv, hhu']

set_option maxHeartbeats 1200000 in
private lemma mCorrected_through (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hc : mSharp f) (R : Finset MRow)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (i j : Fin d) (hij : i ≠ j) (x y : ℝ) (hy : y ≤ x)
    (hq : ∀ r ∈ R, mPanel x y (mValue f r v)
      (mValue f r (mFlip v i)) (mValue f r (mFlip v j))
      (mValue f r (mFlip (mFlip v i) j)))
    (hpos : ∃ r ∈ R, 3 / 50 < mValue f r v)
    (heu : mExterior f (mFlip v i))
    (hew : mExterior f (mFlip v j))
    (hez : mExterior f (mFlip (mFlip v i) j)) :
    R ⊆ mCorrected f v F (mFlip v i) ∨
    R ⊆ mCorrected f v F (mFlip v j) ∨
    R ⊆ mCorrected f v F (mFlip (mFlip v i) j) := by
  classical
  let u := mFlip v i
  let w := mFlip v j
  let z := mFlip (mFlip v i) j
  have hnu : mNear v u := ⟨i, rfl⟩
  have hnw : mNear v w := ⟨j, rfl⟩
  have hnz : ¬ mNear v z := mNear_no_triangle (i := j) hnu
  have hc' := mSharp_coarse f hc
  by_contra hn
  have hfail : ∀ b : MCorner d, ¬ R ⊆ mCorrected f v F b →
      ∃ r ∈ R, r ∉ mCorrected f v F b := by
    intro b h
    by_contra h'
    apply h
    intro r hr
    by_contra hm
    exact h' ⟨r, hr, hm⟩
  obtain ⟨g, hg, hgu⟩ := hfail u (fun h => hn (Or.inl h))
  obtain ⟨t, ht, htw⟩ := hfail w (fun h => hn (Or.inr (Or.inl h)))
  obtain ⟨k, hk, hkz⟩ := hfail z (fun h => hn (Or.inr (Or.inr h)))
  have hkz₀ := (mCorrected_miss f v z F hc' hez k hkz).2 hnz
  have hd₀ : x + y ≤ 127 / 100 := by
    change 49 / 100 ≤ mValue f k (mFlip (mFlip v i) j) at hkz₀
    linarith only [hkz₀, mPanel_dist (mPanel_diagFlip (hq k hk))]
  have hrv : ∀ r ∈ R, mValue f r v ≤ 9 / 10 := by
    intro r hr
    linarith only [mPanel_dist (hq r hr), hd₀]
  have hFR : F ∈ R := by
    obtain ⟨r, hr, he⟩ := mFull_row R hcard hinj F.1
    by_cases heq : r = F
    · rwa [← heq]
    · linarith only [hF, hs, hrv r hr, mValue_opposite f v r F he heq]
  have hkz' := mCorrected_far_hit f v z F hc' hnz hez R hinj hFR k hk hkz
  change 499998 / 1000000 ≤ mValue f k (mFlip (mFlip v i) j) at hkz'
  have hd : x + y ≤ 125001 / 100000 := by
    linarith only [hkz', mPanel_dist (mPanel_diagFlip (hq k hk))]
  obtain ⟨hgu₀, hforceu⟩ :=
    mCorrected_near_hit f v u F hc' hnu heu g (hrv g hg) hgu
  obtain ⟨htw₀, hforcew⟩ :=
    mCorrected_near_hit f v w F hc' hnw hew t (hrv t ht) htw
  obtain ⟨hgu', hgv, hguu, hdiff⟩ :=
    mPanel_first_hit (hq g hg) hy hd hgu₀
  have htw' := mPanel_second_hit (hq t ht) hd hdiff htw₀
  have hgF : g.1 ≠ F.1 := by
    intro he
    have heq := hinj hg hFR he
    subst g
    have hfu := mLarge_first_bound f v u S F hs hF hc' hnu
    change mValue f F (mFlip v i) ≤ 134 / 1000 at hfu
    linarith only [hfu, hgu']
  have htF : t.1 ≠ F.1 := by
    intro he
    have heq := hinj ht hFR he
    subst t
    have hfw := mLarge_first_bound f v w S F hs hF hc' hnw
    change mValue f F (mFlip v j) ≤ 134 / 1000 at hfw
    linarith only [hfw, htw']
  have hlowu : ∀ r : MRow, r.1 ≠ F.1 →
      -17 / 100 ≤ mValue f r u := by
    intro r hr
    by_contra h
    exact hforceu (Or.inr ⟨hgv, hguu⟩) ⟨hnu, r, hr, lt_of_not_ge h⟩
  obtain ⟨h, hh, hhF, hhg⟩ := mThird_row R hcard hinj F g
  have hFg : F ≠ g := fun he => hgF (congrArg Prod.fst he.symm)
  have hFh : F ≠ h := fun he => hhF (congrArg Prod.fst he.symm)
  have hgh : g ≠ h := fun he => hhg (congrArg Prod.fst he.symm)
  have hR := mThree_rows_eq R hcard F g h hFR hg hh hFg hFh hgh
  have hpos' : 3 / 50 < mValue f g v ∨ 3 / 50 < mValue f h v := by
    obtain ⟨r, hr, hr'⟩ := hpos
    rw [hR] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with he | he | he
    · subst r
      linarith only [hF, hs, hr']
    · subst r
      exact Or.inl hr'
    · subst r
      exact Or.inr hr'
  have hhu := hlowu h hhF
  have hteq : t = h := by
    rw [hR] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with he | he | he
    · exact (htF (congrArg Prod.fst he)).elim
    · subst t
      have hgw : mValue f g w ≤ 667 / 1000 := by
        by_cases hv : mValue f g v ≤ 0
        · linarith only [mNeighbor_bound f hc' v w hnw g, hv]
        · have h₁ := mul_nonneg (sub_pos.mpr (hq g hg).quad.ylt).le
            (le_of_not_ge hv)
          by_contra h
          have h₂ := mul_lt_mul_of_pos_left (lt_of_not_ge h) (hq g hg).quad.ypos
          have h₃ := mul_le_mul_of_nonneg_left hgu' (hq g hg).quad.xpos.le
          have h₄ := mul_le_mul_of_nonneg_left hgv
            (show 0 ≤ x + y by linarith only [(hq g hg).quad.xpos,
              (hq g hg).quad.ypos])
          change y * (667 / 1000) < y * mValue f g (mFlip v j) at h₂
          linarith only [(hq g hg).quad.low, h₂, h₃, h₄,
            le_of_not_ge hv, (hq g hg).quad.xpos, (hq g hg).quad.ypos]
      have hhw : -17 / 100 ≤ mValue f h w := by
        by_contra h
        exact hforcew (Or.inr ⟨hgv, hgw⟩) ⟨hnw, _, hhF, lt_of_not_ge h⟩
      exact (mPanel_same_hit (hq g hg) (hq _ hh) hgv hgu' htw'
        hhu hhw hpos').elim
    · exact he
  subst t
  have hforce : mValue f h v ≤ 0 → -17 / 100 ≤ mValue f g w := by
    intro hv
    by_contra hn'
    exact hforcew (Or.inl (by linarith only [hv]))
      ⟨hnw, g, hgF, lt_of_not_ge hn'⟩
  have hlong : 1 ≤ x + y := by
    by_contra hn'
    exact mPanel_short_hit (hq g hg) (hq h hh) hy (le_of_not_ge hn')
      hdiff hgu' hhu htw' hpos' hforce
  have hz' : 499998 / 1000000 ≤ mValue f F z ∨
      499998 / 1000000 ≤ mValue f g z ∨
      499998 / 1000000 ≤ mValue f h z := by
    rw [hR] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with he | he | he
    · subst k
      exact Or.inl hkz'
    · subst k
      exact Or.inr (Or.inl hkz')
    · subst k
      exact Or.inr (Or.inr hkz')
  have htrace := mTrace_of_hits f v F g h i j hij (Ne.symm hgF)
    (Ne.symm hhF) (Ne.symm hhg) x y hy hlong hd hdiff
    (hq F hFR) (hq g hg) (hq h hh) hgu' hhu htw' hz'
  by_cases hdanger : mDanger f v F g h i j
  · exact htw (mCorrected_repair f v F w h
      (Or.inl ⟨i, j, g, rfl, htrace, hdanger⟩))
  · have hrepair : mRepair f v F z F :=
      Or.inr ⟨rfl, i, j, g, h, rfl, htrace, hdanger⟩
    have hkF : k = F := by
      rw [hR] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with he | he | he
      · exact he
      · subst k
        linarith only [hkz', htrace.gz₂]
      · subst k
        linarith only [hkz', htrace.hz₂]
    subst k
    exact hkz (mCorrected_repair f v F z F hrepair)

private def mTall (f : MFamily d) (R : Finset MRow) (b : MCorner d) : Prop :=
  ∃ r ∈ R, 49 / 100 ≤ mValue f r b

private lemma mTall_rows (f : MFamily d) (R : Finset MRow)
    (b : MCorner d) (r g h : MRow) (hR : R = {r, g, h})
    (ht : mTall f R b) :
    49 / 100 ≤ mValue f r b ∨ 49 / 100 ≤ mValue f g b ∨
      49 / 100 ≤ mValue f h b := by
  obtain ⟨s, hs, hs'⟩ := ht
  rw [hR] at hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with he | he | he
  · subst s
    exact Or.inl hs'
  · subst s
    exact Or.inr (Or.inl hs')
  · subst s
    exact Or.inr (Or.inr hs')

private lemma mTall_pair {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (ha : 49 / 100 ≤ a) (hb : 49 / 100 ≤ b) :
    734 / 1000 ≤ y := by
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_pos.mpr h.xlt).le
  have h₂ := mul_le_mul_of_nonneg_left hb h.xpos.le
  linarith only [h₁, h₂, mQuad_edge h]

private lemma mTall_opposite {x y a b c e : ℝ}
    (h : mQuad x y a b c e) (hxy : y ≤ x)
    (ha : -2 / 10 ≤ a) (he : 49 / 100 ≤ e) :
    y ≤ 3 / 10 := by
  have hb : -2 / 10 ≤ b := by
    linarith only [he, h.plane, (abs_le.mp h.vert).2]
  have h₁ := mul_le_mul_of_nonneg_left ha (sub_pos.mpr h.xlt).le
  have h₂ := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hxy)
  have h₃ := mul_le_mul_of_nonneg_left he h.ypos.le
  have h₄ : y * (a + e) = y * (b + c) := by rw [h.plane]
  linarith only [h.low, h₁, h₂, h₃, h₄]

private lemma mTall_top {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (ha : 49 / 100 ≤ a)
    (hx : 234 / 1000 ≤ x) (hy : 234 / 1000 ≤ y)
    (hd : x + y ≤ 798 / 1000) :
    b - a ≤ -(47 / 100) ∧ c - a ≤ -(47 / 100) ∧
      e < -(3 / 10) := by
  have h₁ := (abs_le.mp h.horiz).1
  have h₂ := (abs_le.mp h.vert).1
  have h₃ := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ b - a + 667 / 1000 by linarith only [h₁])
  have h₄ := mul_nonneg (sub_nonneg.mpr hy)
    (show 0 ≤ c - a + 667 / 1000 by linarith only [h₂])
  have h₅ : b - a + 667 / 1000 + (c - a + 667 / 1000) ≤
      19 / 100 := by
    linarith only [h.low, h₃, h₄, ha, hd]
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith only [h₁, h₂, h₅, h.plane, mQuad_dist h, hd]

private lemma mTall_right {x y a b c e : ℝ}
    (h : mQuad x y a b c e)
    (hx : 434 / 1000 ≤ x)
    (ha : a ≤ 0) (hb : 49 / 100 ≤ b) :
    c < 49 / 100 ∧ e < 49 / 100 := by
  have he : e < 49 / 100 := by
    by_contra hn
    have ht := mTall_pair (mQuad_swap (mQuad_flipX h)) hb
      (le_of_not_gt hn)
    linarith only [ht, hx]
  exact ⟨by linarith only [h.plane, ha, hb, he], he⟩

set_option maxHeartbeats 800000 in
private lemma mTall_layout {x y a b c e p u w z A B C E : ℝ}
    (hr : mQuad x y a b c e)
    (hg : mQuad x y p u w z)
    (hh : mQuad x y A B C E)
    (hxy : y ≤ x)
    (ha : 49 / 100 ≤ a)
    (hp : -2 / 10 ≤ p) (hp' : p < 0)
    (hA : -2 / 10 ≤ A) (hA' : A < 0)
    (hB : 49 / 100 ≤ b ∨ 49 / 100 ≤ u ∨ 49 / 100 ≤ B)
    (hC : 49 / 100 ≤ c ∨ 49 / 100 ≤ w ∨ 49 / 100 ≤ C)
    (hD : 49 / 100 ≤ e ∨ 49 / 100 ≤ z ∨ 49 / 100 ≤ E) :
    b - a ≤ -(47 / 100) ∧ c - a ≤ -(47 / 100) ∧
      (w < -(3 / 10) ∨ (u - p ≤ 4 / 10 ∧ C - A ≤ 0)) := by
  have hy : y ≤ 3 / 10 := by
    rcases hD with he | hz | hE
    · exact mTall_opposite hr hxy (by linarith only [ha]) he
    · exact mTall_opposite hg hxy hp hz
    · exact mTall_opposite hh hxy hA hE
  have hsum : 734 / 1000 ≤ x + y := by
    linarith only [ha, mQuad_dist hr]
  have hdiff : x - y ≤ 266 / 1000 := by
    rcases hB with hb | hu | hB
    · linarith only [hb, mQuad_dist (mQuad_flipX hr)]
    · linarith only [hu, mQuad_dist (mQuad_flipX hg)]
    · linarith only [hB, mQuad_dist (mQuad_flipX hh)]
  have hx : 434 / 1000 ≤ x := by linarith only [hy, hsum]
  have hx' : x ≤ 566 / 1000 := by linarith only [hy, hdiff]
  have hy' : 234 / 1000 ≤ y := by linarith only [hsum, hdiff]
  have hb : b < 49 / 100 := by
    by_contra hn
    linarith only [mTall_pair hr ha (le_of_not_gt hn), hy]
  have hc : c < 49 / 100 := by
    by_contra hn
    linarith only [mTall_pair (mQuad_swap hr) ha (le_of_not_gt hn), hx']
  have he : e < 49 / 100 := by
    linarith only [hr.plane, ha, hb, hc]
  have hB' := hB.resolve_left (not_le.mpr hb)
  have hC' := hC.resolve_left (not_le.mpr hc)
  have hD' := hD.resolve_left (not_le.mpr he)
  have hpair :
      (49 / 100 ≤ u ∧ 49 / 100 ≤ C ∧ 49 / 100 ≤ E) ∨
      (49 / 100 ≤ B ∧ 49 / 100 ≤ w ∧ 49 / 100 ≤ z) := by
    rcases hB' with hu | hB'
    · obtain ⟨hw, hz⟩ := mTall_right hg hx hp'.le hu
      exact Or.inl ⟨hu, hC'.resolve_left (not_le.mpr hw),
        hD'.resolve_left (not_le.mpr hz)⟩
    · obtain ⟨hC'', hE⟩ := mTall_right hh hx hA'.le hB'
      exact Or.inr ⟨hB', hC'.resolve_right (not_le.mpr hC''),
        hD'.resolve_right (not_le.mpr hE)⟩
  have hy'' : y ≤ 266 / 1000 := by
    rcases hpair with ⟨_, hC'', hE⟩ | ⟨_, hw, hz⟩
    · linarith only [mTall_pair (mQuad_flipY hh) hC'' hE]
    · linarith only [mTall_pair (mQuad_flipY hg) hw hz]
  have hx₀ : 468 / 1000 ≤ x := by linarith only [hsum, hy'']
  have hx₁ : x ≤ 532 / 1000 := by linarith only [hdiff, hy'']
  have htop := mTall_top hr ha (by linarith only [hx₀]) hy'
    (by linarith only [hx₁, hy''])
  refine ⟨htop.1, htop.2.1, ?_⟩
  have hx₂ : 234 / 1000 ≤ 1 - x := by linarith only [hx₁]
  have hd : 1 - x + y ≤ 798 / 1000 := by linarith only [hx₀, hy'']
  rcases hpair with ⟨hu, _, _⟩ | ⟨hB'', hw, _⟩
  · exact Or.inl (mTall_top (mQuad_flipX hg) hu hx₂ hy' hd).2.2
  · have hC'' := (mTall_top (mQuad_flipX hh) hB'' hx₂ hy' hd).2.2
    right
    constructor
    · linarith only [hg.plane, hw, mQuad_dist (mQuad_diagFlip hg), hsum]
    · linarith only [hC'', hA]

private lemma mTall_neighbor {x y a b c e p u w z A B C E : ℝ}
    (hr : mQuad x y a b c e)
    (hF : mQuad x y p u w z)
    (hg : mQuad x y A B C E)
    (hxy : y ≤ x) (hd : x + y ≤ 127 / 100)
    (ha : 49 / 100 ≤ a) (hA : A ≤ -(74 / 100))
    (hmono : p ≤ w)
    (hB : 49 / 100 ≤ b ∨ 49 / 100 ≤ u ∨ 49 / 100 ≤ B) :
    False := by
  have hx : 367 / 1000 ≤ x := by
    linarith only [ha, mQuad_dist hr, hxy]
  rcases hB with hb | hu | hB
  · linarith only [mTall_pair hr ha hb, hxy, hd]
  · have h₁ := mul_le_mul_of_nonneg_left hmono hF.ypos.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hF.horiz).2
      (sub_pos.mpr hF.xlt).le
    linarith only [hF.low, h₁, h₂, hu, hx]
  · linarith only [hA, hB, (abs_le.mp hg.horiz).2]

private lemma mTrace_axis (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F g h r : MRow) (i j k : Fin d)
    (hF : mValue f F v = -S)
    (hbound : ∀ t : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f t x)
    (ht : mTrace f v F g h i j)
    (he : r.1 = F.1) (hne : r ≠ F)
    (hr : mRise f (mFlip (mFlip v i) j) r k ≤ -(47 / 100)) :
    k ≠ i ∧ k ≠ j ∧
      -(3 / 10) ≤ mValue f g (mFlip (mFlip (mFlip v i) j) k) ∧
      ((mRise f (mFlip (mFlip v i) j) g k ≤ 4 / 10 ∨
        mRise f (mFlip (mFlip v i) j) h k ≤ 0) →
        mObstacle f v F g h k) := by
  have hgain : 47 / 100 ≤ mRise f (mFlip (mFlip v i) j) F k := by
    linarith only [hr, mRise_opposite f (mFlip (mFlip v i) j) r F he hne k]
  have hsame : mFlip (mFlip v i) j k = v k := by
    by_contra hn
    linarith only [hgain, mRise_neg f v (mFlip (mFlip v i) j) F k hn,
      mRise_nonneg f v S F hF hbound k]
  have hki : k ≠ i := by
    intro heq
    subst k
    cases hv : v i <;> simp [mFlip, ht.distinct, hv] at hsame
  have hkj : k ≠ j := by
    intro heq
    subst k
    cases hv : v j <;> simp [mFlip, Ne.symm ht.distinct, hv] at hsame
  have hmove : ∀ t : MRow,
      mRise f (mFlip (mFlip v i) j) t k = mRise f v t k :=
    fun t => mRise_eq f v _ t k hsame
  refine ⟨hki, hkj, ?_, ?_⟩
  · have h₁ := hmove g
    have h₂ := mRise_eq f v (mFlip v j) g k (by simp [mFlip, hkj])
    have h₃ : -S ≤ mValue f g (mFlip (mFlip v j) k) :=
      hbound g _ (cornerVec_mem_unitCube _)
    unfold mRise at h₁ h₂
    linarith only [h₁, h₂, h₃, ht.gw, ht.gz₁, ht.fv, hF]
  · intro hcase
    rw [hmove F] at hgain
    rw [hmove g, hmove h] at hcase
    exact ⟨hgain, hcase⟩

set_option maxHeartbeats 1000000 in
private lemma mRepair_lost_impossible (f : MFamily d) (v b : MCorner d)
    (S : ℝ) (F : MRow) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (R : Finset MRow) (hcard : R.card = 3)
    (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (i j : Fin d) (hij : i ≠ j) (x y : ℝ) (hxy : y ≤ x)
    (hq : ∀ r ∈ R, mQuad x y (mValue f r b)
      (mValue f r (mFlip b i)) (mValue f r (mFlip b j))
      (mValue f r (mFlip (mFlip b i) j)))
    (hne : mFlip b j ≠ v)
    (hB : mTall f R (mFlip b i))
    (hC : mTall f R (mFlip b j))
    (hD : mTall f R (mFlip (mFlip b i) j))
    (r s : MRow) (hr : r ∈ R)
    (hs : mRepair f v F b s) (he : r.1 = s.1) (hrs : r ≠ s) :
    False := by
  have hd : x + y ≤ 127 / 100 := by
    obtain ⟨t, ht, ht'⟩ := hD
    linarith only [ht', mQuad_dist (mQuad_diagFlip (hq t ht))]
  have ha : 49 / 100 ≤ mValue f r b := by
    linarith only [(mRepair_info f v F b s hs).2.1,
      mValue_opposite f b r s he hrs]
  have hmem : ∀ t : MRow, mValue f t b < 0 → t ∈ R := by
    intro t ht
    obtain ⟨p, hp, hp'⟩ := mFull_row R hcard hinj t.1
    by_cases heq : p = t
    · rwa [← heq]
    · linarith only [ht, mValue_opposite f b p t hp' heq,
        mQuad_dist (hq p hp), hd]
  have hthree : ∀ g h : MRow, mValue f g b < 0 → mValue f h b < 0 →
      g.1 ≠ h.1 → g ∈ R ∧ h ∈ R ∧ R = {r, g, h} := by
    intro g h hg hh hgh
    have hgR := hmem g hg
    have hhR := hmem h hh
    have hrg : r ≠ g := by
      intro heq
      subst g
      linarith only [ha, hg]
    have hrh : r ≠ h := by
      intro heq
      subst h
      linarith only [ha, hh]
    exact ⟨hgR, hhR, mThree_rows_eq R hcard r g h hr hgR hhR hrg hrh
      (fun heq => hgh (congrArg Prod.fst heq))⟩
  rcases hs with ⟨k, l, g, hb, ht, _⟩ | ⟨hsF, k, l, g, h, hb, ht, hsafe⟩
  · subst b
    obtain ⟨hfR, hgR, hR⟩ := hthree F g ht.fw₂
      (by linarith only [ht.gw]) ht.fg
    have hmono := mNeighbor_increase f v (mFlip v l) S F hF hbound
      ⟨l, rfl⟩ j hne
    exact mTall_neighbor (hq r hr) (hq F hfR) (hq g hgR)
      hxy hd ha (by linarith only [ht.gw]) hmono (mTall_rows f R _ r F g hR hB)
  · subst s
    subst b
    obtain ⟨hgR, hhR, hR⟩ := hthree g h ht.gz₂ ht.hz₂ ht.gh
    obtain ⟨hi, hj, hcases⟩ := mTall_layout (hq r hr) (hq g hgR)
      (hq h hhR) hxy ha ht.gz₁ ht.gz₂ ht.hz₁ ht.hz₂
      (mTall_rows f R _ r g h hR hB)
      (mTall_rows f R _ r g h hR hC)
      (mTall_rows f R _ r g h hR hD)
    obtain ⟨hik, hil, _, hoi⟩ :=
      mTrace_axis f v S F g h r k l i hF hbound ht he hrs hi
    obtain ⟨hjk, hjl, hlow, hoj⟩ :=
      mTrace_axis f v S F g h r k l j hF hbound ht he hrs hj
    rcases hcases with hbad | ⟨hgi, hhj⟩
    · exact (not_lt_of_ge hlow) hbad
    · exact hsafe ⟨i, j, hij, hik, hil, hjk, hjl,
        hoi (Or.inl hgi), hoj (Or.inr hhj)⟩

set_option maxHeartbeats 1000000 in
private lemma mCorrected_tall (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (R : Finset MRow) (q : MPoint d)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (hq : q ∈ unitCube d) (hdim : (mMoving q).card = 2)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0)
    (hext : ∀ b, mFits q b → mExterior f b)
    (hv : ¬ mFits q v)
    (hfail : ∀ b, mFits q b → ∃ r ∈ R, r ∉ mCorrected f v F b)
    (b : MCorner d) (hb : mFits q b) :
    mTall f R b := by
  obtain ⟨g, hg, hm⟩ := hfail b hb
  by_cases ht : 49 / 100 ≤ mValue f g b
  · exact ⟨g, hg, ht⟩
  exfalso
  have hnear : mNear v b := by
    by_contra hn
    exact ht ((mCorrected_miss f v b F hc (hext b hb) g hm).2 hn)
  have hcut : mValue f g b < mCut f b (mWindowTable f b) g := by
    linarith only [ht, (mCut_bounds f b (mWindowTable f b) g).1]
  have hmiss : ¬ mChosen f v b F (mWindowTable f b) g := by
    intro h
    have hmem := (mLargeList_ext f v b F (mWindowTable f b)
      (hext b hb) g).mpr h
    obtain ⟨s, hs', he, hne⟩ := mCorrected_loss f v F b g hc hmem hm
    linarith only [ht, (mRepair_info f v F b s hs').2.1,
      mValue_opposite f b g s he hne]
  have hfar : ∀ c, mFits q c → c ≠ b → ¬ mNear v c := by
    intro c hc' hne hn
    exact hne (mNear_unique_on_face q v c b hv hc' hb hn hnear)
  have hne : ∀ c, mFits q c → c ≠ v := by
    intro c hc' he
    subst c
    exact hv hc'
  obtain ⟨i, j, hij, hfree⟩ := Finset.card_eq_two.mp hdim
  have hi : i ∈ mMoving q := by simp [hfree]
  have hj : j ∈ mMoving q := by simp [hfree]
  have hu := mFits_flip hb hi
  have hw := mFits_flip hb hj
  have hz := mFits_flip hu hj
  have hzb := mDouble_flip_ne b i j hij
  have hquad := fun r hr =>
    mSquare_quad f hc q hq b hb i j hij hfree r (hsub r hr)
  have hd : mWeight q b i + mWeight q b j ≤ 127 / 100 := by
    obtain ⟨r, hr, hr'⟩ := hfail _ hz
    have h₁ := (mCorrected_miss f v _ F hc (hext _ hz) r hr').2
      (hfar _ hz hzb)
    linarith only [h₁, mQuad_dist (mQuad_diagFlip (hquad r hr))]
  have hFR : F ∈ R := by
    obtain ⟨r, hr, he⟩ := mFull_row R hcard hinj F.1
    by_cases heq : r = F
    · rwa [← heq]
    · have hfa := mLarge_first_bound f v b S F hs hF hc hnear
      linarith only [hfa, hd, mQuad_dist (hquad r hr),
        mValue_opposite f b r F he heq]
  have hhigh : ∀ c, mFits q c → c ≠ b → mHigh f R c := by
    intro c hc' hne'
    obtain ⟨r, hr, hr'⟩ := hfail c hc'
    have ht' := mCorrected_far_hit f v c F hc (hfar c hc' hne')
      (hext c hc') R hinj hFR r hr hr'
    exact ⟨r, hr, by linarith only [ht']⟩
  exact mPriority_impossible f v b (mFlip b i) (mFlip b j)
    (mFlip (mFlip b i) j) S F hs hF hc R hcard hinj
    (mWeight q b i) (mWeight q b j) hquad
    (mNeighbor_increase f v b S F hF hbound hnear i (hne _ hu))
    (mNeighbor_increase f v b S F hF hbound hnear j (hne _ hw))
    (hhigh _ hu (mFlip_ne b i)) (hhigh _ hw (mFlip_ne b j))
    (hhigh _ hz hzb) (mWindowTable f b) g hg hcut hmiss

private lemma mCorrected_avoiding (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : mSharp f) (R : Finset MRow) (q : MPoint d)
    (hcard : R.card = 3) (hinj : Set.InjOn Prod.fst (R : Set MRow))
    (hq : q ∈ unitCube d) (hdim : (mMoving q).card = 2)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0)
    (hext : ∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0)
    (hv : ¬ mFits q v) :
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧ R ⊆ mCorrected f v F b := by
  classical
  by_contra hn
  have hc' := mSharp_coarse f hc
  have hne : ∀ b, mFits q b → b ≠ v := by
    intro b hb he
    subst b
    exact hv hb
  have he : ∀ b, mFits q b → mExterior f b := by
    intro b hb
    obtain ⟨r, _, hr⟩ := hext b hb
    exact ⟨r, hr⟩
  have hfail : ∀ b, mFits q b → ∃ r ∈ R, r ∉ mCorrected f v F b := by
    intro b hb
    by_contra h
    apply hn
    refine ⟨b, hne b hb, hb, ?_⟩
    intro r hr
    by_contra hm
    exact h ⟨r, hr, hm⟩
  have htall := mCorrected_tall f v S F hs hF hbound hc' R q
    hcard hinj hq hdim hsub he hv hfail
  obtain ⟨b, _, hb, hserved⟩ :=
    mAvoiding_windows f v S F hs hF hbound hc (mWindowTable f)
      (mWindowTable_safe f v) R q hcard hinj hq hdim hsub hv
  obtain ⟨r, hr, hm⟩ := hfail b hb
  have hold := (mLargeList_ext f v b F (mWindowTable f b) (he b hb) r).mpr
    (hserved r hr)
  obtain ⟨s, hs', heq, hrs⟩ := mCorrected_loss f v F b r hc' hold hm
  obtain ⟨i, j, hij, hfree, horder⟩ :
      ∃ i j : Fin d, i ≠ j ∧ mMoving q = {i, j} ∧
        mWeight q b j ≤ mWeight q b i := by
    obtain ⟨i, j, hij, hfree⟩ := Finset.card_eq_two.mp hdim
    rcases le_total (mWeight q b j) (mWeight q b i) with h | h
    · exact ⟨i, j, hij, hfree, h⟩
    · exact ⟨j, i, Ne.symm hij, hfree.trans (Finset.pair_comm _ _), h⟩
  have hi : i ∈ mMoving q := by simp [hfree]
  have hj : j ∈ mMoving q := by simp [hfree]
  have hu := mFits_flip hb hi
  have hw := mFits_flip hb hj
  have hz := mFits_flip hu hj
  exact mRepair_lost_impossible f v b S F hF hbound R hcard hinj
    i j hij (mWeight q b i) (mWeight q b j) horder
    (fun t ht => mSquare_quad f hc' q hq b hb i j hij hfree t (hsub t ht))
    (hne _ hw) (htall _ hu) (htall _ hw) (htall _ hz)
    r s hr hs' heq hrs

private lemma mCorrected_rules (f : MFamily d) (v : MCorner d)
    (S : ℝ) (F : MRow) (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : mSharp f) :
    mRules f v S F (mCorrected f v F) := by
  have hc' := mSharp_coarse f hc
  constructor
  · intro b _
    exact mCorrected_possible f v S F hs hF hbound hc' b
  · intro b _ he r hm
    exact mCorrected_miss f v b F hc' he r hm
  · intro u hu
    have hfu := mLarge_first_bound f v u S F hs hF hc' hu
    apply mCorrected_keep_near f v u F hc' hu F (by linarith only [hF, hs])
    by_cases he : mExterior f u
    · exact (mLargeList_ext f v u F (mWindowTable f u) he F).mpr
        (mChosen_low f v u F (mWindowTable f u) F hc' (by linarith only [hfu]))
    · exact (mLargeList_int f v u F (mWindowTable f u) he hu F).mpr
        ⟨by linarith only [hF, hs], by linarith only [hfu]⟩
  · intro h
    exact (not_lt_of_ge h hs).elim
  · intro h
    exact (not_lt_of_ge h hs).elim
  · intro h
    exact (not_lt_of_ge h hs).elim
  · intro _ u hu g hg hm
    exact mLargeList_miss f v u F hc' (mWindowTable f u) hu g hg
      (fun h => hm (mCorrected_keep_near f v u F hc' hu g hg h))
  · intro R q hcard hinj hq hdim hsub hext hcase
    by_cases hv : mFits q v
    · have hpos := hcase.resolve_left (not_not.mpr hv)
      rw [mTau, if_neg (not_le.mpr hs)] at hpos
      obtain ⟨i, j, hij, hfree, horder⟩ :
          ∃ i j : Fin d, i ≠ j ∧ mMoving q = {i, j} ∧
            mWeight q v j ≤ mWeight q v i := by
        obtain ⟨i, j, hij, hfree⟩ := Finset.card_eq_two.mp hdim
        rcases le_total (mWeight q v j) (mWeight q v i) with h | h
        · exact ⟨i, j, hij, hfree, h⟩
        · exact ⟨j, i, Ne.symm hij, hfree.trans (Finset.pair_comm _ _), h⟩
      have hi : i ∈ mMoving q := by simp [hfree]
      have hj : j ∈ mMoving q := by simp [hfree]
      have hu := mFits_flip hv hi
      have hw := mFits_flip hv hj
      have hz := mFits_flip hu hj
      have he : ∀ b, mFits q b → mExterior f b := by
        intro b hb
        obtain ⟨r, _, hr⟩ := hext b hb
        exact ⟨r, hr⟩
      rcases mCorrected_through f v S F hs hF hc R hcard hinj i j hij
          (mWeight q v i) (mWeight q v j) horder
          (fun r hr => mSquare_panel f hc q hq v hv i j hij hfree r (hsub r hr))
          hpos (he _ hu) (he _ hw) (he _ hz) with h | h | h
      · exact ⟨_, mFlip_ne v i, hu, h⟩
      · exact ⟨_, mFlip_ne v j, hw, h⟩
      · exact ⟨_, mDouble_flip_ne v i j hij, hz, h⟩
    · exact mCorrected_avoiding f v S F hs hF hbound hc R q
        hcard hinj hq hdim hsub hext hv

private lemma mAdjust_windows (f : MFamily d) (hn : IsNormalizedSlabCube f)
    (hc : mSharp f) (v : MCorner d) (S : ℝ) (F : MRow)
    (hs : 8 / 15 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x) :
    ∃ P : MCorner d → Finset MRow, mRules f v S F P := by
  exact ⟨mCorrected f v F, mCorrected_rules f v S F hs hF hbound hc⟩

private lemma mLarge_square_input :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 3000 ∧
      ∀ {d : ℕ} (f : MFamily d), IsNormalizedSlabCube f →
        (∀ i j, |slabCoeff f i j| ≤ 2 / 3 + η) →
        ∀ (v : MCorner d) (S : ℝ) (F : MRow), 8 / 15 < S →
          mValue f F v = -S →
          (∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x) →
          ∃ P : MCorner d → Finset MRow, mRules f v S F P := by
  refine ⟨1 / 3000000000, by norm_num, by norm_num, ?_⟩
  intro d f hn hc v S F hs hF hbound
  have hsharp : mSharp f := by
    intro i j
    linarith only [hc i j]
  exact mAdjust_windows f hn hsharp v S F hs hF hbound

private lemma mMargin_inputs :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 3000 ∧
      ∀ {d : ℕ} (f : MFamily d), IsNormalizedSlabCube f →
        (∀ i j, |slabCoeff f i j| ≤ 2 / 3 + η) →
        ∀ (v : MCorner d) (S : ℝ) (F : MRow), 0 < S →
          mValue f F v = -S →
          (∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x) →
          (S ≤ 8 / 15 → ∀ u, mNear v u → ∃ T, mSmallNeighbor f v S F u T) ∧
          (8 / 15 < S → ∃ P : MCorner d → Finset MRow, mRules f v S F P) := by
  obtain ⟨η, hη, hη', hlarge⟩ := mLarge_square_input
  refine ⟨η, hη, hη', ?_⟩
  intro d f hn hc v S F hS hF hbound
  have hc' : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000 := by
    intro i j
    linarith only [hc i j, hη']
  constructor
  · intro _
    exact mSmall_neighbor_exists f hn v S F hS hF hbound hc'
  · intro hs
    exact hlarge f hn hc v S F hs hF hbound

private lemma mVariable_margin :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 3000 ∧
      ∀ {d : ℕ} (f : MFamily d), IsNormalizedSlabCube f →
        (∀ i j, |slabCoeff f i j| ≤ 2 / 3 + η) →
        ∀ (v : MCorner d) (S : ℝ) (F : MRow), 0 < S →
          mValue f F v = -S →
          (∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x) →
          ∃ P : MCorner d → Finset MRow, mRules f v S F P := by
  obtain ⟨η, hη, hη', hinput⟩ := mMargin_inputs
  refine ⟨η, hη, hη', ?_⟩
  intro d f hn hc v S F hS hF hbound
  obtain ⟨hsmall, hlarge⟩ := hinput f hn hc v S F hS hF hbound
  by_cases hs : S ≤ 8 / 15
  · have hc' : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000 := by
      intro i j
      linarith only [hc i j, hη']
    exact mSmall_rules f v S F hS hs hF hbound hc' (hsmall hs)
  · exact hlarge (lt_of_not_ge hs)

private lemma mOther_row (f : MFamily d) (v : MCorner d)
    (F g : MRow) (S : ℝ) (hS : 0 < S)
    (hF : mValue f F v = -S) (hg : mValue f g v ≤ 3 / 50)
    (hne : g ≠ F) : g.1 ≠ F.1 := by
  rcases F with ⟨i, s⟩
  rcases g with ⟨j, t⟩
  intro he
  change j = i at he
  subst j
  cases s <;> cases t
  · exact hne rfl
  · change f i (cornerVec v) = -S at hF
    change 1 - f i (cornerVec v) ≤ 3 / 50 at hg
    linarith
  · change 1 - f i (cornerVec v) = -S at hF
    change f i (cornerVec v) ≤ 3 / 50 at hg
    linarith
  · exact hne rfl

private lemma mPositive_other_row (f : MFamily d) (v u : MCorner d)
    (F r : MRow) (S : ℝ) (hS : 0 < S)
    (hF : mValue f F v = -S)
    (hr : 0 < mValue f r v) (hru : mValue f r u < 0)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (hu : mNear v u) : r.1 ≠ F.1 := by
  obtain ⟨j, rfl⟩ := hu
  have h := (abs_le.mp (mEdge_bound f hc r v j)).1
  have hne : r ≠ F := by
    intro he
    subst r
    linarith
  rcases F with ⟨i, s⟩
  rcases r with ⟨k, t⟩
  intro he
  change k = i at he
  subst k
  cases s <;> cases t
  · exact hne rfl
  · change f i (cornerVec v) = -S at hF
    change -(667 / 1000 : ℝ) ≤
      mValue f (i, true) (mFlip v j) - (1 - f i (cornerVec v)) at h
    linarith
  · change 1 - f i (cornerVec v) = -S at hF
    change -(667 / 1000 : ℝ) ≤
      mValue f (i, false) (mFlip v j) - f i (cornerVec v) at h
    linarith
  · exact hne rfl

private lemma mSum_eval (f : MFamily d) (R : Finset MRow) (x : MPoint d) :
    (∑ r ∈ R, mHeight f r) x = ∑ r ∈ R, mHeight f r x := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert r R hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]
    change mHeight f r x + (∑ s ∈ R, mHeight f s) x = _
    rw [ih]

private lemma mSum_corner (f : MFamily d) (R : Finset MRow) (b : MCorner d) :
    (∑ r ∈ R, mHeight f r) (cornerVec b) = ∑ r ∈ R, mValue f r b :=
  mSum_eval f R (cornerVec b)

private lemma mSmall_targets (f : MFamily d) (v : MCorner d) (S : ℝ)
    (F : MRow) (P : MCorner d → Finset MRow)
    (hS : 0 < S) (hF : mValue f F v = -S) (hs : S ≤ 8 / 15)
    (rules : mRules f v S F P)
    (p : MPoint d) (hp : p ∈ slabCubeBody f) (hv : mFits p v)
    (R : Finset MRow) (ha : ∀ r ∈ R, mHeight f r p = 0)
    (hsmall : ∀ r ∈ R, mValue f r v ≤ 0) :
    ∃ b : MCorner d, b ≠ v ∧ mFits p b ∧ R ⊆ P b := by
  classical
  have hpne : p ≠ cornerVec v := by
    intro he
    apply mMaximizer_outside f v S hS F hF
    rwa [← he]
  by_cases hz : ∃ r ∈ R, mValue f r v = 0
  · obtain ⟨r, hr, he⟩ := hz
    have hle : mHeight f r p ≤ mHeight f r (cornerVec v) := by
      change mHeight f r p ≤ mValue f r v
      rw [ha r hr, he]
    obtain ⟨i, hi, hu⟩ := mAffine_nonincreasing_neighbor
      (mHeight f r) p hp.1 v hpne hle
    change mValue f r (mFlip v i) ≤ mValue f r v at hu
    refine ⟨mFlip v i, mFlip_ne v i, mFits_flip_of_ne hv hi, ?_⟩
    intro g hg
    exact rules.small_zero hs _ ⟨i, rfl⟩ r he (hu.trans he.le) g (hsmall g hg)
  have hneg : ∀ r ∈ R, mValue f r v < 0 := by
    intro r hr
    exact lt_of_le_of_ne (hsmall r hr) (fun he => hz ⟨r, hr, he⟩)
  by_cases hex : ∃ g ∈ R, g ≠ F
  · obtain ⟨g, hg, hgF⟩ := hex
    have hg₀ := hneg g hg
    have hg' : g.1 ≠ F.1 :=
      mOther_row f v F g S hS hF (by linarith) hgF
    let a := -mValue f g v
    let A : MHeight d := S • mHeight f g - a • mHeight f F
    have ha0 : 0 < a := neg_pos.mpr hg₀
    have hAv : A (cornerVec v) = 0 := by
      change S * mValue f g v - a * mValue f F v = 0
      rw [hF]
      dsimp [a]
      ring
    have hAp : A p ≤ A (cornerVec v) := by
      rw [hAv]
      change S * mHeight f g p - a * mHeight f F p ≤ 0
      rw [ha g hg, mul_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg ha0.le (mHeight_nonneg f hp F))
    obtain ⟨i, hi, hu⟩ := mAffine_nonincreasing_neighbor A p hp.1 v hpne hAp
    let u := mFlip v i
    have hnear : mNear v u := ⟨i, rfl⟩
    rw [hAv] at hu
    change S * mValue f g u - a * mValue f F u ≤ 0 at hu
    have hserve : g ∈ P u := by
      apply rules.small_negative hs u hnear g hg₀
      by_cases h : 0 < mValue f F u
      · exact Or.inl h
      · right
        left
        by_contra hh
        have h₁ := mul_pos hS (lt_of_not_ge hh)
        have h₂ := mul_nonpos_of_nonneg_of_nonpos ha0.le (le_of_not_gt h)
        linarith
    refine ⟨u, mFlip_ne v i, mFits_flip_of_ne hv hi, ?_⟩
    intro r hr
    by_cases hrF : r = F
    · rw [hrF]
      exact rules.first u hnear
    by_cases hrg : r = g
    · rw [hrg]
      exact hserve
    have hr' : r.1 ≠ F.1 :=
      mOther_row f v F r S hS hF (by linarith [hneg r hr]) hrF
    have hdiff : r.1 ≠ g.1 := by
      intro he
      exact hrg (mActive_injective f p R ha hr hg he)
    exact rules.small_pair hs u hnear r g hr' hg' hdiff (hneg r hr) hg₀
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ cornerVec v i := by
      by_contra h
      apply hpne
      funext j
      by_contra hj
      exact h ⟨j, hj⟩
    refine ⟨mFlip v i, mFlip_ne v i, mFits_flip_of_ne hv hi, ?_⟩
    intro r hr
    have he : r = F := by
      by_contra h
      exact hex ⟨r, hr, h⟩
    rw [he]
    exact rules.first _ ⟨i, rfl⟩

private lemma mLarge_sum_bound (f : MFamily d) (v u : MCorner d)
    (S : ℝ) (F : MRow) (P : MCorner d → Finset MRow)
    (hs : 8 / 15 < S) (rules : mRules f v S F P)
    (hu : mNear v u) (B : Finset MRow) (hB : B.card ≤ 2)
    (hother : ∀ r ∈ B, r.1 ≠ F.1)
    (hsmall : ∀ r ∈ B, mValue f r v ≤ 3 / 50)
    (hmiss : ¬ B ⊆ P u) :
    329 / 1000 ≤ ∑ r ∈ B, mValue f r u := by
  classical
  obtain ⟨g, hg, hgu⟩ : ∃ g ∈ B, g ∉ P u := by
    by_contra h
    apply hmiss
    intro g hg
    by_contra hgu
    exact h ⟨g, hg, hgu⟩
  obtain ⟨h₁, _, _, h₂⟩ := rules.large_miss hs u hu g (hsmall g hg) hgu
  rw [← Finset.add_sum_erase B (fun r => mValue f r u) hg]
  have hcard : (B.erase g).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hg]
    omega
  by_cases hne : (B.erase g).Nonempty
  · obtain ⟨h, hh⟩ := hne
    have he : B.erase g = {h} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · intro hr
        exact Finset.card_le_one.mp hcard r hr h hh
      · intro he
        rwa [he]
    rw [he, Finset.sum_singleton]
    exact h₂ h (hother h (Finset.mem_erase.mp hh).2)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, add_zero]
    exact h₁

private lemma mLarge_targets (f : MFamily d) (v : MCorner d) (S : ℝ)
    (F : MRow) (P : MCorner d → Finset MRow)
    (hS : 0 < S) (hF : mValue f F v = -S) (hs : 8 / 15 < S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (rules : mRules f v S F P)
    (p : MPoint d) (hp : p ∈ slabCubeBody f) (hv : mFits p v)
    (R : Finset MRow) (ha : ∀ r ∈ R, mHeight f r p = 0)
    (hsmall : ∀ r ∈ R, mValue f r v ≤ 3 / 50) :
    ∃ b : MCorner d, b ≠ v ∧ mFits p b ∧ R ⊆ P b := by
  classical
  have hpne : p ≠ cornerVec v := by
    intro he
    apply mMaximizer_outside f v S hS F hF
    rwa [← he]
  let B := R.erase F
  have hsub : B ⊆ R := Finset.erase_subset _ _
  have hother : ∀ r ∈ B, r.1 ≠ F.1 := by
    intro r hr
    exact mOther_row f v F r S hS hF (hsmall r (hsub hr))
      (Finset.mem_erase.mp hr).1
  have hB : B.card ≤ 2 := by
    have hinj := mActive_injective f p B (fun r hr => ha r (hsub hr))
    have he := Finset.card_image_of_injOn hinj
    have him : B.image Prod.fst ⊆ (Finset.univ : Finset (Fin 3)).erase F.1 := by
      intro i hi
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_erase.mpr ⟨hother r hr, Finset.mem_univ _⟩
    rw [← he]
    apply le_trans (Finset.card_le_card him)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  let Z : MHeight d := ∑ r ∈ B, mHeight f r
  have hZp : Z p = 0 := by
    dsimp [Z]
    rw [mSum_eval]
    exact Finset.sum_eq_zero fun r hr => ha r (hsub hr)
  have hcard : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB
  have hZv₁ : -2 * S ≤ Z (cornerVec v) := by
    dsimp [Z]
    rw [mSum_eval]
    calc
      -2 * S ≤ (B.card : ℝ) * (-S) := by nlinarith
      _ = ∑ _r ∈ B, -S := by simp
      _ ≤ ∑ r ∈ B, mHeight f r (cornerVec v) :=
        Finset.sum_le_sum fun r _ => hbound r _ (cornerVec_mem_unitCube v)
  have hZv₂ : Z (cornerVec v) ≤ 3 / 25 := by
    dsimp [Z]
    rw [mSum_corner]
    calc
      ∑ r ∈ B, mValue f r v ≤ ∑ _r ∈ B, (3 / 50 : ℝ) :=
        Finset.sum_le_sum fun r hr => hsmall r (hsub hr)
      _ = (B.card : ℝ) * (3 / 50) := by simp
      _ ≤ 3 / 25 := by linarith
  let c : ℝ := if 0 ≤ Z (cornerVec v) then 0 else -Z (cornerVec v) / S
  have hc₀ : 0 ≤ c := by
    unfold c
    split
    · exact le_rfl
    · rename_i h
      exact div_nonneg (neg_nonneg.mpr (le_of_not_ge h)) hS.le
  have hc₂ : c ≤ 2 := by
    unfold c
    split
    · norm_num
    · rw [div_le_iff₀ hS]
      linarith
  let A : MHeight d := Z - c • mHeight f F
  have hAv : A (cornerVec v) = max 0 (Z (cornerVec v)) := by
    change Z (cornerVec v) - c * mValue f F v = _
    rw [hF]
    unfold c
    split
    · rename_i h
      rw [max_eq_right h]
      ring
    · rename_i h
      rw [max_eq_left (le_of_not_ge h)]
      have he := div_mul_cancel₀ (-Z (cornerVec v)) hS.ne'
      linarith
  have hAp : A p ≤ A (cornerVec v) := by
    rw [hAv]
    change Z p - c * mHeight f F p ≤ _
    rw [hZp, zero_sub]
    exact le_trans (neg_nonpos.mpr (mul_nonneg hc₀ (mHeight_nonneg f hp F)))
      (le_max_left _ _)
  obtain ⟨i, hi, hAu⟩ := mAffine_nonincreasing_neighbor A p hp.1 v hpne hAp
  let u := mFlip v i
  have hu : mNear v u := ⟨i, rfl⟩
  refine ⟨u, mFlip_ne v i, mFits_flip_of_ne hv hi, ?_⟩
  have hserve : B ⊆ P u := by
    by_contra hm
    have hZu : 329 / 1000 ≤ Z (cornerVec u) := by
      dsimp [Z]
      rw [mSum_corner]
      exact mLarge_sum_bound f v u S F P hs rules hu B hB hother
        (fun r hr => hsmall r (hsub hr)) hm
    have hFu : mValue f F u ≤ 667 / 1000 - S := by
      have h := (abs_le.mp (mEdge_bound f hc F v i)).2
      change mValue f F u - mValue f F v ≤ 667 / 1000 at h
      linarith
    rw [hAv] at hAu
    change Z (cornerVec u) - c * mValue f F u ≤ max 0 (Z (cornerVec v)) at hAu
    by_cases h : 0 ≤ Z (cornerVec v)
    · have hcz : c = 0 := if_pos h
      rw [hcz, max_eq_right h] at hAu
      linarith
    · rw [max_eq_left (le_of_not_ge h)] at hAu
      have hFu' : mValue f F u ≤ 401 / 3000 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hFu' hc₀
      linarith
  intro r hr
  by_cases he : r = F
  · rw [he]
    exact rules.first u hu
  · exact hserve (Finset.mem_erase.mpr ⟨he, hr⟩)

private lemma mThrough_edge (f : MFamily d) (v : MCorner d) (S : ℝ)
    (F : MRow) (P : MCorner d → Finset MRow)
    (hS : 0 < S) (hF : mValue f F v = -S)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (rules : mRules f v S F P)
    (R : Finset MRow) (q : MPoint d) (hq : q ∈ unitCube d)
    (i : Fin d) (hfree : mMoving q = {i}) (hv : mFits q v)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0)
    (hext : ∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0)
    (hpositive : ∃ r ∈ R, mTau S < mValue f r v) :
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧ R ⊆ P b := by
  classical
  let u := mFlip v i
  have hu : mNear v u := ⟨i, rfl⟩
  have hne : u ≠ v := mFlip_ne v i
  have hi : i ∈ mMoving q := by simp [hfree]
  have hfit : mFits q u := mFits_flip hv hi
  obtain ⟨y, _, hy⟩ := hext u hfit
  have he : mExterior f u := ⟨y, hy⟩
  let t := mWeight q v i
  have ht₀ : 0 < t := by
    apply mWeight_pos hq
    intro h
    obtain ⟨h0, h1⟩ := (mMoving_mem q i).mp hi
    cases hb : v i
    · exact h0 (by simpa [cornerVec, hb] using h)
    · exact h1 (by simpa [cornerVec, hb] using h)
  have ht₁ : t < 1 := by
    obtain ⟨h0, h1⟩ := (mMoving_mem q i).mp hi
    have hp := lt_of_le_of_ne (hq i).1 (Ne.symm h0)
    have hq' := lt_of_le_of_ne (hq i).2 h1
    change (if v i then 1 - q i else q i) < 1
    split <;> linarith
  have hinter : ∀ r ∈ R, (1 - t) * mValue f r v + t * mValue f r u ≤ 0 := by
    intro r hr
    have h := mEdge_interpolation (mHeight f r) q v i hv hfree
    exact h.symm.le.trans (hsub r hr)
  obtain ⟨r, hr, hrpos⟩ := hpositive
  have hr₀ : 0 < mValue f r v := by
    unfold mTau at hrpos
    split at hrpos <;> linarith
  have hru : mValue f r u < 0 := by
    by_contra h
    have h₁ := mul_pos (sub_pos.mpr ht₁) hr₀
    have h₂ := mul_nonneg ht₀.le (le_of_not_gt h)
    linarith [hinter r hr]
  have hrF := mPositive_other_row f v u F r S hS hF hr₀ hru hc hu
  refine ⟨u, hne, hfit, ?_⟩
  intro g hg
  by_contra hmiss
  have hgu := (rules.miss u hne he g hmiss).1
  have hgv : mValue f g v < 0 := by
    by_contra h
    have h₁ := mul_nonneg (sub_pos.mpr ht₁).le (le_of_not_gt h)
    have h₂ := mul_pos ht₀ (show 0 < mValue f g u by linarith)
    linarith [hinter g hg]
  by_cases hs : S ≤ 8 / 15
  · exact hmiss (rules.small_negative hs u hu g hgv
      (Or.inr (Or.inr ⟨r, hrF, hru.le⟩)))
  · have hs' := lt_of_not_ge hs
    obtain ⟨_, hgu', hru', _⟩ :=
      rules.large_miss hs' u hu g (by linarith) hmiss
    have hgd := mEdge_distance f hc q hq u i hfit hfree g (hsub g hg)
    have hwt : mWeight q u i = 1 - t := mWeight_flip q v i
    rw [hwt] at hgd
    have ht : t ≤ 253 / 1000 := by linarith [hgu' he]
    rw [mTau, if_neg hs] at hrpos
    have h₁ := mul_lt_mul_of_pos_left hrpos (sub_pos.mpr ht₁)
    have h₂ := mul_le_mul_of_nonneg_left (hru' r hrF) ht₀.le
    linarith [hinter r hr]

private lemma mAvoiding_edge (f : MFamily d) (v : MCorner d) (S : ℝ)
    (F : MRow) (P : MCorner d → Finset MRow)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (rules : mRules f v S F P)
    (R : Finset MRow) (q : MPoint d) (hq : q ∈ unitCube d)
    (i : Fin d) (hfree : mMoving q = {i}) (hv : ¬ mFits q v)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0)
    (hext : ∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0) :
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧ R ⊆ P b := by
  classical
  obtain ⟨b, hb⟩ := mFits_exists q
  have hi : i ∈ mMoving q := by simp [hfree]
  have hb' := mFits_flip hb hi
  have hne : ∀ c : MCorner d, mFits q c → c ≠ v := by
    intro c hc he
    subst c
    exact hv hc
  by_contra h
  have hfail : ∀ c : MCorner d, mFits q c →
      27 / 100 ≤ mWeight q c i * (667 / 1000) ∧
        (¬ mNear v c → 49 / 100 ≤ mWeight q c i * (667 / 1000)) := by
    intro c hfit
    have hm : ¬ R ⊆ P c := fun hs => h ⟨c, hne c hfit, hfit, hs⟩
    obtain ⟨r, hr, hmiss⟩ : ∃ r ∈ R, r ∉ P c := by
      by_contra hh
      apply hm
      intro r hr
      by_contra hmiss
      exact hh ⟨r, hr, hmiss⟩
    obtain ⟨y, _, hy⟩ := hext c hfit
    have hlow := rules.miss c (hne c hfit) ⟨y, hy⟩ r hmiss
    have hdist := mEdge_distance f hc q hq c i hfit hfree r (hsub r hr)
    exact ⟨hlow.1.trans hdist, fun hn => (hlow.2 hn).trans hdist⟩
  obtain ⟨h₁, h₂⟩ := hfail b hb
  obtain ⟨h₃, h₄⟩ := hfail (mFlip b i) hb'
  rw [mWeight_flip] at h₃ h₄
  by_cases hnear : mNear v b
  · have hfar := h₄ (mNear_no_triangle (i := i) hnear)
    linarith
  · have hfar := h₂ hnear
    linarith

private lemma mSingleton_target (f : MFamily d) (v : MCorner d) (S : ℝ)
    (F : MRow) (P : MCorner d → Finset MRow)
    (rules : mRules f v S F P)
    (R : Finset MRow) (q : MPoint d) (hfree : (mMoving q).card = 0)
    (hsub : ∀ r ∈ R, mHeight f r q ≤ 0)
    (hext : ∀ b : MCorner d, mFits q b → ∃ r ∈ R, mValue f r b ≤ 0)
    (hcase : ¬ mFits q v ∨ ∃ r ∈ R, mTau S < mValue f r v) :
    ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧ R ⊆ P b := by
  obtain ⟨b, hb⟩ := mFits_exists q
  have he : q = cornerVec b := by
    funext j
    apply mFits_eq_of_fixed hb
    rw [Finset.card_eq_zero.mp hfree]
    simp
  have hall : ∀ r ∈ R, mValue f r b ≤ 0 := by
    intro r hr
    have h := hsub r hr
    rw [he] at h
    exact h
  have hne : b ≠ v := by
    intro heq
    subst b
    rcases hcase with h | ⟨r, hr, h⟩
    · exact h hb
    · have ht : 0 ≤ mTau S := by
        unfold mTau
        split <;> norm_num
      exact (not_lt_of_ge (hall r hr)) (lt_of_le_of_lt ht h)
  obtain ⟨y, _, hy⟩ := hext b hb
  refine ⟨b, hne, hb, ?_⟩
  intro r hr
  by_contra hmiss
  have h := (rules.miss b hne ⟨y, hy⟩ r hmiss).1
  linarith [hall r hr]

private lemma mServe_target (f : MFamily d) (v : MCorner d) (S : ℝ)
    (F : MRow) (P : MCorner d → Finset MRow)
    (hS : 0 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (rules : mRules f v S F P)
    (p : MPoint d) (hp : p ∈ slabCubeBody f)
    (R : Finset MRow) (ha : ∀ r ∈ R, mHeight f r p = 0) :
    ∃ b : MCorner d, b ≠ v ∧ mFits p b ∧ R ⊆ P b := by
  classical
  by_cases hsmall : mFits p v ∧ ∀ r ∈ R, mValue f r v ≤ mTau S
  · by_cases hs : S ≤ 8 / 15
    · apply mSmall_targets f v S F P hS hF hs rules p hp hsmall.1 R ha
      simpa [mTau, hs] using hsmall.2
    · apply mLarge_targets f v S F P hS hF (lt_of_not_ge hs)
        hbound hc rules p hp hsmall.1 R ha
      simpa [mTau, hs] using hsmall.2
  by_cases hne : R.Nonempty
  · obtain ⟨q, hq, hpres, hdim, hsub, hext⟩ :=
      mTarget_reduce f p hp R hne ha
    have hcase : ¬ mFits q v ∨ ∃ r ∈ R, mTau S < mValue f r v := by
      by_cases hv : mFits q v
      · right
        by_contra h
        apply hsmall
        refine ⟨mPreserves_fits hpres hv, ?_⟩
        intro r hr
        exact le_of_not_gt fun hh => h ⟨r, hr, hh⟩
      · exact Or.inl hv
    have hcard := mActive_card f p R ha
    have hserve : ∃ b : MCorner d, b ≠ v ∧ mFits q b ∧ R ⊆ P b := by
      have hd : (mMoving q).card = 0 ∨ (mMoving q).card = 1 ∨
          (mMoving q).card = 2 := by omega
      rcases hd with hd | hd | hd
      · exact mSingleton_target f v S F P rules R q hd hsub hext hcase
      · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hd
        by_cases hv : mFits q v
        · exact mThrough_edge f v S F P hS hF hc rules R q hq i hi hv hsub hext
            (hcase.resolve_left (not_not.mpr hv))
        · exact mAvoiding_edge f v S F P hc rules R q hq i hi hv hsub hext
      · have hR : R.card = 3 := by omega
        exact rules.square R q hR (mActive_injective f p R ha) hq hd hsub hext hcase
    obtain ⟨b, hb, hfit, hserved⟩ := hserve
    exact ⟨b, hb, mPreserves_fits hpres hfit, hserved⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨b, hb⟩ := mFits_exists p
    have hbne : b ≠ v := by
      intro h
      subst b
      apply hsmall
      refine ⟨hb, ?_⟩
      simp [he]
    exact ⟨b, hbne, hb, by simp [he]⟩

private lemma mOmission (f : MFamily d) (hn : IsNormalizedSlabCube f)
    (v : MCorner d) (S : ℝ) (F : MRow)
    (hS : 0 < S) (hF : mValue f F v = -S)
    (hbound : ∀ r : MRow, ∀ x ∈ unitCube d, -S ≤ mHeight f r x)
    (hc : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000)
    (P : MCorner d → Finset MRow) (rules : mRules f v S F P) :
    ∃ w : {b : MCorner d // b ≠ v} → MPoint d,
      (∀ b, IsStrictlyInwardAtCorner b.1 (w b)) ∧
      Illuminates (slabCubeBody f) (Set.range w) := by
  classical
  have hchoice : ∀ b : {b : MCorner d // b ≠ v},
      ∃ w : MPoint d, IsStrictlyInwardAtCorner b.1 w ∧
        ∀ r ∈ P b.1, 0 < (mHeight f r).linear w := by
    intro b
    exact mPossible_feasible f hn v b.1 (P b.1) (rules.possible b.1 b.2)
  choose w hw hsign using hchoice
  refine ⟨w, hw, ?_⟩
  intro p hp
  rw [intrinsicFrontier_eq_sdiff (mBody_closed f)] at hp
  have hp' : p ∈ slabCubeBody f := hp.1
  let R := Finset.univ.filter fun r : MRow => mHeight f r p = 0
  have ha : ∀ r ∈ R, mHeight f r p = 0 :=
    fun _ hr => (Finset.mem_filter.mp hr).2
  obtain ⟨b, hb, hfit, hserve⟩ :=
    mServe_target f v S F P hS hF hbound hc rules p hp' R ha
  let u : {b : MCorner d // b ≠ v} := ⟨b, hb⟩
  refine ⟨w u, ⟨u, rfl⟩, ?_⟩
  apply slab_illuminatesBy_of_active f hn p hp' b hfit (w u) (hw u)
  intro i s h
  have hr : (i, s) ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  exact hsign u (i, s) (hserve hr)

end MarginPrescription

section MarginCounting

variable {d : ℕ}

private lemma mExists_maximizer (f : MFamily d) :
    ∃ v : MCorner d, ∀ (b : MCorner d) (i : Fin 3),
      unitIntervalDist (f i (cornerVec b)) ≤ mPeak f v := by
  classical
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image
    (Finset.univ : Finset (MCorner d)) (mPeak f) Finset.univ_nonempty
  exact ⟨v, fun b i => ((mPeak_spec f b).1 i).trans (hv b (Finset.mem_univ _))⟩

private lemma mStrict_bound (f : MFamily d) (hn : IsNormalizedSlabCube f)
    (v : MCorner d) (w : {b : MCorner d // b ≠ v} → MPoint d)
    (hill : Illuminates (slabCubeBody f) (Set.range w)) :
    illuminationNumber (slabCubeBody f) < 2 ^ d := by
  classical
  let B := (Finset.univ : Finset (MCorner d)).erase v
  let W : MCorner d → MPoint d := fun b =>
    if h : b ≠ v then w ⟨b, h⟩ else 0
  let V := B.image W
  have hmem : ∀ b : {b : MCorner d // b ≠ v}, w b ∈ V := by
    intro b
    apply Finset.mem_image.mpr
    refine ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, ?_⟩
    simp [W, b.2]
  have hV : Illuminates (slabCubeBody f) (V : Set (MPoint d)) := by
    intro x hx
    obtain ⟨y, ⟨b, rfl⟩, hy⟩ := hill x hx
    exact ⟨w b, hmem b, hy⟩
  have hd := hn.1
  let i : Fin d := ⟨0, by omega⟩
  let b : {b : MCorner d // b ≠ v} := ⟨mFlip v i, mFlip_ne v i⟩
  have hVne : V.Nonempty := ⟨w b, hmem b⟩
  have hcard : (Finset.univ : Finset (MCorner d)).card = 2 ^ d := by
    simp [MCorner, Fintype.card_fun]
  have hB : B.card < 2 ^ d := by
    rw [← hcard]
    exact Finset.card_erase_lt_of_mem (Finset.mem_univ v)
  exact lt_of_le_of_lt
    (illuminationNumber_le_of_illuminates_body hV hVne)
    (lt_of_le_of_lt Finset.card_image_le hB)

end MarginCounting

/-- **Theorem 1.11(i) (`\label{V:strict}`(i), §13 & App. A):** Absolute `η > 0` for three slabs
with `|a_{ij}| ≤ 2/3 + η`, including equality iff `K = C` and omission of any maximizing-distance
corner's orthant when `K ≠ C`. -/
theorem theorem_1_11_part_i :
    ∃ η : ℝ, 0 < η ∧
      ∀ {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ),
        IsNormalizedSlabCube f →
        (∀ i j, |slabCoeff f i j| ≤ 2 / 3 + η) →
        illuminationNumber (slabCubeBody f) ≤ 2 ^ d ∧
        (illuminationNumber (slabCubeBody f) = 2 ^ d ↔ slabCubeBody f = unitCube d) ∧
        (slabCubeBody f ≠ unitCube d →
          ∀ v₀ : Fin d → Bool,
            (∀ (v : Fin d → Bool) (i : Fin 3),
              unitIntervalDist (f i (cornerVec v)) ≤
                max (unitIntervalDist (f 0 (cornerVec v₀)))
                  (max (unitIntervalDist (f 1 (cornerVec v₀)))
                    (unitIntervalDist (f 2 (cornerVec v₀))))) →
            ∃ w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ),
              (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
              Illuminates (slabCubeBody f) (Set.range w)) := by
  obtain ⟨η, hη, hη', hpolicy⟩ := mVariable_margin
  refine ⟨η, hη, ?_⟩
  intro d f hn hc
  by_cases he : slabCubeBody f = unitCube d
  · refine ⟨?_, ?_, ?_⟩
    · rw [he, illuminationNumber_unitCube]
    · rw [he, illuminationNumber_unitCube]
      simp
    · intro h
      exact (h he).elim
  · have hc' : ∀ i j, |slabCoeff f i j| ≤ 667 / 1000 := by
      intro i j
      linarith [hc i j]
    have homit : ∀ v : MCorner d,
        (∀ (b : MCorner d) (i : Fin 3),
          unitIntervalDist (f i (cornerVec b)) ≤ mPeak f v) →
        ∃ w : {b : MCorner d // b ≠ v} → MPoint d,
          (∀ b, IsStrictlyInwardAtCorner b.1 (w b)) ∧
          Illuminates (slabCubeBody f) (Set.range w) := by
      intro v hv
      obtain ⟨hS, hbound, F, hF⟩ := mMaximizer_data f he v hv
      obtain ⟨P, hrules⟩ := hpolicy f hn hc v (mPeak f v) F hS hF hbound
      exact mOmission f hn v (mPeak f v) F hS hF hbound hc' P hrules
    obtain ⟨v, hv⟩ := mExists_maximizer f
    obtain ⟨w, _, hill⟩ := homit v hv
    have hlt := mStrict_bound f hn v w hill
    refine ⟨hlt.le, ?_, ?_⟩
    · exact ⟨fun h => (hlt.ne h).elim, fun h => (he h).elim⟩
    · intro _ v₀ hv₀
      exact homit v₀ hv₀

end SlabsIllumination
