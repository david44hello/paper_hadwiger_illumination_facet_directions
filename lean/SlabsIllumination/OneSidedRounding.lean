-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace SlabsIllumination

open scoped Classical

set_option maxHeartbeats 2000000

section RoundingHelpers

variable {d m : ℕ}

private def osLive (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j => 0 < x j ∧ x j < 1

private lemma osLive_iff {x : Fin d → ℝ} {j : Fin d} :
    j ∈ osLive x ↔ 0 < x j ∧ x j < 1 := by
  simp [osLive]

private lemma osOutside {x : Fin d → ℝ} {j : Fin d}
    (h : x j = 0 ∨ x j = 1) : j ∉ osLive x := by
  rw [osLive_iff]
  rcases h with h | h <;> simp [h]

private lemma osEndpoint {x : Fin d → ℝ} (hx : x ∈ unitCube d)
    {j : Fin d} (hj : j ∉ osLive x) : x j = 0 ∨ x j = 1 := by
  have h := hx j
  rw [osLive_iff] at hj
  rcases eq_or_lt_of_le h.1 with h0 | h0
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm h.2 (le_of_not_gt fun h1 => hj ⟨h0, h1⟩))

private def osOn (x y : Fin d → ℝ) : Prop :=
  ∀ j, j ∉ osLive x → y j = x j

private lemma osOn_refl (x : Fin d → ℝ) : osOn x x :=
  fun _ _ => rfl

private lemma osOn_subset {x y : Fin d → ℝ} (h : osOn x y) :
    osLive y ⊆ osLive x := by
  intro j hj
  by_contra hn
  apply hn
  rw [osLive_iff, ← h j hn]
  exact osLive_iff.mp hj

private lemma osOn_trans {x y z : Fin d → ℝ}
    (h : osOn x y) (k : osOn y z) : osOn x z := by
  intro j hj
  exact (k j (fun hy => hj (osOn_subset h hy))).trans (h j hj)

private lemma osOn_lt {x y : Fin d → ℝ} (h : osOn x y)
    {j : Fin d} (hj : j ∈ osLive x) (hy : y j = 0 ∨ y j = 1) :
    (osLive y).card < (osLive x).card := by
  apply Finset.card_lt_card
  exact ⟨osOn_subset h, fun hs => osOutside hy (hs hj)⟩

private lemma osCorner (x : Fin d → ℝ) (hx : x ∈ unitCube d) :
    ∃ b : Fin d → Bool, osOn x (cornerVec b) := by
  refine ⟨fun j => if x j = 1 then true else false, ?_⟩
  intro j hj
  rcases osEndpoint hx hj with h | h <;> simp [cornerVec, h]

private lemma osCorner_fixed {x : Fin d → ℝ} {b : Fin d → Bool}
    (h : osOn x (cornerVec b)) :
    ∀ j, (x j = 0 → b j = false) ∧ (x j = 1 → b j = true) := by
  intro j
  constructor
  · intro hj
    have he := (h j (osOutside (Or.inl hj))).trans hj
    cases hb : b j
    · rfl
    · simp [cornerVec, hb] at he
  · intro hj
    have he := (h j (osOutside (Or.inr hj))).trans hj
    cases hb : b j
    · simp [cornerVec, hb] at he
    · rfl

private def osRow (M : Matrix (Fin m) (Fin d) ℝ) (p x : Fin d → ℝ)
    (i : Fin m) : ℝ :=
  ∑ j, M i j * (x j - p j)

private lemma osRow_delta (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) {x y : Fin d → ℝ} (h : osOn x y) (i : Fin m) :
    osRow M p y i = osRow M p x i + ∑ j ∈ osLive x, M i j * (y j - x j) := by
  have he :
      (∑ j ∈ osLive x, M i j * (y j - x j)) =
        ∑ j : Fin d, M i j * (y j - x j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [h j hj, sub_self, mul_zero]
  rw [he]
  unfold osRow
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private def osStopped (M : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d)) (R : Finset (Fin m)) : Prop :=
  ∀ g : S → ℝ, (∀ i ∈ R, (∑ j : S, M i j.1 * g j) ≤ 0) →
    ∀ j, g j = 0

private lemma osStopped_independent (M : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d)) (R : Finset (Fin m)) (h : osStopped M S R) :
    LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  apply h g
  intro i _
  have he := congrFun hg i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  exact le_of_eq (by simpa [mul_comm] using he)

private lemma osStopped_card (M : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d)) (R : Finset (Fin m))
    (hR : R.Nonempty) (h : osStopped M S R) : S.card < R.card := by
  let a : Option S → R → ℝ := fun o i =>
    match o with
    | none => 1
    | some j => M i.1 j.1
  have ha : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have he (i : Fin m) (hi : i ∈ R) :
        g none + ∑ j : S, M i j.1 * g (some j) = 0 := by
      have hi' := congrFun hg (⟨i, hi⟩ : R)
      simpa [Fintype.sum_option, Finset.sum_apply, a, mul_comm] using hi'
    have hs : ∀ j : S, g (some j) = 0 := by
      rcases le_total 0 (g none) with hn | hn
      · apply h (fun j => g (some j))
        intro i hi
        linarith [he i hi]
      · have hz := h (fun j => -g (some j)) (by
          intro i hi
          simp only [mul_neg, Finset.sum_neg_distrib]
          linarith [he i hi])
        intro j
        exact neg_eq_zero.mp (hz j)
    intro o
    cases o with
    | none =>
      obtain ⟨i, hi⟩ := hR
      simpa [hs] using he i hi
    | some j => exact hs j
  have hc := ha.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hc

private lemma osShrink (M : Matrix (Fin m) (Fin d) ℝ)
    (p x : Fin d → ℝ) (R : Finset (Fin m)) (hx : x ∈ unitCube d)
    (hn : ¬osStopped M (osLive x) R) :
    ∃ y ∈ unitCube d, osOn x y ∧ (osLive y).card < (osLive x).card ∧
      ∀ i ∈ R, osRow M p y i ≤ osRow M p x i := by
  unfold osStopped at hn
  push_neg at hn
  obtain ⟨g, hg, j₀, hj₀⟩ := hn
  let v : Fin d → ℝ := fun j =>
    if h : j ∈ osLive x then g ⟨j, h⟩ else 0
  have hv (j : osLive x) : v j.1 = g j := by
    simp [v, j.property]
  have hv0 (j : Fin d) (hj : j ∉ osLive x) : v j = 0 := by
    simp [v, hj]
  let T := Finset.univ.filter fun j => v j ≠ 0
  have hT : T.Nonempty := by
    refine ⟨j₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hv]
    exact hj₀
  have hTv (j : Fin d) (hj : j ∈ T) : v j ≠ 0 :=
    (Finset.mem_filter.mp hj).2
  have hTx (j : Fin d) (hj : j ∈ T) : j ∈ osLive x := by
    by_contra h
    exact hTv j hj (hv0 j h)
  let τ : Fin d → ℝ := fun j =>
    if 0 < v j then (1 - x j) / v j else x j / (-v j)
  have hτ (j : Fin d) (hj : j ∈ T) :
      0 < τ j ∧ (x j + τ j * v j = 0 ∨ x j + τ j * v j = 1) := by
    have h := osLive_iff.mp (hTx j hj)
    by_cases hp : 0 < v j
    · simp only [τ, if_pos hp]
      refine ⟨div_pos (sub_pos.mpr h.2) hp, Or.inr ?_⟩
      rw [div_mul_cancel₀ _ hp.ne']
      ring
    · have hm : v j < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hTv j hj)
      simp only [τ, if_neg hp]
      refine ⟨div_pos h.1 (neg_pos.mpr hm), Or.inl ?_⟩
      have he := div_mul_cancel₀ (x j) (neg_ne_zero.mpr (hTv j hj))
      linarith
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image T τ hT
  have ht := (hτ k hk).1
  let y : Fin d → ℝ := fun j => x j + τ k * v j
  have hxy : osOn x y := by
    intro j hj
    simp [y, hv0 j hj]
  have hy : y ∈ unitCube d := by
    intro j
    by_cases hj : j ∈ T
    · have hle := hmin j hj
      have hbound : 0 ≤ x j + τ j * v j ∧ x j + τ j * v j ≤ 1 := by
        rcases (hτ j hj).2 with h | h <;> rw [h] <;> norm_num
      have hbase := hx j
      change 0 ≤ x j + τ k * v j ∧ x j + τ k * v j ≤ 1
      rcases le_total 0 (v j) with hv' | hv'
      · exact ⟨add_nonneg hbase.1 (mul_nonneg ht.le hv'),
          (by linarith [mul_le_mul_of_nonneg_right hle hv'])⟩
      · exact ⟨by linarith [mul_le_mul_of_nonpos_right hle hv'],
          by linarith [hbase.2, mul_nonpos_of_nonneg_of_nonpos ht.le hv']⟩
    · have hz : v j = 0 := by
        by_contra hh
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      simpa [y, hz] using hx j
  refine ⟨y, hy, hxy, osOn_lt hxy (hTx k hk) (hτ k hk).2, ?_⟩
  intro i hi
  rw [osRow_delta M p hxy i]
  have he :
      (∑ j ∈ osLive x, M i j * (y j - x j)) =
        τ k * ∑ j : osLive x, M i j.1 * g j := by
    rw [← Finset.sum_attach, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [y]
    rw [hv j]
    ring
  rw [he]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (hg i hi))

private lemma osPrepare (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d) :
    ∃ x ∈ unitCube d, osOn p x ∧
      (∀ i, osRow M p x i ≤ 0) ∧ osStopped M (osLive x) Finset.univ := by
  let P : ℕ → Prop := fun n =>
    ∃ x ∈ unitCube d, osOn p x ∧ (∀ i, osRow M p x i ≤ 0) ∧ (osLive x).card = n
  have hex : ∃ n, P n := by
    refine ⟨(osLive p).card, p, hp, osOn_refl p, ?_, rfl⟩
    intro i
    simp [osRow]
  obtain ⟨x, hx, hpx, hrow, hcard⟩ := Nat.find_spec hex
  refine ⟨x, hx, hpx, hrow, ?_⟩
  by_contra hn
  obtain ⟨y, hy, hxy, hlt, hle⟩ := osShrink M p x Finset.univ hx hn
  have hPy : P (osLive y).card :=
    ⟨y, hy, osOn_trans hpx hxy,
      fun i => (hle i (Finset.mem_univ _)).trans (hrow i), rfl⟩
  have hmin := Nat.find_min' hex hPy
  omega

private lemma osWeight_nonneg (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) :
    0 ≤ roundColWeight M j := by
  unfold roundColWeight roundWeight
  exact sq_nonneg _

private lemma osWeight_mono {a b : ℝ} (h : a ≤ b) :
    roundWeight a ≤ roundWeight b := by
  unfold roundWeight
  have hm : max 0 (Real.sqrt a - 1) ≤ max 0 (Real.sqrt b - 1) :=
    max_le_max le_rfl (sub_le_sub_right (Real.sqrt_le_sqrt h) _)
  exact pow_le_pow_left₀ (le_max_left _ _) hm 2

private lemma osWeight_sum_mono (M : Matrix (Fin m) (Fin d) ℝ)
    {S T : Finset (Fin d)} (h : S ⊆ T) :
    (∑ j ∈ S, roundColWeight M j) ≤ ∑ j ∈ T, roundColWeight M j :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun j _ _ => osWeight_nonneg M j)

private lemma osWeight_le_W (M : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d)) (hc : S.card ≤ m - 1)
    (hi : LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1)) :
    (∑ j ∈ S, roundColWeight M j) ≤ roundW M Finset.univ := by
  unfold roundW
  apply le_csSup
  · refine ⟨∑ j, roundColWeight M j, ?_⟩
    rintro z ⟨T, hT, _, _, rfl⟩
    exact osWeight_sum_mono M hT
  · exact ⟨S, Finset.subset_univ _, hc, hi, rfl⟩

private def osInc (a s t : ℝ) : ℝ := max 0 (a * (t - s))

private def osFee (M : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (R : Finset (Fin m)) (j : Fin d) (t : ℝ) : ℝ :=
  ∑ i ∈ R, osInc (M i j) (x j) t

private def osMass (M : Matrix (Fin m) (Fin d) ℝ)
    (p x : Fin d → ℝ) (R : Finset (Fin m)) : ℝ :=
  ∑ i ∈ R, max 0 (osRow M p x i)

private def osCap (M : Matrix (Fin m) (Fin d) ℝ)
    (p x : Fin d → ℝ) (i : Fin m) : ℝ :=
  max 0 (osRow M p x i) +
    ∑ j ∈ osLive x, (osInc (M i j) (x j) 1 + osInc (M i j) (x j) 0)

private def osBit (b : Bool) : ℝ := if b then 1 else 0

private lemma osBit_endpoint (b : Bool) : osBit b = 0 ∨ osBit b = 1 := by
  cases b <;> simp [osBit]

private lemma osInc_nonneg (a s t : ℝ) : 0 ≤ osInc a s t :=
  le_max_left _ _

private lemma osMass_row (M : Matrix (Fin m) (Fin d) ℝ)
    (p x : Fin d → ℝ) (R : Finset (Fin m)) {i : Fin m} (hi : i ∈ R) :
    osRow M p x i ≤ osMass M p x R := by
  apply le_trans (le_max_right 0 (osRow M p x i))
  unfold osMass
  exact Finset.single_le_sum (f := fun k => max 0 (osRow M p x k))
    (fun _ _ => le_max_left _ _) hi

private lemma osMass_subset (M : Matrix (Fin m) (Fin d) ℝ)
    (p x : Fin d → ℝ) {T R : Finset (Fin m)} (h : T ⊆ R) :
    osMass M p x T ≤ osMass M p x R := by
  unfold osMass
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_left _ _)

private lemma osMass_move (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ)
    {x y : Fin d → ℝ} (R : Finset (Fin m)) (h : osOn x y) :
    osMass M p y R ≤ osMass M p x R +
      ∑ j ∈ osLive x, osFee M x R j (y j) := by
  unfold osMass osFee
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply max_le
  · exact add_nonneg (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ => osInc_nonneg _ _ _)
  · rw [osRow_delta M p h i]
    apply add_le_add (le_max_right _ _)
    exact Finset.sum_le_sum fun _ _ => le_max_right _ _

private lemma osCap_bound (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ)
    {x y : Fin d → ℝ} (h : osOn x y) (hy : y ∈ unitCube d) (i : Fin m) :
    osRow M p y i ≤ osCap M p x i := by
  rw [osRow_delta M p h i]
  unfold osCap
  apply add_le_add (le_max_right _ _)
  apply Finset.sum_le_sum
  intro j _
  have hj := hy j
  rcases le_total 0 (M i j) with ha | ha
  · have ht := mul_le_mul_of_nonneg_left (sub_le_sub_right hj.2 (x j)) ha
    exact ht.trans ((le_max_right _ _).trans
      (le_add_of_nonneg_right (osInc_nonneg _ _ _)))
  · have ht := mul_le_mul_of_nonpos_left (sub_le_sub_right hj.1 (x j)) ha
    exact ht.trans ((le_max_right _ _).trans
      (le_add_of_nonneg_left (osInc_nonneg _ _ _)))

private lemma osCap_sum (M : Matrix (Fin m) (Fin d) ℝ)
    (p x : Fin d → ℝ) (R : Finset (Fin m)) :
    (∑ i ∈ R, osCap M p x i) =
      osMass M p x R +
        ∑ j ∈ osLive x, (osFee M x R j 1 + osFee M x R j 0) := by
  unfold osCap osMass osFee
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_add_distrib]

private lemma osInc_identity (a s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    osInc a s 1 * s + osInc a s 0 * (1 - s) = |a| * (s * (1 - s)) := by
  unfold osInc
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha,
      max_eq_right (mul_nonneg ha (sub_nonneg.mpr ht)),
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hs))]
    ring
  · rw [abs_of_nonpos ha,
      max_eq_left (mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.mpr ht)),
      max_eq_right (mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr hs))]
    ring

private lemma osFee_identity (M : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (R : Finset (Fin m)) (j : Fin d)
    (hj : j ∈ osLive x) :
    osFee M x R j 1 * x j + osFee M x R j 0 * (1 - x j) ≤
      colSumAbs M j * (x j * (1 - x j)) := by
  obtain ⟨hs, ht⟩ := osLive_iff.mp hj
  calc
    _ = (∑ i ∈ R, |M i j|) * (x j * (1 - x j)) := by
      unfold osFee
      simp only [Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => osInc_identity _ _ hs.le ht.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hs.le (sub_nonneg.mpr ht.le))
      unfold colSumAbs
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)

private lemma osHalfEstimate (a b r s : ℝ) (hs : 0 < s) (hs' : s ≤ 1 - s)
    (ha : r ^ 2 ≤ a) (hb : r ^ 2 ≤ b)
    (hc : a * s + b * (1 - s) ≤ (1 + r) ^ 2 * (s * (1 - s))) :
    a + b ≤ 1 + r ^ 2 ∧ (a + b = 1 + r ^ 2 → b = r ^ 2) := by
  have hsq := sq_nonneg (s - (1 - s) * r)
  have hmul := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hb)
  constructor
  · by_contra hn
    have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hs
    nlinarith only [hc, hsq, hmul, hlt]
  · intro he
    have he' := congrArg (fun z : ℝ => z * s) he
    rcases lt_or_eq_of_le hs' with hlt | heq
    · by_contra hn
      have hpos := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (lt_of_le_of_ne hb (Ne.symm hn)))
      nlinarith only [hc, hsq, he', hpos]
    · have hs2 : s = 1 / 2 := by linarith
      subst s
      have hr : r = 1 := by
        nlinarith only [hc, he, sq_nonneg (r - 1)]
      rw [hr] at ha hb he ⊢
      linarith

private lemma osColumnEstimate (M : Matrix (Fin m) (Fin d) ℝ)
    (x : Fin d → ℝ) (R : Finset (Fin m)) (j : Fin d) (hj : j ∈ osLive x)
    (h0 : roundColWeight M j ≤ osFee M x R j 0)
    (h1 : roundColWeight M j ≤ osFee M x R j 1) :
    osFee M x R j 1 + osFee M x R j 0 ≤ 1 + roundColWeight M j ∧
    (osFee M x R j 1 + osFee M x R j 0 = 1 + roundColWeight M j →
      osFee M x R j 1 = roundColWeight M j ∨ osFee M x R j 0 = roundColWeight M j) := by
  let r := max (0 : ℝ) (Real.sqrt (colSumAbs M j) - 1)
  have hL : 0 ≤ colSumAbs M j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD : colSumAbs M j ≤ (1 + r) ^ 2 := by
    have hr : Real.sqrt (colSumAbs M j) ≤ 1 + r := by
      have h := le_max_right (0 : ℝ) (Real.sqrt (colSumAbs M j) - 1)
      dsimp only [r]
      linarith
    calc
      _ = Real.sqrt (colSumAbs M j) ^ 2 := (Real.sq_sqrt hL).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
  have hs := osLive_iff.mp hj
  have hc := (osFee_identity M x R j hj).trans
    (mul_le_mul_of_nonneg_right hD (mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)))
  change r ^ 2 ≤ osFee M x R j 0 at h0
  change r ^ 2 ≤ osFee M x R j 1 at h1
  change osFee M x R j 1 + osFee M x R j 0 ≤ 1 + r ^ 2 ∧
    (osFee M x R j 1 + osFee M x R j 0 = 1 + r ^ 2 →
      osFee M x R j 1 = r ^ 2 ∨ osFee M x R j 0 = r ^ 2)
  rcases le_total (x j) (1 - x j) with h | h
  · have he := osHalfEstimate _ _ r (x j) hs.1 h h1 h0 hc
    exact ⟨he.1, fun heq => Or.inr (he.2 heq)⟩
  · have he := osHalfEstimate (osFee M x R j 0) (osFee M x R j 1) r (1 - x j)
      (sub_pos.mpr hs.2) (by linarith) h0 h1 (by nlinarith only [hc])
    exact ⟨by linarith [he.1], fun heq => Or.inl (he.2 (by linarith))⟩

private lemma osTwoTerms {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hn : ∀ i, 0 ≤ f i) {i k : α} (hi : i ∈ s) (hk : k ∈ s) (hne : i ≠ k) :
    f i + f k ≤ ∑ j ∈ s, f j := by
  have hsub : ({i, k} : Finset α) ⊆ s := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> assumption
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) hsub
    (fun j _ _ => hn j)
  simpa [hne] using h

private lemma osTight {α : Type*} (s : Finset α) (f g : α → ℝ)
    (h : ∀ i ∈ s, f i ≤ g i) (he : (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f i) :
    ∀ i ∈ s, f i = g i := by
  intro i hi
  by_contra hn
  exact (not_lt_of_ge he)
    (Finset.sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) hn⟩)

private def osGood (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ)
    (R : Finset (Fin m)) (b : Fin d → Bool) : Prop :=
  (∀ i ∈ R, osRow M p (cornerVec b) i ≤ 1) ∧
    ∀ i ∈ R, ∀ k ∈ R, osRow M p (cornerVec b) i = 1 →
      osRow M p (cornerVec b) k = 1 → i = k

private def osAnswer (M : Matrix (Fin m) (Fin d) ℝ) (p x : Fin d → ℝ)
    (R : Finset (Fin m)) (B : ℝ) : Prop :=
  (∃ b : Fin d → Bool, osOn x (cornerVec b) ∧
    ∀ i ∈ R, osRow M p (cornerVec b) i < 1) ∨
  (1 ≤ B ∧ ∃ (b c : Fin d → Bool) (j : Fin d),
    osOn x (cornerVec b) ∧ osOn x (cornerVec c) ∧
    c = Function.update b j (!b j) ∧ 0 < roundColWeight M j ∧
    osGood M p R b ∧ osGood M p R c)

private lemma osLift (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ)
    {x y : Fin d → ℝ} {R T : Finset (Fin m)} {B : ℝ}
    (hxy : osOn x y)
    (hsafe : ∀ i ∈ R, i ∉ T → ∀ b : Fin d → Bool,
      osOn y (cornerVec b) → osRow M p (cornerVec b) i < 1)
    (h : osAnswer M p y T B) : osAnswer M p x R B := by
  have liftGood (b : Fin d → Bool) (hb : osOn y (cornerVec b))
      (hg : osGood M p T b) : osGood M p R b := by
    constructor
    · intro i hi
      by_cases hit : i ∈ T
      · exact hg.1 i hit
      · exact (hsafe i hi hit b hb).le
    · intro i hi k hk ei ek
      have hit : i ∈ T := by
        by_contra hn
        exact (ne_of_lt (hsafe i hi hn b hb)) ei
      have hkt : k ∈ T := by
        by_contra hn
        exact (ne_of_lt (hsafe k hk hn b hb)) ek
      exact hg.2 i hit k hkt ei ek
  rcases h with ⟨b, hb, hr⟩ | ⟨hB, b, c, j, hb, hc, he, hw, hgb, hgc⟩
  · left
    refine ⟨b, osOn_trans hxy hb, ?_⟩
    intro i hi
    by_cases hit : i ∈ T
    · exact hr i hit
    · exact hsafe i hi hit b hb
  · exact Or.inr ⟨hB, b, c, j, osOn_trans hxy hb, osOn_trans hxy hc,
      he, hw, liftGood b hb hgb, liftGood c hc hgc⟩

private lemma osPay (M : Matrix (Fin m) (Fin d) ℝ) (p x : Fin d → ℝ)
    (R : Finset (Fin m)) (B : ℝ) (hx : x ∈ unitCube d)
    (hb : osMass M p x R + (∑ k ∈ osLive x, roundColWeight M k) ≤ B)
    (j : Fin d) (hj : j ∈ osLive x) (t : Bool)
    (hc : osFee M x R j (osBit t) ≤ roundColWeight M j)
    (ha : osMass M p x R + osFee M x R j (osBit t) < 1) :
    ∃ y ∈ unitCube d, osOn x y ∧ (osLive y).card < (osLive x).card ∧
      osMass M p y R + (∑ k ∈ osLive y, roundColWeight M k) ≤ B ∧
      osMass M p y R < 1 := by
  let y := Function.update x j (osBit t)
  have hyj : y j = osBit t := by simp [y]
  have hyk (k : Fin d) (hk : k ≠ j) : y k = x k := by
    simp [y, hk]
  have hy : y ∈ unitCube d := by
    intro k
    by_cases hk : k = j
    · subst k
      rw [hyj]
      cases t <;> norm_num [osBit]
    · rw [hyk k hk]
      exact hx k
  have hxy : osOn x y := by
    intro k hk
    exact hyk k (by rintro rfl; exact hk hj)
  have hyend : y j = 0 ∨ y j = 1 := by
    rw [hyj]
    exact osBit_endpoint t
  have hsub : osLive y ⊆ (osLive x).erase j := by
    intro k hk
    exact Finset.mem_erase.mpr
      ⟨by rintro rfl; exact osOutside hyend hk, osOn_subset hxy hk⟩
  have hw : (∑ k ∈ osLive y, roundColWeight M k) + roundColWeight M j ≤
      ∑ k ∈ osLive x, roundColWeight M k := by
    calc
      _ ≤ (∑ k ∈ (osLive x).erase j, roundColWeight M k) + roundColWeight M j :=
        add_le_add (osWeight_sum_mono M hsub) le_rfl
      _ = _ := Finset.sum_erase_add _ _ hj
  have he : (∑ k ∈ osLive x, osFee M x R k (y k)) = osFee M x R j (osBit t) := by
    rw [Finset.sum_eq_single j]
    · rw [hyj]
    · intro k _ hk
      simp [hyk k hk, osFee, osInc]
    · exact fun hn => (hn hj).elim
  have hm := osMass_move M p R hxy
  rw [he] at hm
  exact ⟨y, hy, hxy, osOn_lt hxy hj hyend, by linarith, hm.trans_lt ha⟩

private lemma osGood_of_mass (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (R : Finset (Fin m)) (b : Fin d → Bool)
    (hw : ∀ i ∈ R, osRow M p (cornerVec b) i ≤ 1)
    (hm : osMass M p (cornerVec b) R < 2) : osGood M p R b := by
  refine ⟨hw, ?_⟩
  intro i hi k hk ei ek
  by_contra hn
  have h := osTwoTerms R (fun j => max 0 (osRow M p (cornerVec b) j))
    (fun _ => le_max_left _ _) hi hk hn
  unfold osMass at hm
  rw [ei, ek] at h
  norm_num at h
  linarith

private lemma osFinish (M : Matrix (Fin m) (Fin d) ℝ) (p x : Fin d → ℝ)
    (R : Finset (Fin m)) (B : ℝ) (hx : x ∈ unitCube d)
    (hB : B ≤ 1)
    (hb : osMass M p x R + (∑ j ∈ osLive x, roundColWeight M j) ≤ B)
    (ha : osMass M p x R < 1)
    (hne : (osLive x).Nonempty)
    (hcard : (osLive x).card < R.card)
    (hno : ∀ j ∈ osLive x, ∀ t : Bool,
      osFee M x R j (osBit t) ≤ roundColWeight M j →
      1 ≤ osMass M p x R + osFee M x R j (osBit t))
    (hcap : ∀ i ∈ R, 1 ≤ osCap M p x i) :
    osAnswer M p x R B := by
  have hw (j : Fin d) (hj : j ∈ osLive x) :
      roundColWeight M j ≤ ∑ k ∈ osLive x, roundColWeight M k :=
    Finset.single_le_sum (f := roundColWeight M) (fun k _ => osWeight_nonneg M k) hj
  have hlow (j : Fin d) (hj : j ∈ osLive x) (t : Bool) :
      roundColWeight M j ≤ osFee M x R j (osBit t) := by
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hn' := hno j hj t hlt.le
    linarith [hw j hj]
  have hcol (j : Fin d) (hj : j ∈ osLive x) :
      osFee M x R j 1 + osFee M x R j 0 ≤ 1 + roundColWeight M j ∧
      (osFee M x R j 1 + osFee M x R j 0 = 1 + roundColWeight M j →
        osFee M x R j 1 = roundColWeight M j ∨
        osFee M x R j 0 = roundColWeight M j) := by
    apply osColumnEstimate M x R j hj
    · simpa [osBit] using hlow j hj false
    · simpa [osBit] using hlow j hj true
  have hsumcol :
      (∑ j ∈ osLive x, (osFee M x R j 1 + osFee M x R j 0)) ≤
        ∑ j ∈ osLive x, (1 + roundColWeight M j) :=
    Finset.sum_le_sum fun j hj => (hcol j hj).1
  have hsumcap :
      (∑ _i ∈ R, (1 : ℝ)) ≤ ∑ i ∈ R, osCap M p x i :=
    Finset.sum_le_sum hcap
  have hcast : ((osLive x).card : ℝ) + 1 ≤ (R.card : ℝ) := by
    exact_mod_cast (show (osLive x).card + 1 ≤ R.card from hcard)
  have hcount : (∑ _i ∈ R, (1 : ℝ)) = (R.card : ℝ) := by simp
  have hwcount :
      (∑ j ∈ osLive x, (1 + roundColWeight M j)) =
        ((osLive x).card : ℝ) + ∑ j ∈ osLive x, roundColWeight M j := by
    simp [Finset.sum_add_distrib]
  have hsum := osCap_sum M p x R
  have hcolrev :
      (∑ j ∈ osLive x, (1 + roundColWeight M j)) ≤
        ∑ j ∈ osLive x, (osFee M x R j 1 + osFee M x R j 0) := by
    linarith
  have hcaprev : (∑ i ∈ R, osCap M p x i) ≤ ∑ _i ∈ R, (1 : ℝ) := by
    linarith
  have htcol := osTight (osLive x)
    (fun j => osFee M x R j 1 + osFee M x R j 0)
    (fun j => 1 + roundColWeight M j) (fun j hj => (hcol j hj).1) hcolrev
  have htcap := osTight R (fun _ => (1 : ℝ)) (osCap M p x) hcap hcaprev
  have hfull (j : Fin d) (hj : j ∈ osLive x) :
      1 ≤ osMass M p x R + roundColWeight M j := by
    rcases (hcol j hj).2 (htcol j hj) with he | he
    · have h := hno j hj true (by simpa [osBit] using he.le)
      simpa [osBit, he] using h
    · have h := hno j hj false (by simpa [osBit] using he.le)
      simpa [osBit, he] using h
  have hpos (j : Fin d) (hj : j ∈ osLive x) : 0 < roundColWeight M j := by
    linarith [hfull j hj]
  obtain ⟨j, hj⟩ := hne
  have hsingle : osLive x = {j} := by
    ext k
    rw [Finset.mem_singleton]
    constructor
    · intro hk
      by_contra hn
      have htwo := osTwoTerms (osLive x) (roundColWeight M)
        (osWeight_nonneg M) hk hj hn
      linarith [hfull j hj, hpos k hk]
    · rintro rfl
      exact hj
  have hfee (t : Bool) : osFee M x R j (osBit t) ≤ 1 := by
    have hh := (hcol j hj).1
    have h0 : roundColWeight M j ≤ osFee M x R j 0 := by
      simpa [osBit] using hlow j hj false
    have h1 : roundColWeight M j ≤ osFee M x R j 1 := by
      simpa [osBit] using hlow j hj true
    cases t <;> simp only [osBit, Bool.false_eq_true, ↓reduceIte] <;> linarith
  have hgood (b : Fin d → Bool) (hf : osOn x (cornerVec b)) : osGood M p R b := by
    apply osGood_of_mass
    · intro i hi
      exact (osCap_bound M p hf (cornerVec_mem_unitCube b) i).trans (htcap i hi).symm.le
    · have hmove := osMass_move M p R hf
      rw [hsingle, Finset.sum_singleton] at hmove
      have hf' : osFee M x R j (cornerVec b j) ≤ 1 := hfee (b j)
      linarith
  obtain ⟨b, hb'⟩ := osCorner x hx
  let c := Function.update b j (!b j)
  have hc : osOn x (cornerVec c) := by
    intro k hk
    have hkj : k ≠ j := by
      rintro rfl
      exact hk hj
    simpa [c, cornerVec, hkj] using hb' k hk
  have hB' : 1 ≤ B := by linarith [hw j hj, hfull j hj]
  exact Or.inr ⟨hB', b, c, j, hb', hc, rfl, hpos j hj, hgood b hb', hgood c hc⟩

private lemma osSolve (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ)
    (B : ℝ) (hB : B ≤ 1) (x : Fin d → ℝ) (R : Finset (Fin m))
    (hx : x ∈ unitCube d)
    (hb : osMass M p x R + (∑ j ∈ osLive x, roundColWeight M j) ≤ B)
    (ha : osMass M p x R < 1) : osAnswer M p x R B := by
  suffices main : ∀ n : ℕ, ∀ (y : Fin d → ℝ) (T : Finset (Fin m)),
      y ∈ unitCube d →
      osMass M p y T + (∑ j ∈ osLive y, roundColWeight M j) ≤ B →
      osMass M p y T < 1 →
      (osLive y).card + T.card = n → osAnswer M p y T B by
    exact main _ x R hx hb ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y T hy hbudget hmass hn
    by_cases hT : T.Nonempty
    · by_cases hlive : (osLive y).Nonempty
      · by_cases hcheap : ∃ j ∈ osLive y, ∃ t : Bool,
            osFee M y T j (osBit t) ≤ roundColWeight M j ∧
            osMass M p y T + osFee M y T j (osBit t) < 1
        · obtain ⟨j, hj, t, hc, ha'⟩ := hcheap
          obtain ⟨z, hz, hyz, hlt, hbudget', hmass'⟩ :=
            osPay M p y T B hy hbudget j hj t hc ha'
          have hrec := ih ((osLive z).card + T.card) (by omega)
            z T hz hbudget' hmass' rfl
          exact osLift M p hyz (fun _ hi hni => (hni hi).elim) hrec
        · by_cases hstop : osStopped M (osLive y) T
          · by_cases hdrop : ∃ i ∈ T, osCap M p y i < 1
            · obtain ⟨i, hi, hci⟩ := hdrop
              have hsub := Finset.erase_subset i T
              have hlt : (T.erase i).card < T.card := by
                apply Finset.card_lt_card
                exact ⟨hsub, fun h => Finset.notMem_erase i T (h hi)⟩
              have hm := osMass_subset M p y hsub
              have hrec := ih ((osLive y).card + (T.erase i).card) (by omega)
                y (T.erase i) hy (by linarith) (hm.trans_lt hmass) rfl
              apply osLift M p (osOn_refl y) _ hrec
              intro k hk hnk b hface
              have he : k = i := by
                by_contra hne
                exact hnk (Finset.mem_erase.mpr ⟨hne, hk⟩)
              subst k
              exact (osCap_bound M p hface (cornerVec_mem_unitCube b) i).trans_lt hci
            · apply osFinish M p y T B hy hB hbudget hmass hlive
                (osStopped_card M _ _ hT hstop)
              · intro j hj t hc
                exact le_of_not_gt fun hlt => hcheap ⟨j, hj, t, hc, hlt⟩
              · intro i hi
                exact le_of_not_gt fun hlt => hdrop ⟨i, hi, hlt⟩
          · obtain ⟨z, hz, hyz, hlt, hrow⟩ := osShrink M p y T hy hstop
            have hm : osMass M p z T ≤ osMass M p y T := by
              unfold osMass
              exact Finset.sum_le_sum fun i hi => max_le_max le_rfl (hrow i hi)
            have hw := osWeight_sum_mono M (osOn_subset hyz)
            have hrec := ih ((osLive z).card + T.card) (by omega)
              z T hz ((add_le_add hm hw).trans hbudget) (hm.trans_lt hmass) rfl
            exact osLift M p hyz (fun _ hi hni => (hni hi).elim) hrec
      · obtain ⟨b, hface⟩ := osCorner y hy
        have he : cornerVec b = y := by
          funext j
          exact hface j (fun hj => hlive ⟨j, hj⟩)
        left
        refine ⟨b, hface, ?_⟩
        intro i hi
        rw [he]
        exact (osMass_row M p y T hi).trans_lt hmass
    · obtain ⟨b, hface⟩ := osCorner y hy
      exact Or.inl ⟨b, hface, fun i hi => (hT ⟨i, hi⟩).elim⟩

private lemma osMain (hm : 1 ≤ m) (M : Matrix (Fin m) (Fin d) ℝ)
    (B : ℝ) (hB : B ≤ 1)
    (hw : ∀ S : Finset (Fin d), S.card ≤ m - 1 →
      LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) →
      (∑ j ∈ S, roundColWeight M j) ≤ B)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d) :
    osAnswer M p p Finset.univ B := by
  obtain ⟨x, hx, hpx, hrow, hstop⟩ := osPrepare M p hp
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hc := osStopped_card M _ _ hne hstop
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have hws := hw (osLive x) (by omega)
    (osStopped_independent M _ _ hstop)
  have hzero : osMass M p x Finset.univ = 0 := by
    unfold osMass
    apply Finset.sum_eq_zero
    intro i _
    exact max_eq_left (hrow i)
  have hsol := osSolve M p B hB x Finset.univ hx
    (by rw [hzero, zero_add]; exact hws) (by rw [hzero]; norm_num)
  exact osLift M p hpx (fun _ hi hni => (hni hi).elim) hsol

private lemma osWeak (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ)
    (B : ℝ) (h : osAnswer M p p Finset.univ B) :
    ∃ b : Fin d → Bool,
      (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
      ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1 := by
  rcases h with ⟨b, hb, hr⟩ | ⟨_, b, c, j, hb, _, _, _, hg, _⟩
  · exact ⟨b, osCorner_fixed hb, fun i => (hr i (Finset.mem_univ _)).le⟩
  · exact ⟨b, osCorner_fixed hb, fun i => hg.1 i (Finset.mem_univ _)⟩

end RoundingHelpers

/-- **Theorem 1.16 (`\label{X:round}`, sufficiency — weak & strict):**
For `d ≥ 1`, `m ≥ 1`, and `M : Matrix (Fin m) (Fin d) ℝ`:
(1) If `roundW M Finset.univ ≤ 1`, then for every `p ∈ [0, 1]^d` some corner `b` of `F(p)`
satisfies `∑ j, M i j * (cornerVec b j - p j) ≤ 1` for all `i`.
(2) If `roundW M Finset.univ < 1`, all inequalities can be made strict (`< 1`). -/
theorem theorem_1_16_round {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin d) ℝ) :
    (roundW M Finset.univ ≤ 1 →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1) ∧
    (roundW M Finset.univ < 1 →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) < 1) := by
  constructor
  · intro hW p hp
    exact osWeak M p _ (osMain hm M _ hW (osWeight_le_W M) p hp)
  · intro hW p hp
    have h := osMain hm M _ hW.le (osWeight_le_W M) p hp
    rcases h with ⟨b, hb, hr⟩ | ⟨hge, _⟩
    · exact ⟨b, osCorner_fixed hb, fun i => hr i (Finset.mem_univ _)⟩
    · exact (not_le_of_gt hW hge).elim

section SharpHelpers

variable {d m : ℕ}

private lemma osStarIndices (S : Finset (Fin d)) (hm : 1 ≤ m)
    (hc : S.card ≤ m - 1) :
    ∃ (a : Fin m) (f : Fin d → Fin m),
      (∀ j ∈ S, f j ≠ a) ∧
      ∀ j ∈ S, ∀ k ∈ S, f j = f k → j = k := by
  have hcard : Fintype.card (Option S) ≤ Fintype.card (Fin m) := by
    simp only [Fintype.card_option, Fintype.card_coe, Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : Fin d → Fin m := fun j =>
    if h : j ∈ S then e (some ⟨j, h⟩) else e none
  refine ⟨e none, f, ?_, ?_⟩
  · intro j hj
    dsimp only [f]
    rw [dif_pos hj]
    intro he
    have := e.injective he
    cases this
  · intro j hj k hk he
    dsimp only [f] at he
    rw [dif_pos hj, dif_pos hk] at he
    have hh := Option.some.inj (e.injective he)
    exact congrArg Subtype.val hh

private lemma osStar (hm : 1 ≤ m) (Λ : Fin d → ℝ) (hΛ : ∀ j, 0 ≤ Λ j)
    (S : Finset (Fin d)) (hc : S.card ≤ m - 1)
    (hbad : 1 < ∑ j ∈ S, roundWeight (Λ j)) :
    ∃ (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ),
      (∀ j, colSumAbs M j ≤ Λ j) ∧ p ∈ unitCube d ∧
      ∀ b : Fin d → Bool, ¬∀ i : Fin m,
        ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1 := by
  let r : Fin d → ℝ := fun j => max 0 (Real.sqrt (Λ j) - 1)
  let B := ∑ j ∈ S, r j ^ 2
  have hB : 1 < B := hbad
  have hB0 : 0 < B := by linarith
  let t := (B - 1) / (2 * B)
  have hden : 0 < 2 * B := by positivity
  have ht : 0 < t := div_pos (sub_pos.mpr hB) hden
  have ht1 : t < 1 := by
    unfold t
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hte : t * (2 * B) = B - 1 := div_mul_cancel₀ _ hden.ne'
  have hlarge : 1 < (1 - t) * B := by
    nlinarith only [hte, hB]
  have hr (j : Fin d) : 0 ≤ r j := le_max_left _ _
  have hdenj (j : Fin d) : 0 < 1 + r j := by linarith [hr j]
  have hrΛ (j : Fin d) (hj : 0 < r j) : (1 + r j) ^ 2 = Λ j := by
    have hpos : 0 < Real.sqrt (Λ j) - 1 := by
      by_contra hn
      have hle := le_of_not_gt hn
      have hz : r j = 0 := max_eq_left hle
      exact (ne_of_gt hj) hz
    have he : r j = Real.sqrt (Λ j) - 1 := max_eq_right hpos.le
    rw [he, show 1 + (Real.sqrt (Λ j) - 1) = Real.sqrt (Λ j) by ring]
    exact Real.sq_sqrt (hΛ j)
  let p : Fin d → ℝ := fun j => (1 + t * r j) / (1 + r j)
  have hpEq (j : Fin d) : (1 + r j) * p j = 1 + t * r j := by
    unfold p
    rw [mul_comm, div_mul_cancel₀ _ (hdenj j).ne']
  have hp : p ∈ unitCube d := by
    intro j
    constructor
    · exact div_nonneg (by nlinarith [mul_nonneg ht.le (hr j)]) (hdenj j).le
    · apply (div_le_iff₀ (hdenj j)).mpr
      nlinarith [mul_le_mul_of_nonneg_right ht1.le (hr j)]
  obtain ⟨a, f, hfa, hfinj⟩ := osStarIndices S hm hc
  let M : Matrix (Fin m) (Fin d) ℝ := fun i j =>
    if j ∈ S ∧ 0 < r j then
      (if i = a then r j * (1 + r j) else 0) +
      (if i = f j then -(1 + r j) else 0)
    else 0
  have hM (j : Fin d) : colSumAbs M j ≤ Λ j := by
    by_cases hj : j ∈ S ∧ 0 < r j
    · have hne := hfa j hj.1
      have hpos := hdenj j
      have hmul : 0 ≤ r j * (1 + r j) := mul_nonneg (hr j) hpos.le
      have hterm (i : Fin m) :
          |M i j| = (if i = a then r j * (1 + r j) else 0) +
            (if i = f j then 1 + r j else 0) := by
        by_cases hi : i = a
        · subst i
          simp [M, hj, Ne.symm hne, abs_of_nonneg hmul]
        · by_cases hk : i = f j
          · subst i
            simp only [M, hj, hne, ↓reduceIte, zero_add, and_self]
            rw [abs_neg, abs_of_pos hpos]
          · simp [M, hj, hi, hk]
      unfold colSumAbs
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← hrΛ j hj.2]
      exact le_of_eq (by ring)
    · simpa [colSumAbs, M, hj] using hΛ j
  refine ⟨M, p, hM, hp, ?_⟩
  intro b hb
  have hforced (j : Fin d) (hj : j ∈ S) (hrj : 0 < r j) :
      cornerVec b j = 1 := by
    have hact : j ∈ S ∧ 0 < r j := ⟨hj, hrj⟩
    cases he : b j with
    | true => simp [cornerVec, he]
    | false =>
      have hz : cornerVec b j = 0 := by simp [cornerVec, he]
      have hs :
          (∑ k : Fin d, M (f j) k * (cornerVec b k - p k)) =
            (1 + r j) * p j := by
        rw [Finset.sum_eq_single j]
        · simp only [M, if_pos hact, if_neg (hfa j hj), if_true, zero_add, hz]
          ring
        · intro k _ hkj
          by_cases hk : k ∈ S ∧ 0 < r k
          · have hneq : f j ≠ f k := by
              intro heq
              exact hkj (hfinj j hj k hk.1 heq).symm
            simp [M, hk, hfa j hj, hneq]
          · simp [M, hk]
        · simp
      have hi := hb (f j)
      rw [hs, hpEq] at hi
      exact (not_lt_of_ge hi (by linarith [mul_pos ht hrj])).elim
  have hcenter (j : Fin d) (hj : j ∈ S) :
      M a j * (cornerVec b j - p j) = (1 - t) * r j ^ 2 := by
    by_cases hrj : 0 < r j
    · have hact : j ∈ S ∧ 0 < r j := ⟨hj, hrj⟩
      have hne := Ne.symm (hfa j hj)
      simp only [M, if_pos hact, if_true, if_neg hne, add_zero, hforced j hj hrj]
      linear_combination -(r j) * hpEq j
    · have hz : r j = 0 := le_antisymm (le_of_not_gt hrj) (hr j)
      simp [M, hz]
  have hs :
      (∑ j : Fin d, M a j * (cornerVec b j - p j)) = (1 - t) * B := by
    calc
      _ = ∑ j ∈ S, M a j * (cornerVec b j - p j) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        simp [M, hj]
      _ = ∑ j ∈ S, (1 - t) * r j ^ 2 := Finset.sum_congr rfl hcenter
      _ = _ := by rw [← Finset.mul_sum]
  have hi := hb a
  rw [hs] at hi
  exact (not_lt_of_ge hi) hlarge

end SharpHelpers

/-- **Theorem 1.16 (`\label{X:round}`, sharp necessity & sufficiency):**
For prescribed nonnegative upper bounds `Λ : Fin d → ℝ`, the weak one-sided rounding conclusion
holds for every `M` with `∀ j, colSumAbs M j ≤ Λ j` and every `p ∈ [0, 1]^d` if and only if
every subset `S` of size `≤ min d (m - 1)` satisfies `∑ j ∈ S, roundWeight (Λ j) ≤ 1`. -/
theorem theorem_1_16_sharp {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (Λ : Fin d → ℝ) (hΛ : ∀ j, 0 ≤ Λ j) :
    (∀ M : Matrix (Fin m) (Fin d) ℝ, (∀ j, colSumAbs M j ≤ Λ j) →
      ∀ p ∈ unitCube d, ∃ b : Fin d → Bool,
        (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
        ∀ i : Fin m, ∑ j : Fin d, M i j * (cornerVec b j - p j) ≤ 1) ↔
    (∀ S : Finset (Fin d), S.card ≤ min d (m - 1) →
      ∑ j ∈ S, roundWeight (Λ j) ≤ 1) := by
  constructor
  · intro h S hc
    by_contra hn
    obtain ⟨M, p, hM, hp, hbad⟩ :=
      osStar hm Λ hΛ S (le_trans hc (min_le_right _ _)) (lt_of_not_ge hn)
    obtain ⟨b, _, hb⟩ := h M hM p hp
    exact hbad b hb
  · intro h M hM p hp
    apply osWeak M p 1
    apply osMain hm M 1 le_rfl _ p hp
    intro S hc _
    have hd' : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    apply le_trans _ (h S (le_min hd' hc))
    exact Finset.sum_le_sum fun j _ => osWeight_mono (hM j)

section SignedHelpers

variable {d m : ℕ}

private def osSignedGoal (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (R : Finset (Fin m × Bool)) : Prop :=
  let val (b : Fin d → Bool) (r : Fin m × Bool) : ℝ :=
    (if r.2 then -(1 : ℝ) else 1) * ∑ j : Fin d, M r.1 j * (cornerVec b j - p j)
  (∃ b : Fin d → Bool,
    (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
    ∀ r ∈ R, val b r < 1) ∨
  (∃ (b₁ b₂ : Fin d → Bool) (j₀ : Fin d),
    (∀ j, (p j = 0 → b₁ j = false) ∧ (p j = 1 → b₁ j = true)) ∧
    (∀ j, (p j = 0 → b₂ j = false) ∧ (p j = 1 → b₂ j = true)) ∧
    b₂ = Function.update b₁ j₀ (!b₁ j₀) ∧
    0 < roundColWeight M j₀ ∧
    (∀ r ∈ R, val b₁ r ≤ 1) ∧ (R.filter fun r => val b₁ r = 1).card ≤ 1 ∧
    (∀ r ∈ R, val b₂ r ≤ 1) ∧ (R.filter fun r => val b₂ r = 1).card ≤ 1)

private lemma osSignedDistinct (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin d) ℝ) (hW : roundW M Finset.univ ≤ 1)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d)
    (R : Finset (Fin m × Bool))
    (hin : Set.InjOn Prod.fst (R : Set (Fin m × Bool))) :
    osSignedGoal M p R := by
  let σ : Fin m → ℝ := fun i => if (i, true) ∈ R then -1 else 1
  let N : Matrix (Fin m) (Fin d) ℝ := fun i j => σ i * M i j
  have hσ (r : Fin m × Bool) (hr : r ∈ R) :
      σ r.1 = if r.2 then -(1 : ℝ) else 1 := by
    rcases r with ⟨i, b⟩
    cases b with
    | true => simp [σ, hr]
    | false =>
      have hn : (i, true) ∉ R := by
        intro ht
        have he : (i, false) = (i, true) := hin hr ht rfl
        cases he
      simp [σ, hn]
  have habs (i : Fin m) : |σ i| = 1 := by
    unfold σ
    split <;> norm_num
  have hweight (j : Fin d) : roundColWeight N j = roundColWeight M j := by
    unfold roundColWeight colSumAbs
    simp [N, abs_mul, habs]
  have hw (S : Finset (Fin d)) (hc : S.card ≤ m - 1)
      (hi : LinearIndependent ℝ (fun j : S => fun i : Fin m => N i j.1)) :
      (∑ j ∈ S, roundColWeight N j) ≤ roundW M Finset.univ := by
    have hM : LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) := by
      rw [Fintype.linearIndependent_iff] at hi ⊢
      intro g hg
      apply hi g
      funext i
      have he := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he ⊢
      calc
        (∑ j : S, g j * N i j.1) = σ i * ∑ j : S, g j * M i j.1 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          dsimp only [N]
          ring
        _ = 0 := by rw [he, mul_zero]
    simp_rw [hweight]
    exact osWeight_le_W M S hc hM
  have h := osMain hm N _ hW hw p hp
  unfold osSignedGoal
  intro val
  have hv (b : Fin d → Bool) (r : Fin m × Bool) (hr : r ∈ R) :
      val b r = osRow N p (cornerVec b) r.1 := by
    dsimp only [val, osRow, N]
    rw [← hσ r hr, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hgood (b : Fin d → Bool) (hg : osGood N p Finset.univ b) :
      (∀ r ∈ R, val b r ≤ 1) ∧ (R.filter fun r => val b r = 1).card ≤ 1 := by
    constructor
    · intro r hr
      rw [hv b r hr]
      exact hg.1 _ (Finset.mem_univ _)
    · apply Finset.card_le_one.mpr
      intro r hr s hs
      obtain ⟨hr', er⟩ := Finset.mem_filter.mp hr
      obtain ⟨hs', es⟩ := Finset.mem_filter.mp hs
      rw [hv b r hr'] at er
      rw [hv b s hs'] at es
      exact hin hr' hs' (hg.2 _ (Finset.mem_univ _) _ (Finset.mem_univ _) er es)
  rcases h with ⟨b, hb, hrow⟩ | ⟨_, b, c, j, hb, hc, he, hj, hgb, hgc⟩
  · left
    refine ⟨b, osCorner_fixed hb, ?_⟩
    intro r hr
    rw [hv b r hr]
    exact hrow _ (Finset.mem_univ _)
  · right
    rw [hweight] at hj
    exact ⟨b, c, j, osCorner_fixed hb, osCorner_fixed hc, he, hj,
      (hgood b hgb).1, (hgood b hgb).2, (hgood c hgc).1, (hgood c hgc).2⟩

end SignedHelpers

/-- **Delayed-payment tie-set structure (`§18`, for `§19` parity tie-breaking):**
Under `roundW M Finset.univ ≤ 1`, for any `p ∈ [0, 1]^d` and any nonempty selection of signed rows
`R : Finset (Fin m × Bool)` (with sign `+1` for `false` and `-1` for `true`), either there exists
a corner `b` of `F(p)` with ALL selected row increments strictly `< 1`, OR there exist two adjacent
corners `b₁, b₂` of `F(p)` differing on a single coordinate `j*` with `0 < roundColWeight M j*`
such that at each `b_k` all selected row increments are `≤ 1` and AT MOST ONE row equals `1`. -/
theorem one_sided_rounding_strict_or_adjacent_single_tie {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin d) ℝ) (hW : roundW M Finset.univ ≤ 1)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d)
    (R : Finset (Fin m × Bool)) (hRne : R.Nonempty)
    (hRinj : Set.InjOn Prod.fst (R : Set (Fin m × Bool))) :
    let val (b : Fin d → Bool) (r : Fin m × Bool) : ℝ :=
      (if r.2 then -(1 : ℝ) else 1) * ∑ j : Fin d, M r.1 j * (cornerVec b j - p j)
    (∃ b : Fin d → Bool,
      (∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)) ∧
      ∀ r ∈ R, val b r < 1) ∨
    (∃ (b₁ b₂ : Fin d → Bool) (j₀ : Fin d),
      (∀ j, (p j = 0 → b₁ j = false) ∧ (p j = 1 → b₁ j = true)) ∧
      (∀ j, (p j = 0 → b₂ j = false) ∧ (p j = 1 → b₂ j = true)) ∧
      b₂ = Function.update b₁ j₀ (!b₁ j₀) ∧
      0 < roundColWeight M j₀ ∧
      (∀ r ∈ R, val b₁ r ≤ 1) ∧ (R.filter fun r => val b₁ r = 1).card ≤ 1 ∧
      (∀ r ∈ R, val b₂ r ≤ 1) ∧ (R.filter fun r => val b₂ r = 1).card ≤ 1) := by
  exact osSignedDistinct hm M hW p hp R hRinj

end SlabsIllumination
