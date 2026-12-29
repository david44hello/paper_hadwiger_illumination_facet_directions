-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.ThreeSlabsCore
import Mathlib.Tactic

/-!
# Family VW (Appendix C `W:app`): Three Slabs — Matching Parities (`Theorem 1.12`)

Proves `theorem_1_12_proof` (`\label{W:main}`): for a normalized three-slab cube body with row
coefficient caps `0 < M_i < 1`, `R_i = 1 / M_i`, `R = min_i R_i`, one direction in each open
coordinate orthant illuminates `K` (hence `I(K) ≤ 2^d`) under either:
- (i) `max_i M_i ≤ 8 / 11`, or
- (ii) `R_1 + R_2 + R_3 + R > 6 - (R - 1) / 20`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open scoped Classical

private abbrev Triple := Fin 3 → ℝ

private abbrev Signs := Fin 3 → Bool

private def parity {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (∑ i, if s i then 1 else 0) % 2

private def matched {d : ℕ} (b : Fin d → Bool) (s : Signs) : Bool :=
  decide (parity b = parity s)

private lemma parity_lt {n : ℕ} (s : Fin n → Bool) : parity s < 2 := by
  unfold parity
  exact Nat.mod_lt _ (by decide)

private lemma parity_change {n : ℕ} (s t : Fin n → Bool) (i : Fin n)
    (hi : s i ≠ t i) (h : ∀ j, j ≠ i → s j = t j) :
    parity s ≠ parity t := by
  let u : Fin n → ℕ := fun j => if s j then 1 else 0
  let v : Fin n → ℕ := fun j => if t j then 1 else 0
  have he : ∑ j ∈ Finset.univ.erase i, u j =
      ∑ j ∈ Finset.univ.erase i, v j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [u, v, h j (Finset.mem_erase.mp hj).1]
  have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
  have ht := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
  change (∑ j, u j) % 2 ≠ (∑ j, v j) % 2
  rw [← hs, ← ht, he]
  have huv : (u i = 0 ∧ v i = 1) ∨ (u i = 1 ∧ v i = 0) := by
    cases hsi : s i <;> cases hti : t i <;> simp_all [u, v]
  omega

private lemma match_change_sign {d : ℕ} (b : Fin d → Bool) (s t : Signs)
    (i : Fin 3) (hi : s i ≠ t i) (h : ∀ j, j ≠ i → s j = t j) :
    matched b t = !(matched b s) := by
  have hn := parity_change s t i hi h
  have hb := parity_lt b
  have hs := parity_lt s
  have ht := parity_lt t
  unfold matched
  by_cases e : parity b = parity s
  · simp [e, hn]
  · have e' : parity b = parity t := by omega
    simp [e', Ne.symm hn]

private lemma match_change_corner {d : ℕ} (b c : Fin d → Bool) (s : Signs)
    (i : Fin d) (hi : b i ≠ c i) (h : ∀ j, j ≠ i → b j = c j) :
    matched c s = !(matched b s) := by
  have hn := parity_change b c i hi h
  have hb := parity_lt b
  have hc := parity_lt c
  have hs := parity_lt s
  unfold matched
  by_cases e : parity b = parity s
  · have e' : parity c ≠ parity s := by omega
    simp [e, e']
  · have e' : parity c = parity s := by omega
    simp [e, e']

private def turn (S v : Triple) (i : Fin 3) : Triple :=
  fun j => if j = i then S i - v i else v j

private lemma turn_self (S v : Triple) (i : Fin 3) :
    turn S v i i = S i - v i := by
  simp [turn]

private lemma turn_other (S v : Triple) {i j : Fin 3} (h : j ≠ i) :
    turn S v i j = v j := by
  simp [turn, h]

private abbrev Bonus := Bool → Triple → Fin 3 → Prop

private def Loss (S : Triple) (bonus : Bonus) (p : Bool)
    (v : Triple) (i : Fin 3) : Prop :=
  (S i / 2 ≤ v i ∧ ¬ bonus p v i) ∨
  (v i < S i / 2 ∧ bonus (!p) (turn S v i) i)

private def Failure (S : Triple) (bonus : Bonus) (p : Bool) (v : Triple) : Prop :=
  ∃ i, Loss S bonus p v i

private def SafeBonus (S : Triple) (bonus : Bonus) : Prop :=
  ∀ (p : Bool) (x : Triple) (i : Fin 3),
    bonus p (fun j => S j * x j) i →
      1 / 2 ≤ x i ∧ x i < 1 ∧
      (∀ j, j ≠ i → x j < 1 / 2 ∧ x i + x j < 1) ∧
      ¬ bonus (!p) (fun j => S j * x j) i

private def scaledValues (S : Triple) (Y : Fin 3 → Bool → ℝ)
    (s : Signs) : Triple :=
  fun i => S i * Y i (s i)

private def forced {d : ℕ} (S : Triple) (bonus : Bonus)
    (b : Fin d → Bool) (Y : Fin 3 → Bool → ℝ)
    (i : Fin 3) (a : Bool) : Prop :=
  ∃ s : Signs, s i = a ∧ bonus (matched b s) (scaledValues S Y s) i

private def want {d : ℕ} (S : Triple) (bonus : Bonus)
    (b : Fin d → Bool) (Y : Fin 3 → Bool → ℝ)
    (i : Fin 3) (a : Bool) : Prop :=
  forced S bonus b Y i a ∨
    (Y i a < 1 / 2 ∧ ¬ forced S bonus b Y i (!a))

private lemma bool_other {a c : Bool} (h : a ≠ c) : c = !a := by
  cases a <;> cases c <;> simp_all

private lemma forced_info {d : ℕ} {S : Triple} {bonus : Bonus}
    (hsafe : SafeBonus S bonus)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    {i : Fin 3} {a : Bool} (hf : forced S bonus b Y i a) :
    1 / 2 ≤ Y i a ∧ Y i a < 1 ∧
      ∃ s : Signs, s i = a ∧
        ∀ j, j ≠ i → Y j (s j) < 1 / 2 ∧ Y i a + Y j (s j) < 1 := by
  obtain ⟨s, rfl, hs⟩ := hf
  obtain ⟨h₁, h₂, h₃, _⟩ :=
    hsafe (matched b s) (fun j => Y j (s j)) i hs
  exact ⟨h₁, h₂, s, rfl, h₃⟩

private lemma forced_unique {d : ℕ} {S : Triple} {bonus : Bonus}
    (hsafe : SafeBonus S bonus)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    (hY : ∀ i a, Y i (!a) = 1 - Y i a)
    {i : Fin 3} {a : Bool} (hf : forced S bonus b Y i a) :
    ¬ forced S bonus b Y i (!a) := by
  rintro ⟨t, ht, hbt⟩
  obtain ⟨s, hs, hbs⟩ := hf
  obtain ⟨hsi, _, hsj, hno⟩ :=
    hsafe (matched b s) (fun j => Y j (s j)) i hbs
  obtain ⟨hti, _, htj, _⟩ :=
    hsafe (matched b t) (fun j => Y j (t j)) i hbt
  have hne : s i ≠ t i := by
    rw [hs, ht]
    cases a <;> decide
  have he : ∀ j, j ≠ i → s j = t j := by
    intro j hj
    by_contra hn
    have hb := (htj j hj).1
    rw [bool_other hn, hY] at hb
    linarith [(hsj j hj).1]
  have hi : Y i (s i) = Y i (t i) := by
    rw [bool_other hne, hY] at hti ⊢
    linarith
  have hv : scaledValues S Y t = scaledValues S Y s := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [scaledValues, hi]
    · simp only [scaledValues, he j hj]
  rw [match_change_sign b s t i hne he, hv] at hbt
  exact hno hbt

private lemma want_unique {d : ℕ} {S : Triple} {bonus : Bonus}
    (hsafe : SafeBonus S bonus)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    (hY : ∀ i a, Y i (!a) = 1 - Y i a)
    {i : Fin 3} {a c : Bool} (ha : want S bonus b Y i a)
    (hc : want S bonus b Y i c) : a = c := by
  by_contra hn
  rw [bool_other hn] at hc
  rcases ha with ha | ⟨ha, hna⟩ <;> rcases hc with hc | ⟨hc, hnc⟩
  · exact forced_unique hsafe hY ha hc
  · simp only [Bool.not_not] at hnc
    exact hnc ha
  · exact hna hc
  · rw [hY] at hc
    linarith

private lemma want_lt_one {d : ℕ} {S : Triple} {bonus : Bonus}
    (hsafe : SafeBonus S bonus)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    {i : Fin 3} {a : Bool} (ha : want S bonus b Y i a) :
    Y i a < 1 := by
  rcases ha with ha | ⟨ha, _⟩
  · exact (forced_info hsafe ha).2.1
  · linarith

private lemma forced_pair {d : ℕ} {S : Triple} {bonus : Bonus}
    (hsafe : SafeBonus S bonus)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    (hY : ∀ i a, Y i (!a) = 1 - Y i a)
    {i j : Fin 3} {a c : Bool} (hji : j ≠ i)
    (ha : forced S bonus b Y i a) (hc : want S bonus b Y j c) :
    Y i a + Y j c < 1 := by
  obtain ⟨hai, _, s, _, hs⟩ := forced_info hsafe ha
  obtain ⟨hs₁, hs₂⟩ := hs j hji
  by_cases he : s j = c
  · rwa [he] at hs₂
  have hy : Y j c = 1 - Y j (s j) := by
    rw [bool_other he, hY]
  rcases hc with hc | ⟨hc, _⟩
  · obtain ⟨_, _, t, _, ht⟩ := forced_info hsafe hc
    obtain ⟨ht₁, ht₂⟩ := ht i (Ne.symm hji)
    have hn : a ≠ t i := by
      intro e
      rw [e] at hai
      linarith
    rw [bool_other hn, hY] at ht₂
    linarith
  · linarith

private lemma want_pair {d : ℕ} {S : Triple} {bonus : Bonus}
    (hsafe : SafeBonus S bonus)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    (hY : ∀ i a, Y i (!a) = 1 - Y i a)
    {i j : Fin 3} {a c : Bool} (hji : j ≠ i)
    (ha : want S bonus b Y i a) (hc : want S bonus b Y j c) :
    Y i a + Y j c < 1 := by
  rcases ha with ha | ha
  · exact forced_pair hsafe hY hji ha hc
  rcases hc with hc | hc
  · rw [add_comm]
    exact forced_pair hsafe hY (Ne.symm hji) hc (Or.inr ha)
  · linarith [ha.1, hc.1]

private lemma missing_loss {d : ℕ} {S : Triple} {bonus : Bonus}
    (hpos : ∀ i, 0 < S i)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    (hY : ∀ i a, Y i (!a) = 1 - Y i a)
    (s : Signs) (i : Fin 3)
    (hmiss : ¬ want S bonus b Y i (s i))
    (hnear : ∀ j, j ≠ i → Y j (s j) < 1 / 2)
    (hsafe : SafeBonus S bonus) :
    Loss S bonus (matched b s) (scaledValues S Y s) i := by
  by_cases hi : Y i (s i) < 1 / 2
  · right
    constructor
    · change S i * Y i (s i) < S i / 2
      nlinarith [mul_lt_mul_of_pos_left hi (hpos i)]
    have hf : forced S bonus b Y i (!(s i)) := by
      by_contra h
      exact hmiss (Or.inr ⟨hi, h⟩)
    obtain ⟨t, ht, hbt⟩ := hf
    obtain ⟨_, _, hother, _⟩ :=
      hsafe (matched b t) (fun j => Y j (t j)) i hbt
    have hne : s i ≠ t i := by
      rw [ht]
      cases s i <;> decide
    have he : ∀ j, j ≠ i → s j = t j := by
      intro j hj
      by_contra hn
      have hh := (hother j hj).1
      rw [bool_other hn, hY] at hh
      linarith [hnear j hj]
    have hv : scaledValues S Y t = turn S (scaledValues S Y s) i := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [turn_self, scaledValues, ht, hY]
        ring
      · simp only [turn_other _ _ hj, scaledValues, he j hj]
    rwa [match_change_sign b s t i hne he, hv] at hbt
  · left
    constructor
    · change S i / 2 ≤ S i * Y i (s i)
      nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hi) (hpos i).le]
    · intro h
      exact hmiss (Or.inl ⟨s, rfl, h⟩)

private lemma missing_block {d : ℕ} {S : Triple} {bonus : Bonus}
    (hpos : ∀ i, 0 < S i)
    (hsafe : SafeBonus S bonus)
    (hblock : ∀ p v i, Loss S bonus p v i → 1 / 2 < v i)
    {b : Fin d → Bool} {Y : Fin 3 → Bool → ℝ}
    (hY : ∀ i a, Y i (!a) = 1 - Y i a)
    (s : Signs) (i : Fin 3)
    (hmiss : ¬ want S bonus b Y i (s i)) :
    1 / 2 < scaledValues S Y s i := by
  by_cases hi : Y i (s i) < 1 / 2
  · have hf : forced S bonus b Y i (!(s i)) := by
      by_contra h
      exact hmiss (Or.inr ⟨hi, h⟩)
    obtain ⟨t, ht, hbt⟩ := hf
    let u : Signs := fun j => if j = i then s i else t j
    have hui : u i = s i := by simp [u]
    have hu : ¬ want S bonus b Y i (u i) := by rwa [hui]
    have hnear : ∀ j, j ≠ i → Y j (u j) < 1 / 2 := by
      intro j hj
      have hh := (hsafe (matched b t) (fun k => Y k (t k)) i hbt).2.2.1 j hj
      simpa [u, hj] using hh.1
    have h := hblock _ _ _ (missing_loss hpos hY u i hu hnear hsafe)
    simpa [scaledValues, hui] using h
  · have hno : ¬ bonus (matched b s) (scaledValues S Y s) i := by
      intro h
      exact hmiss (Or.inl ⟨s, rfl, h⟩)
    apply hblock (matched b s) (scaledValues S Y s) i
    left
    refine ⟨?_, hno⟩
    change S i / 2 ≤ S i * Y i (s i)
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hi) (hpos i).le]

private lemma positive_pair {a b : ℝ} (ha : a < 1) (hb : b < 1)
    (hab : a + b < 1) : max 0 a + max 0 b < 1 := by
  rcases le_total 0 a with ha' | ha' <;>
    rcases le_total 0 b with hb' | hb'
  · rwa [max_eq_right ha', max_eq_right hb']
  · rw [max_eq_right ha', max_eq_left hb']
    linarith
  · rw [max_eq_left ha', max_eq_right hb']
    linarith
  · rw [max_eq_left ha', max_eq_left hb']
    norm_num

private lemma three_sum_lt (x : Triple)
    (hpair : ∀ i j, i ≠ j → x i + x j < 1)
    (hz : ∃ i, x i = 0) : ∑ i, x i < 1 := by
  obtain ⟨i, hi⟩ := hz
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  fin_cases i
  · change x 0 = 0 at hi
    change x 0 + (x 1 + x 2) < 1
    linarith [hpair 1 2 (by decide)]
  · change x 1 = 0 at hi
    change x 0 + (x 1 + x 2) < 1
    linarith [hpair 0 2 (by decide)]
  · change x 2 = 0 at hi
    change x 0 + (x 1 + x 2) < 1
    linarith [hpair 0 1 (by decide)]

private lemma reflection_complement {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin d → ℝ) (i : Fin 3) (a : Bool) :
    reflectedHeight f i (!a) x = 1 - reflectedHeight f i a x := by
  cases a <;> simp [reflectedHeight]

private def exterior {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (b : Fin d → Bool) : Prop :=
  ∃ i a, reflectedHeight f i a (cornerVec b) ≤ 0

private lemma corner_choice {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (S : Triple) (bonus : Bonus) (hsafe : SafeBonus S bonus)
    (b : Fin d → Bool) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner b w ∧
      (exterior f b → ∀ i a,
        want S bonus b (fun j c => reflectedHeight f j c (cornerVec b)) i a →
        0 < (reflectedHeight f i a).linear w) := by
  classical
  let Y : Fin 3 → Bool → ℝ := fun i a => reflectedHeight f i a (cornerVec b)
  have hY : ∀ i a, Y i (!a) = 1 - Y i a :=
    reflection_complement f (cornerVec b)
  by_cases he : exterior f b
  · let W : Fin 3 → Bool → Prop := want S bonus b Y
    let s : Signs := fun i => if W i true then true else false
    have hs : ∀ i a, W i a → s i = a := by
      intro i a ha
      unfold s
      split_ifs with ht
      · exact want_unique hsafe hY ht ha
      · cases a
        · rfl
        · exact False.elim (ht ha)
    let I : Finset (Fin 3) := Finset.univ.filter fun i => W i (s i)
    let e : Fin 3 → Fin 3 × Bool := fun i => (i, s i)
    let R := I.image e
    let x : Triple := fun i => if i ∈ I then max 0 (Y i (s i)) else 0
    have hi : ∀ i, i ∈ I → W i (s i) := by
      intro i h
      exact (Finset.mem_filter.mp h).2
    have hx : ∀ i, x i < 1 := by
      intro i
      by_cases h : i ∈ I
      · simp only [x, if_pos h]
        exact max_lt (by norm_num) (want_lt_one hsafe (hi i h))
      · simp [x, h]
    have hp : ∀ i j, i ≠ j → x i + x j < 1 := by
      intro i j hij
      by_cases h₁ : i ∈ I
      · by_cases h₂ : j ∈ I
        · simp only [x, if_pos h₁, if_pos h₂]
          exact positive_pair (want_lt_one hsafe (hi i h₁))
            (want_lt_one hsafe (hi j h₂))
            (want_pair hsafe hY (Ne.symm hij) (hi i h₁) (hi j h₂))
        · have hz : x j = 0 := by simp [x, h₂]
          rw [hz, add_zero]
          exact hx i
      · have hz : x i = 0 := by simp [x, h₁]
        rw [hz, zero_add]
        exact hx j
    have hz : ∃ i, x i = 0 := by
      obtain ⟨i, a, ha⟩ := he
      change Y i a ≤ 0 at ha
      refine ⟨i, ?_⟩
      by_cases h : i ∈ I
      · have hlt := want_lt_one hsafe (hi i h)
        have hle : Y i (s i) ≤ 0 := by
          by_cases hsa : a = s i
          · rwa [← hsa]
          · rw [bool_other hsa, hY] at hlt
            linarith
        simp [x, h, max_eq_left hle]
      · simp [x, h]
    have hsum : ∑ r ∈ R, max (0 : ℝ)
        (reflectedHeight f r.1 r.2 (cornerVec b)) < 1 := by
      have hinj : Set.InjOn e ↑I := by
        intro i _ j _ h
        exact congrArg Prod.fst h
      unfold R
      rw [Finset.sum_image hinj]
      have hsum' := three_sum_lt x hp hz
      have heq : ∑ i, x i = ∑ i ∈ I, max 0 (Y i (s i)) := by
        simp only [x, ← Finset.sum_filter]
        simp
      rw [heq] at hsum'
      exact hsum'
    obtain ⟨w, hw, hR⟩ := slab_feasible_of_sum_pos_lt f hNorm b R hsum
    refine ⟨w, hw, ?_⟩
    intro _ i a ha
    have hsa := hs i a ha
    have him : i ∈ I := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by rwa [hsa]⟩
    have hr : (i, a) ∈ R := by
      apply Finset.mem_image.mpr
      exact ⟨i, him, by simp [e, hsa]⟩
    exact hR (i, a) hr
  · obtain ⟨w, hw, _⟩ :=
      slab_feasible_of_sum_pos_lt f hNorm b ∅ (by simp)
    exact ⟨w, hw, fun h => False.elim (he h)⟩

private structure SquareRow (a b A B C D : ℝ) : Prop where
  diagonal : A + D = B + C
  horizontal : |B - A| ≤ 1
  vertical : |C - A| ≤ 1
  value : A + a * (B - A) + b * (C - A) ≤ 0

private lemma SquareRow.swap {a b A B C D : ℝ}
    (h : SquareRow a b A B C D) :
    SquareRow b a A C B D := by
  refine ⟨by linarith [h.diagonal], h.vertical, h.horizontal, ?_⟩
  linarith [h.value]

private lemma SquareRow.flip {a b A B C D : ℝ}
    (h : SquareRow a b A B C D) :
    SquareRow (1 - a) b B A D C := by
  refine ⟨by linarith [h.diagonal], ?_, ?_, ?_⟩
  · rw [abs_sub_comm]
    exact h.horizontal
  · have he : D - B = C - A := by linarith [h.diagonal]
    rw [he]
    exact h.vertical
  · have he : D - B = C - A := by linarith [h.diagonal]
    rw [he]
    nlinarith only [h.value]

private lemma SquareRow.flipY {a b A B C D : ℝ}
    (h : SquareRow a b A B C D) :
    SquareRow a (1 - b) C D A B :=
  h.swap.flip.swap

private lemma SquareRow.opposite {a b A B C D : ℝ}
    (h : SquareRow a b A B C D) :
    SquareRow (1 - a) (1 - b) D C B A :=
  h.flip.flipY

private lemma SquareRow.distance {a b A B C D : ℝ}
    (h : SquareRow a b A B C D) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    A ≤ a + b := by
  have hx := (abs_le.mp h.horizontal).1
  have hy := (abs_le.mp h.vertical).1
  nlinarith only [h.value, mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hy hb]

private lemma SquareRow.bottom {a b A B C D : ℝ}
    (h : SquareRow a b A B C D) (hb : 0 ≤ b) :
    (1 - a) * A + a * B ≤ b := by
  have hy := (abs_le.mp h.vertical).1
  nlinarith only [h.value, mul_le_mul_of_nonneg_left hy hb]

private lemma SquareRow.edge {a b A B C D m : ℝ}
    (h : SquareRow a b A B C D) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : 0 ≤ b) (hA : m < A) (hB : m < B) : m < b := by
  have h₁ := h.bottom hb
  rcases lt_or_eq_of_le ha.1 with ha' | ha'
  · nlinarith only [h₁, mul_le_mul_of_nonneg_left hA.le (sub_nonneg.mpr ha.2),
      mul_lt_mul_of_pos_left hB ha']
  · rw [← ha'] at h₁
    have hA' : A ≤ b := by simpa using h₁
    exact hA.trans_le hA'

private lemma SquareRow.compare {a b A B C D u : ℝ}
    (h : SquareRow a b A B C D) (hab : b ≤ a) (hb : 0 ≤ b)
    (hD : u - 1 ≤ D) :
    (1 - b) * A + b * u ≤ a := by
  have hx := (abs_le.mp h.horizontal).1
  have hd := congrArg (fun z : ℝ => b * z) h.diagonal
  nlinarith only [h.value, hd, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hD hb]

private lemma SquareRow.triangle {a b A B C D m : ℝ}
    (h : SquareRow a b A B C D) (ha : a ≤ 1) (hb : 0 ≤ b)
    (hab : b ≤ a) (hA : m ≤ A) (hB : m ≤ B) (hD : m - 1 ≤ D) :
    m ≤ b := by
  have hd := congrArg (fun z : ℝ => b * z) h.diagonal
  nlinarith only [h.value, hd,
    mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left hD hb]

private lemma SquareRow.three {a b A B C D : ℝ}
    (h : SquareRow a b A B C D)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hA : 1 / 2 < A) (hB : 1 / 2 < B) (hD : 1 / 2 < D) :
    a + (1 - b) < 1 / 2 := by
  have hb' := h.edge ha hb.1 hA hB
  have ha' := h.flip.swap.edge hb (sub_nonneg.mpr ha.2) hB hD
  have hab : a < b := by linarith
  have hC : -(1 / 2 : ℝ) < C := by
    have hd := (abs_le.mp h.horizontal).2
    linarith [h.diagonal]
  have hd := congrArg (fun z : ℝ => a * z) h.diagonal
  have h₁ := mul_lt_mul_of_pos_left hC (sub_pos.mpr hab)
  have h₂ := mul_le_mul_of_nonneg_left hA.le (sub_nonneg.mpr hb.2)
  have h₃ := mul_le_mul_of_nonneg_left hD.le ha.1
  nlinarith only [h.value, hd, h₁, h₂, h₃]

private structure Tile (F : Bool → Triple → Prop) where
  a : ℝ
  b : ℝ
  A : Triple
  B : Triple
  C : Triple
  D : Triple
  p : Bool
  ha : a ∈ Set.Icc (0 : ℝ) 1
  hb : b ∈ Set.Icc (0 : ℝ) 1
  row : ∀ i, SquareRow a b (A i) (B i) (C i) (D i)
  fA : F p A
  fB : F (!p) B
  fC : F (!p) C
  fD : F p D

private def Tile.swap {F : Bool → Triple → Prop} (t : Tile F) : Tile F where
  a := t.b
  b := t.a
  A := t.A
  B := t.C
  C := t.B
  D := t.D
  p := t.p
  ha := t.hb
  hb := t.ha
  row i := (t.row i).swap
  fA := t.fA
  fB := t.fC
  fC := t.fB
  fD := t.fD

private def Tile.flip {F : Bool → Triple → Prop} (t : Tile F) : Tile F where
  a := 1 - t.a
  b := t.b
  A := t.B
  B := t.A
  C := t.D
  D := t.C
  p := !t.p
  ha := ⟨sub_nonneg.mpr t.ha.2, by linarith [t.ha.1]⟩
  hb := t.hb
  row i := (t.row i).flip
  fA := t.fB
  fB := by simpa using t.fA
  fC := by simpa using t.fD
  fD := t.fC

private def Tile.flipY {F : Bool → Triple → Prop} (t : Tile F) : Tile F :=
  t.swap.flip.swap

private lemma Tile.noDiagonal {F : Bool → Triple → Prop} (t : Tile F)
    (hF : ∀ p v, F p v → ∃ i, 1 / 2 < v i)
    (i : Fin 3) (hA : 1 / 2 < t.A i) (hD : 1 / 2 < t.D i) : False := by
  have hd := (t.row i).diagonal
  rcases lt_or_ge (1 / 2 : ℝ) (t.B i) with hB | hB
  · have hdist := (t.row i).three t.ha t.hb hA hB hD
    obtain ⟨j, hj⟩ := hF _ _ t.fC
    have hu := (t.row j).flipY.distance t.ha.1 (sub_nonneg.mpr t.hb.2)
    linarith
  · have hC : 1 / 2 < t.C i := by linarith
    have hdist := (t.row i).swap.three t.hb t.ha hA hC hD
    obtain ⟨j, hj⟩ := hF _ _ t.fB
    have hu := (t.row j).flip.distance (sub_nonneg.mpr t.ha.2) t.hb.1
    linarith

private lemma three_indices {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (r : Fin 3) :
    r = i ∨ r = j ∨ r = k := by
  omega

private lemma arrange_square {F : Bool → Triple → Prop}
    (cut : Fin 3 → ℝ → Prop)
    (hcut : ∀ i x, cut i x → 1 / 2 < x)
    (hF : ∀ p v, F p v → ∃ i, cut i (v i))
    (finish : ∀ t : Tile F, t.p = false → ∀ H L R : Fin 3,
      H ≠ L → H ≠ R → L ≠ R →
      cut H (t.A H) → cut H (t.B H) →
      cut L (t.C L) → cut R (t.D R) →
      (∀ i, cut i (t.C i) → i = L) →
      (∀ i, cut i (t.D i) → i = R) →
      (∀ i, cut i (t.B i) → i = H ∨ i = R) → False)
    (t : Tile F) : False := by
  have hweak : ∀ p v, F p v → ∃ i, 1 / 2 < v i := by
    intro p v hv
    obtain ⟨i, hi⟩ := hF p v hv
    exact ⟨i, hcut i _ hi⟩
  have bottom : ∀ u : Tile F, u.p = false →
      ∀ H, cut H (u.A H) → cut H (u.B H) → False := by
    intro u hu H hA hB
    obtain ⟨L, hC⟩ := hF _ _ u.fC
    obtain ⟨R, hD⟩ := hF _ _ u.fD
    have hb := (u.row H).edge u.ha u.hb.1 (hcut _ _ hA) (hcut _ _ hB)
    have htop : ∀ i, cut i (u.C i) → cut i (u.D i) → False := by
      intro i hc hd
      have h := (u.row i).flipY.edge u.ha (sub_nonneg.mpr u.hb.2)
        (hcut _ _ hc) (hcut _ _ hd)
      linarith
    have hHL : H ≠ L := by
      intro he
      subst L
      exact u.flip.noDiagonal hweak H (hcut _ _ hB) (hcut _ _ hC)
    have hHR : H ≠ R := by
      intro he
      subst R
      exact u.noDiagonal hweak H (hcut _ _ hA) (hcut _ _ hD)
    have hLR : L ≠ R := by
      intro he
      subst R
      exact htop L hC hD
    apply finish u hu H L R hHL hHR hLR hA hB hC hD
    · intro i hi
      rcases three_indices hHL hHR hLR i with rfl | rfl | rfl
      · exact False.elim (u.flip.noDiagonal hweak _ (hcut _ _ hB) (hcut _ _ hi))
      · rfl
      · exact False.elim (htop _ hi hD)
    · intro i hi
      rcases three_indices hHL hHR hLR i with rfl | rfl | rfl
      · exact False.elim (u.noDiagonal hweak _ (hcut _ _ hA) (hcut _ _ hi))
      · exact False.elim (htop _ hC hi)
      · rfl
    · intro i hi
      rcases three_indices hHL hHR hLR i with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (u.flip.noDiagonal hweak _ (hcut _ _ hi) (hcut _ _ hC))
      · exact Or.inr rfl
  have edge : ∀ u : Tile F, ∀ H, cut H (u.A H) → cut H (u.B H) → False := by
    intro u H hA hB
    cases hp : u.p with
    | false => exact bottom u hp H hA hB
    | true =>
      exact bottom u.flip (by simp [Tile.flip, hp]) H hB hA
  obtain ⟨i, hi⟩ := hF _ _ t.fA
  obtain ⟨j, hj⟩ := hF _ _ t.fB
  obtain ⟨k, hk⟩ := hF _ _ t.fC
  obtain ⟨l, hl⟩ := hF _ _ t.fD
  by_cases hij : i = j
  · subst j
    exact edge t i hi hj
  by_cases hik : i = k
  · subst k
    exact edge t.swap i hi hk
  have hjk : j ≠ k := by
    intro h
    subst k
    exact t.flip.noDiagonal hweak j (hcut _ _ hj) (hcut _ _ hk)
  rcases three_indices hij hik hjk l with rfl | rfl | rfl
  · exact t.noDiagonal hweak _ (hcut _ _ hi) (hcut _ _ hl)
  · exact edge t.flip.swap _ hj hl
  · exact edge t.flipY _ hk hl

private def equalScale : Triple := fun _ => 11 / 8

private def equalBonus : Bonus := fun p v i =>
  p = true ∧ 11 / 16 ≤ v i ∧ v i < 7 / 8 ∧
    (∀ j, j ≠ i → v j < 11 / 16 ∧ v i + v j < 11 / 8) ∧
    ((∃ j, j ≠ i ∧ v j < -(5 / 16)) ∨
      (v i < 4 / 5 ∧ ∃ j, j ≠ i ∧ v j < -(1 / 5)) ∨
      (v i < 3 / 4 ∧ ∃ j, j ≠ i ∧ v j < -(1 / 8)))

private lemma equal_safe : SafeBonus equalScale equalBonus := by
  intro p x i h
  simp only [equalBonus, equalScale] at h ⊢
  obtain ⟨hp, h₁, h₂, h₃, _⟩ := h
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro j hj
    obtain ⟨ha, hb⟩ := h₃ j hj
    constructor <;> linarith
  · simp [hp]

private lemma equal_block (p : Bool) (v : Triple) (i : Fin 3)
    (h : Loss equalScale equalBonus p v i) : 1 / 2 < v i := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · simp only [equalScale] at h
    linarith
  · have hu := h.2.2.1
    simp only [turn_self, equalScale] at hu
    linarith

private lemma equal_matched (v : Triple) (i : Fin 3)
    (h : Loss equalScale equalBonus true v i) :
    11 / 16 ≤ v i ∧ ¬ equalBonus true v i := by
  rcases h with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
  · unfold equalScale at h₁
    exact ⟨by linarith only [h₁], h₂⟩
  · have ht := h₂.1
    simp at ht

private lemma equal_opposite_bound (v : Triple) (i : Fin 3)
    (h : Loss equalScale equalBonus true v i)
    (honly : ∀ j, 1 / 2 < v j → j = i)
    (hsmall : v i < 7 / 8) :
    ∀ j, j ≠ i →
      -(5 / 16) ≤ v j ∧
      (v i < 4 / 5 → -(1 / 5) ≤ v j) ∧
      (v i < 3 / 4 → -(1 / 8) ≤ v j) := by
  obtain ⟨ht, hn⟩ := equal_matched v i h
  have ho : ∀ j, j ≠ i → v j < 11 / 16 ∧ v i + v j < 11 / 8 := by
    intro j hj
    have hle : v j ≤ 1 / 2 := le_of_not_gt fun hh => hj (honly j hh)
    constructor <;> linarith
  intro j hj
  constructor
  · by_contra! hh
    exact hn ⟨rfl, ht, hsmall, ho, Or.inl ⟨j, hj, hh⟩⟩
  constructor
  · intro hh
    by_contra! h'
    exact hn ⟨rfl, ht, hsmall, ho, Or.inr (Or.inl ⟨hh, j, hj, h'⟩)⟩
  · intro hh
    by_contra! h'
    exact hn ⟨rfl, ht, hsmall, ho, Or.inr (Or.inr ⟨hh, j, hj, h'⟩)⟩

private lemma equal_unmatched_bound (v : Triple) (i : Fin 3)
    (h : Loss equalScale equalBonus false v i)
    (hl : ∀ j, j ≠ i → -(5 / 16) ≤ v j) :
    23 / 40 ≤ v i ∧
      ((∀ j, j ≠ i → -(1 / 5) ≤ v j) → 5 / 8 ≤ v i) ∧
      ((∀ j, j ≠ i → -(1 / 8) ≤ v j) → 11 / 16 ≤ v i) := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · simp only [equalScale] at h
    refine ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
  · rcases h.2.2.2.2 with ⟨j, hj, h'⟩ |
        ⟨hi, j, hj, h'⟩ | ⟨hi, j, hj, h'⟩
    · rw [turn_other _ _ hj] at h'
      linarith [hl j hj]
    · rw [turn_other _ _ hj] at h'
      simp only [turn_self, equalScale] at hi
      refine ⟨by linarith, ?_, ?_⟩
      · intro ha
        linarith [ha j hj]
      · intro ha
        linarith [ha j hj]
    · rw [turn_other _ _ hj] at h'
      simp only [turn_self, equalScale] at hi
      refine ⟨by linarith, fun _ => by linarith, ?_⟩
      intro ha
      linarith [ha j hj]

private def inverseThreshold (y : ℝ) : ℝ :=
  if 4 / 5 ≤ y then 11 / 16 else if 3 / 4 ≤ y then 4 / 5 else 7 / 8

private lemma inverse_lower (y : ℝ) : 11 / 16 ≤ inverseThreshold y := by
  unfold inverseThreshold
  split_ifs <;> norm_num

private lemma inverse_middle {y : ℝ} (hy : y < 4 / 5) :
    4 / 5 ≤ inverseThreshold y := by
  unfold inverseThreshold
  split_ifs <;> linarith

private lemma inverse_low {y : ℝ} (hy : y < 3 / 4) :
    inverseThreshold y = 7 / 8 := by
  unfold inverseThreshold
  split_ifs <;> linarith

private lemma inverse_bound (v : Triple) (i : Fin 3)
    (h : Loss equalScale equalBonus true v i)
    (honly : ∀ j, 1 / 2 < v j → j = i)
    (hsmall : v i < 7 / 8) (j : Fin 3) (hj : j ≠ i) :
    inverseThreshold (v i) - 1 ≤ v j := by
  obtain ⟨h₁, h₂, h₃⟩ := equal_opposite_bound v i h honly hsmall j hj
  unfold inverseThreshold
  split_ifs with hc hd
  · linarith
  · linarith [h₂ (lt_of_not_ge hc)]
  · linarith [h₃ (lt_of_not_ge hd)]

private lemma equal_last_comparison (a b h l r : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hh : 11 / 16 ≤ h) (hl : 11 / 16 ≤ l)
    (hbottom : 1 / 2 + a * (h - 1 / 2) < b)
    (hleft : b + l - 1 ≤ a) (hright : a + b ≤ 2 - r)
    (hr : 23 / 40 ≤ r)
    (hr₁ : 4 / 5 ≤ h → 4 / 5 ≤ l → 5 / 8 ≤ r)
    (hr₂ : 7 / 8 ≤ h → 7 / 8 ≤ l → 11 / 16 ≤ r)
    (hop₁ : h < 7 / 8 → b * l + (1 - b) * inverseThreshold h ≤ a)
    (hop₂ : l < 7 / 8 → a * h + (1 - a) * inverseThreshold l ≤ b) :
    False := by
  have hbhalf : 1 / 2 < b := by
    nlinarith only [hbottom, mul_nonneg ha.1 (show 0 ≤ h - 1 / 2 by linarith)]
  have hbbase : 1 / 2 + a * (3 / 16) < b := by
    nlinarith only [hbottom, mul_le_mul_of_nonneg_left hh ha.1]
  have hsum : a + b ≤ 57 / 40 := by linarith
  by_cases hhB : h < 7 / 8
  · have hop := hop₁ hhB
    have haT : 11 / 16 ≤ a := by
      nlinarith only [hop, mul_le_mul_of_nonneg_left hl hb.1,
        mul_le_mul_of_nonneg_left (inverse_lower h) (sub_nonneg.mpr hb.2)]
    by_cases hlB : l < 7 / 8
    · have hop' := hop₂ hlB
      have hbT : 11 / 16 ≤ b := by
        nlinarith only [hop', mul_le_mul_of_nonneg_left hh ha.1,
          mul_le_mul_of_nonneg_left (inverse_lower l) (sub_nonneg.mpr ha.2)]
      by_cases hhC : h < 4 / 5
      · by_cases hlC : l < 4 / 5
        · have h₁ := mul_le_mul_of_nonneg_left (inverse_middle hhC)
              (sub_nonneg.mpr hb.2)
          have h₂ := mul_le_mul_of_nonneg_left (inverse_middle hlC)
              (sub_nonneg.mpr ha.2)
          nlinarith only [hop, hop', h₁, h₂, hsum,
            mul_le_mul_of_nonneg_left hl hb.1,
            mul_le_mul_of_nonneg_left hh ha.1]
        · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hlC) hb.1
          have h₂ := mul_le_mul_of_nonneg_left (inverse_lower h)
            (sub_nonneg.mpr hb.2)
          nlinarith only [hop, h₁, h₂, hbT, hsum]
      · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hhC) ha.1
        have h₂ := mul_le_mul_of_nonneg_left (inverse_lower l)
          (sub_nonneg.mpr ha.2)
        nlinarith only [hop', h₁, h₂, haT, hsum]
    · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hlB) hb.1
      have h₂ := mul_le_mul_of_nonneg_left (inverse_lower h)
        (sub_nonneg.mpr hb.2)
      nlinarith only [hop, h₁, h₂, hbhalf, hbbase, hsum]
  · have hhB' := le_of_not_gt hhB
    have hbstrong : 1 / 2 + a * (3 / 8) < b := by
      nlinarith only [hbottom, mul_le_mul_of_nonneg_left hhB' ha.1]
    by_cases hlB : l < 7 / 8
    · have hop := hop₂ hlB
      have h₁ := mul_le_mul_of_nonneg_left hhB' ha.1
      by_cases hlC : l < 4 / 5
      · by_cases hlD : l < 3 / 4
        · rw [inverse_low hlD] at hop
          nlinarith only [hop, h₁, hleft, hl, hsum]
        · have h₂ := mul_le_mul_of_nonneg_left (inverse_middle hlC)
            (sub_nonneg.mpr ha.2)
          nlinarith only [hop, h₁, h₂, hleft, le_of_not_gt hlD, hsum]
      · have h₂ := mul_le_mul_of_nonneg_left (inverse_lower l)
          (sub_nonneg.mpr ha.2)
        have hr' := hr₁ (by linarith) (le_of_not_gt hlC)
        nlinarith only [hop, h₁, h₂, hleft, le_of_not_gt hlC, hright, hr']
    · have hlB' := le_of_not_gt hlB
      have hr' := hr₂ hhB' hlB'
      linarith

private lemma equal_opposite_comparison (a b h l r A B C D E F G H : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hh : 11 / 16 ≤ h) (hl : 11 / 16 ≤ l)
    (hbottom : 1 / 2 + a * (h - 1 / 2) < b)
    (hleft : b + l - 1 ≤ a) (hright : a + b ≤ 2 - r)
    (hr : 23 / 40 ≤ r)
    (hH : SquareRow a b A h C D)
    (hL : SquareRow a b E F l H)
    (hoppH : h < 7 / 8 → inverseThreshold h - 1 ≤ F)
    (hoppL : l < 7 / 8 → inverseThreshold l - 1 ≤ C) :
    (h < 7 / 8 → b * l + (1 - b) * inverseThreshold h ≤ a) ∧
    (l < 7 / 8 → a * h + (1 - a) * inverseThreshold l ≤ b) := by
  have hbhalf : 1 / 2 < b := by
    nlinarith only [hbottom, mul_nonneg ha.1 (show 0 ≤ h - 1 / 2 by linarith)]
  have first : h < 7 / 8 → b * l + (1 - b) * inverseThreshold h ≤ a := by
    intro hs
    by_cases hab : 1 - b ≤ a
    · have hc := hL.flipY.compare hab (sub_nonneg.mpr hb.2) (hoppH hs)
      nlinarith only [hc]
    · have hc := hL.flipY.swap.compare (le_of_not_ge hab) ha.1 (hoppH hs)
      have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ha.2)
      have h₂ := mul_le_mul_of_nonneg_left (inverse_lower h) ha.1
      nlinarith only [hc, h₁, h₂, hbhalf]
  refine ⟨first, ?_⟩
  intro ls
  by_cases hab : 1 - a ≤ b
  · have hc := hH.flip.swap.compare hab (sub_nonneg.mpr ha.2) (hoppL ls)
    nlinarith only [hc]
  · have hc := hH.flip.compare (le_of_not_ge hab) hb.1 (hoppL ls)
    have h₂ := mul_le_mul_of_nonneg_left (inverse_lower l) hb.1
    by_cases hs : h < 7 / 8
    · have hc' := first hs
      have h₃ := mul_le_mul_of_nonneg_left hl hb.1
      have h₄ := mul_le_mul_of_nonneg_left (inverse_lower h)
        (sub_nonneg.mpr hb.2)
      nlinarith only [hc', h₃, h₄, hbhalf, lt_of_not_ge hab]
    · have h₁ := mul_le_mul_of_nonneg_left (le_of_not_gt hs)
        (sub_nonneg.mpr hb.2)
      have h₃ := mul_le_mul_of_nonneg_left (le_of_not_gt hs) ha.1
      nlinarith only [hc, h₁, h₂, h₃, hbottom, hleft, hl, hright, hr]

private lemma equal_double_small (x y z u A B C : ℝ)
    (hx : x < 1) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hz : 1 / 2 < z) (hA : 1 / 2 < A) (hC : u - 1 ≤ C)
    (hrow : SquareRow x y z A B C) :
    1 / 2 < y * (3 / 2 - u) := by
  have hd := congrArg (fun q : ℝ => y * q) hrow.diagonal
  have h₁ := mul_lt_mul_of_pos_left hz (sub_pos.mpr hx)
  have h₂ := mul_le_mul_of_nonneg_left hA.le (sub_nonneg.mpr hyx)
  have h₃ := mul_le_mul_of_nonneg_left hC hy
  nlinarith only [hrow.value, hd, h₁, h₂, h₃]

private lemma equal_double_large (x y z A B C : ℝ)
    (hx : 1 / 2 < x) (hy : 1 / 2 < y) (hs : x + y ≤ 9 / 8)
    (hz : 1 / 2 < z) (hA : 1 / 2 < A)
    (hrow : SquareRow x y z A B C) :
    z < 3 / 4 ∧ 3 / 8 * (z - 1 / 2) < y - 1 / 2 := by
  have hb := hrow.bottom (by linarith)
  have h₁ := mul_lt_mul_of_pos_left hA (show 0 < x by linarith)
  have h₂ : (1 - x) * (z - 1 / 2) < y - 1 / 2 := by
    nlinarith only [hb, h₁]
  constructor
  · by_contra! h
    have h₃ := mul_le_mul_of_nonneg_left h
      (show 0 ≤ 1 - x by linarith)
    nlinarith only [h₂, h₃, hs, hx]
  · have h₃ := mul_le_mul_of_nonneg_right
      (show 3 / 8 ≤ 1 - x by linarith) (sub_nonneg.mpr hz.le)
    nlinarith only [h₂, h₃]

private lemma equal_no_double
    (t : Tile (Failure equalScale equalBonus)) (hp : t.p = false)
    (H L R : Fin 3) (hHL : H ≠ L) (hHR : H ≠ R) (hLR : L ≠ R)
    (hA : 1 / 2 < t.A H) (hB : 1 / 2 < t.B H)
    (hC : 1 / 2 < t.C L) (hD : 1 / 2 < t.D R)
    (hc : ∀ i, 1 / 2 < t.C i → i = L)
    (hb : ∀ i, 1 / 2 < t.B i → i = H ∨ i = R)
    (hR : 1 / 2 < t.B R) : False := by
  have hCy : Failure equalScale equalBonus true t.C := by simpa [hp] using t.fC
  obtain ⟨i, hi⟩ := hCy
  have hei := hc i (equal_block _ _ _ hi)
  subst i
  have hl := (equal_matched _ _ hi).1
  have hy := (t.row H).edge t.ha t.hb.1 hA hB
  have hx := (t.row R).flip.swap.edge t.hb (sub_nonneg.mpr t.ha.2) hR hD
  have hdist := (t.row L).flipY.distance t.ha.1 (sub_nonneg.mpr t.hb.2)
  have hsum : (1 - t.a) + t.b ≤ 2 - t.C L := by linarith
  have hxl : 1 - t.a < 1 := by linarith
  have hyl : t.b < 1 := by linarith
  have hlB : 7 / 8 ≤ t.C L := by
    by_contra! hs
    have hCH := inverse_bound _ _ hi hc hs H hHL
    have hCR := inverse_bound _ _ hi hc hs R (Ne.symm hLR)
    rcases le_total t.b (1 - t.a) with hxy | hxy
    · have hineq := equal_double_small _ _ _ _ _ _ _ hxl t.hb.1 hxy
        hB hA hCH (t.row H).flip
      by_cases hmid : t.C L < 4 / 5
      · have hm := mul_le_mul_of_nonneg_left (inverse_middle hmid) t.hb.1
        nlinarith only [hineq, hm, hsum, hxy, hl]
      · have hm := mul_le_mul_of_nonneg_left (inverse_lower (t.C L)) t.hb.1
        nlinarith only [hineq, hm, hsum, hxy, le_of_not_gt hmid]
    · have hineq := equal_double_small _ _ _ _ _ _ _ hyl
        (sub_nonneg.mpr t.ha.2) hxy hR hD hCR (t.row R).flip.swap
      by_cases hmid : t.C L < 4 / 5
      · have hm := mul_le_mul_of_nonneg_left (inverse_middle hmid)
          (sub_nonneg.mpr t.ha.2)
        nlinarith only [hineq, hm, hsum, hxy, hl]
      · have hm := mul_le_mul_of_nonneg_left (inverse_lower (t.C L))
          (sub_nonneg.mpr t.ha.2)
        nlinarith only [hineq, hm, hsum, hxy, le_of_not_gt hmid]
  have hs : (1 - t.a) + t.b ≤ 9 / 8 := by linarith
  obtain ⟨hHsmall, hHsum⟩ := equal_double_large _ _ _ _ _ _ hx hy hs hB hA (t.row H).flip
  obtain ⟨hRsmall, hRsum⟩ := equal_double_large _ _ _ _ _ _ hy hx
    (by linarith) hR hD (t.row R).flip.swap
  have hBL : t.B L ≤ 1 / 2 := by
    by_contra! h
    rcases hb L h with h | h
    · exact hHL h.symm
    · exact hLR h
  have hpair : t.B H + t.B R < 11 / 8 := by linarith
  have hBy : Failure equalScale equalBonus true t.B := by simpa [hp] using t.fB
  obtain ⟨j, hj⟩ := hBy
  obtain ⟨ht, hn⟩ := equal_matched _ _ hj
  have hj' := hb j (equal_block _ _ _ hj)
  have hlow : -(1 / 8 : ℝ) ≤ t.B L := by
    by_contra! hlow
    rcases hj' with rfl | rfl
    · apply hn
      refine ⟨rfl, ht, by linarith, ?_, Or.inr (Or.inr ⟨hHsmall, L, Ne.symm hHL, hlow⟩)⟩
      intro k hk
      rcases three_indices hHL hHR hLR k with rfl | rfl | rfl
      · exact False.elim (hk rfl)
      · constructor <;> linarith
      · constructor <;> linarith
    · apply hn
      refine ⟨rfl, ht, by linarith, ?_, Or.inr (Or.inr ⟨hRsmall, L, hLR, hlow⟩)⟩
      intro k hk
      rcases three_indices hHL hHR hLR k with rfl | rfl | rfl
      · constructor <;> linarith
      · constructor <;> linarith
      · exact False.elim (hk rfl)
  have hlow' : 7 / 8 - 1 ≤ t.B L := by linarith
  rcases le_total (1 - t.b) t.a with hcmp | hcmp
  · have hcomp := (t.row L).flipY.compare hcmp (sub_nonneg.mpr t.hb.2) hlow'
    have hm := mul_le_mul_of_nonneg_left hlB t.hb.1
    nlinarith only [hcomp, hm, hx]
  · have hcomp := (t.row L).flipY.swap.compare hcmp t.ha.1 hlow'
    have hm := mul_le_mul_of_nonneg_left hlB (sub_nonneg.mpr t.ha.2)
    nlinarith only [hcomp, hm, hy]

private lemma equal_no_square (t : Tile (Failure equalScale equalBonus)) : False := by
  apply arrange_square (fun _ x => 1 / 2 < x) (fun _ _ h => h)
    (fun p v h => by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, equal_block p v i hi⟩) _ t
  intro u hp H L R hHL hHR hLR hA hB hC hD hc hd hb
  have hnot : ¬ 1 / 2 < u.B R :=
    equal_no_double u hp H L R hHL hHR hLR hA hB hC hD hc hb
  have hb' : ∀ i, 1 / 2 < u.B i → i = H := by
    intro i hi
    rcases hb i hi with h | h
    · exact h
    · subst i
      exact False.elim (hnot hi)
  have hBy : Failure equalScale equalBonus true u.B := by simpa [hp] using u.fB
  have hCy : Failure equalScale equalBonus true u.C := by simpa [hp] using u.fC
  have hDy : Failure equalScale equalBonus false u.D := by simpa [hp] using u.fD
  obtain ⟨i, hi⟩ := hBy
  obtain ⟨j, hj⟩ := hCy
  obtain ⟨k, hk⟩ := hDy
  have hi' := hb' i (equal_block _ _ _ hi)
  have hj' := hc j (equal_block _ _ _ hj)
  have hk' := hd k (equal_block _ _ _ hk)
  subst i
  subst j
  subst k
  have hh := (equal_matched _ _ hi).1
  have hl := (equal_matched _ _ hj).1
  have hDH : u.B H - 1 ≤ u.D H := by
    have hy := (abs_le.mp (u.row H).vertical).1
    linarith [(u.row H).diagonal]
  have hDL : u.C L - 1 ≤ u.D L := by
    have hx := (abs_le.mp (u.row L).horizontal).1
    linarith [(u.row L).diagonal]
  have hother : ∀ z : ℝ, z ≤ u.B H → z ≤ u.C L →
      ∀ i, i ≠ R → z - 1 ≤ u.D i := by
    intro z hz hz' i hir
    rcases three_indices hHL hHR hLR i with rfl | rfl | rfl
    · linarith
    · linarith
    · exact False.elim (hir rfl)
  have ht : ∀ i, i ≠ R → -(5 / 16) ≤ u.D i := by
    intro i hir
    linarith [hother (11 / 16) hh hl i hir]
  obtain ⟨hr, hr₁, hr₂⟩ := equal_unmatched_bound _ _ hk ht
  have hr₁' : 4 / 5 ≤ u.B H → 4 / 5 ≤ u.C L → 5 / 8 ≤ u.D R := by
    intro h h'
    apply hr₁
    intro i hir
    linarith [hother (4 / 5) h h' i hir]
  have hr₂' : 7 / 8 ≤ u.B H → 7 / 8 ≤ u.C L → 11 / 16 ≤ u.D R := by
    intro h h'
    apply hr₂
    intro i hir
    linarith [hother (7 / 8) h h' i hir]
  have hleft : u.b + u.C L - 1 ≤ u.a := by
    linarith [(u.row L).flipY.distance u.ha.1 (sub_nonneg.mpr u.hb.2)]
  have hright : u.a + u.b ≤ 2 - u.D R := by
    linarith [(u.row R).opposite.distance (sub_nonneg.mpr u.ha.2)
      (sub_nonneg.mpr u.hb.2)]
  have ha' : u.a < 1 := by
    have hbh := (u.row H).edge u.ha u.hb.1 hA hB
    linarith
  have hbottom : 1 / 2 + u.a * (u.B H - 1 / 2) < u.b := by
    have h₁ := (u.row H).bottom u.hb.1
    have h₂ := mul_lt_mul_of_pos_left hA (sub_pos.mpr ha')
    nlinarith only [h₁, h₂]
  have hopH : u.B H < 7 / 8 → inverseThreshold (u.B H) - 1 ≤ u.B L :=
    fun hs => inverse_bound _ _ hi hb' hs L (Ne.symm hHL)
  have hopL : u.C L < 7 / 8 → inverseThreshold (u.C L) - 1 ≤ u.C H :=
    fun hs => inverse_bound _ _ hj hc hs H hHL
  obtain ⟨hop₁, hop₂⟩ := equal_opposite_comparison
    u.a u.b (u.B H) (u.C L) (u.D R)
    (u.A H) 0 (u.C H) (u.D H) (u.A L) (u.B L) 0 (u.D L)
    u.ha u.hb hh hl hbottom hleft hright hr
    (u.row H) (u.row L) hopH hopL
  exact equal_last_comparison _ _ _ _ _ u.ha u.hb hh hl hbottom hleft hright
    hr hr₁' hr₂' hop₁ hop₂

private def cap (t E : ℝ) : ℝ :=
  max (4 * t / 5) (min (6 * t / 5) (t - E / 10))

private def offset (t : ℝ) (p : Bool) (P Q : ℝ) : ℝ :=
  if min P Q < -(11 / 10) then
    if p then cap t (P + Q + 3) else -cap t (P + Q + 3)
  else if p then -t else t

private lemma cap_lower (t E : ℝ) : 4 * t / 5 ≤ cap t E := by
  exact le_max_left _ _

private lemma cap_upper {t : ℝ} (ht : 0 ≤ t) (E : ℝ) : cap t E ≤ 6 * t / 5 := by
  exact max_le (by linarith) (min_le_left _ _)

private lemma cap_high {t E : ℝ} (ht : 0 ≤ t) (hE : 2 * t ≤ E) :
    cap t E = 4 * t / 5 := by
  unfold cap
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

private lemma cap_linear {t E : ℝ} (hE : -(2 * t) ≤ E) :
    t - E / 10 ≤ cap t E := by
  unfold cap
  exact le_trans (le_min (by linarith) le_rfl) (le_max_right _ _)

private lemma offset_bounds {t : ℝ} (ht : 0 ≤ t) (p : Bool) (P Q : ℝ) :
    -(6 * t / 5) ≤ offset t p P Q ∧ offset t p P Q ≤ 6 * t / 5 := by
  have h₁ := cap_lower t (P + Q + 3)
  have h₂ := cap_upper ht (P + Q + 3)
  unfold offset
  split_ifs <;> constructor <;> linarith

private lemma offset_neg (t : ℝ) (p : Bool) (P Q : ℝ) :
    offset t (!p) P Q = -offset t p P Q := by
  cases p <;> simp [offset] <;> split_ifs <;> simp

private lemma offset_swap (t : ℝ) (p : Bool) (P Q : ℝ) :
    offset t p P Q = offset t p Q P := by
  simp only [offset, min_comm P Q, add_comm P Q]

private def unequalBonus (T : Triple) (t : ℝ) : Bonus := fun p v i =>
  T i ≤ v i ∧
    ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      v j ≤ T j - 1 / 5 ∧ v k ≤ T k - 1 / 5 ∧
      v i < T i + offset t p (v j - T j) (v k - T k)

private def unequalScale (T : Triple) : Triple := fun i => 2 * T i

private lemma other_pair {i j k j' k' : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij' : i ≠ j') (hik' : i ≠ k') (hjk' : j' ≠ k') :
    (j' = j ∧ k' = k) ∨ (j' = k ∧ k' = j) := by
  omega

private lemma unequal_bonus_iff (T : Triple) (t : ℝ) (p : Bool)
    (v : Triple) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    unequalBonus T t p v i ↔
      T i ≤ v i ∧ v j ≤ T j - 1 / 5 ∧ v k ≤ T k - 1 / 5 ∧
      v i < T i + offset t p (v j - T j) (v k - T k) := by
  constructor
  · rintro ⟨hi, j', k', h₁, h₂, h₃, hj', hk', hv⟩
    rcases other_pair hij hik hjk h₁ h₂ h₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hi, hj', hk', hv⟩
    · rw [offset_swap] at hv
      exact ⟨hi, hk', hj', hv⟩
  · rintro ⟨hi, hj, hk, hv⟩
    exact ⟨hi, j, k, hij, hik, hjk, hj, hk, hv⟩

private lemma unequal_safe (T : Triple) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1 / 32)
    (hT : ∀ i, 1 / 2 + 8 * t ≤ T i) (hT' : ∀ i, T i ≤ 3 / 2) :
    SafeBonus (unequalScale T) (unequalBonus T t) := by
  intro p x i h
  let v := fun j => 2 * T j * x j
  change unequalBonus T t p v i at h
  change 1 / 2 ≤ x i ∧ x i < 1 ∧
    (∀ j, j ≠ i → x j < 1 / 2 ∧ x i + x j < 1) ∧
    ¬ unequalBonus T t (!p) v i
  obtain ⟨hi, j, k, hij, hik, hjk, hj, hk, hv⟩ := h
  have h₁ := (offset_bounds ht.le p (v j - T j) (v k - T k)).2
  have hTi : 0 < T i := by linarith [hT i]
  have hxi : 1 / 2 ≤ x i := by
    change T i ≤ 2 * T i * x i at hi
    by_contra! hn
    nlinarith only [hi, mul_lt_mul_of_pos_left hn hTi]
  have hxi' : x i < 11 / 20 := by
    have hvi : 2 * T i * x i < T i + 6 * t / 5 := by
      change v i < T i + 6 * t / 5
      linarith
    by_contra! hn
    nlinarith only [hvi, mul_le_mul_of_nonneg_left hn hTi.le, hT i, ht, ht']
  have hother : ∀ l, l ≠ i → x l ≤ 13 / 30 := by
    intro l hl
    have hvl : v l ≤ T l - 1 / 5 := by
      rcases three_indices hij hik hjk l with rfl | rfl | rfl
      · exact False.elim (hl rfl)
      · exact hj
      · exact hk
    change 2 * T l * x l ≤ T l - 1 / 5 at hvl
    have hTl : 0 < T l := by linarith [hT l]
    by_contra! hn
    nlinarith only [hvl, hT' l, mul_lt_mul_of_pos_left hn hTl]
  refine ⟨hxi, by linarith, ?_, ?_⟩
  · intro l hl
    constructor <;> linarith [hother l hl]
  · intro h'
    have hv' := ((unequal_bonus_iff T t (!p) v hij hik hjk).mp h').2.2.2
    rw [offset_neg] at hv'
    linarith

private lemma unequal_block (T : Triple) (t : ℝ) (ht : 0 < t)
    (p : Bool) (v : Triple) (i : Fin 3)
    (h : Loss (unequalScale T) (unequalBonus T t) p v i) :
    T i - 6 * t / 5 ≤ v i := by
  rcases h with ⟨h, _⟩ | ⟨_, h⟩
  · simp only [unequalScale] at h
    linarith
  · obtain ⟨_, j, k, _, _, _, _, _, hv⟩ := h
    have hu := (offset_bounds ht.le (!p)
      (turn (unequalScale T) v i j - T j)
      (turn (unequalScale T) v i k - T k)).2
    rw [turn_self] at hv
    unfold unequalScale at hv hu
    linarith only [hv, hu]

private lemma unequal_threshold (T : Triple) (t : ℝ)
    (p : Bool) (v : Triple) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : v j ≤ T j - 1 / 5) (hk : v k ≤ T k - 1 / 5)
    (h : Loss (unequalScale T) (unequalBonus T t) p v i) :
    T i + offset t p (v j - T j) (v k - T k) ≤ v i := by
  rcases h with ⟨h₁, h₂⟩ | ⟨_, h₂⟩
  · simp only [unequalScale] at h₁
    by_contra! hn
    exact h₂ ((unequal_bonus_iff T t p v hij hik hjk).mpr
      ⟨by linarith, hj, hk, hn⟩)
  · have hv := ((unequal_bonus_iff T t (!p) _ hij hik hjk).mp h₂).2.2.2
    rw [turn_self, turn_other _ _ (Ne.symm hij),
      turn_other _ _ (Ne.symm hik), offset_neg] at hv
    unfold unequalScale at hv
    linarith

private lemma unequal_designated (T : Triple) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1 / 32)
    (p : Bool) (v : Triple) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : v j ≤ T j - 1 / 5) (hk : v k ≤ T k - 1 / 5)
    (h : Failure (unequalScale T) (unequalBonus T t) p v) :
    T i + offset t p (v j - T j) (v k - T k) ≤ v i := by
  obtain ⟨l, hl⟩ := h
  rcases three_indices hij hik hjk l with rfl | rfl | rfl
  · exact unequal_threshold T t p v hij hik hjk hj hk hl
  · linarith [unequal_block T t ht p v _ hl]
  · linarith [unequal_block T t ht p v _ hl]

private lemma unequal_final_arithmetic
    (a b t TH TL TR l r h₀ h₁ X₀ X₁ Y : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1 / 32)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hX₀ : 0 ≤ X₀) (hX₁ : 0 ≤ X₁) (hY : 0 ≤ Y)
    (hscaled : 3 - 2 * t / 5 < TL + TR + 2 * TH)
    (hscaled' : 3 - 2 * t / 5 < TL + TR + TH + 1 / 2 + 8 * t)
    (htop : l + r + ((1 - a) * X₀ + a * X₁) + (1 - b) * Y ≤ 1 + 2 * (1 - b))
    (hbottom : (1 - a) * h₀ + a * h₁ ≤ b)
    (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (p : Bool)
    (hl : TL + (if p then -t else t) ≤ l)
    (hr : TR + (if p then -t else t) ≤ r)
    (h₀' : TH + (if p then cap t (l + r - TL - TR + Y + X₀)
      else -cap t (l + r - TL - TR + Y + X₀)) ≤ h₀)
    (h₁' : TH + (if p then cap t (l + r - TL - TR + Y + X₁)
      else -cap t (l + r - TL - TR + Y + X₁)) ≤ h₁) :
    False := by
  have hX : 0 ≤ (1 - a) * X₀ + a * X₁ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hX₀) (mul_nonneg ha.1 hX₁)
  have hY' := mul_nonneg (sub_nonneg.mpr hb.2) hY
  cases p with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hl hr h₀' h₁'
    have he₀ : 2 * t ≤ l + r - TL - TR + Y + X₀ := by linarith
    have he₁ : 2 * t ≤ l + r - TL - TR + Y + X₁ := by linarith
    rw [cap_high ht.le he₀] at h₀'
    rw [cap_high ht.le he₁] at h₁'
    have hw₀ := mul_le_mul_of_nonneg_left h₀' (sub_nonneg.mpr ha.2)
    have hw₁ := mul_le_mul_of_nonneg_left h₁' ha.1
    nlinarith only [hw₀, hw₁, hl, hr, htop, hbottom, hscaled, hX, hY']
  | true =>
    simp only [↓reduceIte] at hl hr h₀' h₁'
    have hh₀ : TH + 4 * t / 5 ≤ h₀ := by
      linarith [cap_lower t (l + r - TL - TR + Y + X₀)]
    have hh₁ : TH + 4 * t / 5 ≤ h₁ := by
      linarith [cap_lower t (l + r - TL - TR + Y + X₁)]
    have hw₀ := mul_le_mul_of_nonneg_left hh₀ (sub_nonneg.mpr ha.2)
    have hw₁ := mul_le_mul_of_nonneg_left hh₁ ha.1
    have hb' : TH + 4 * t / 5 ≤ b := by
      nlinarith only [hbottom, hw₀, hw₁]
    have hrho : 1 / 5 < 1 - b := by
      linarith only [hscaled', hl, hr, htop, hX, hY', hb', ht']
    have hlin₀ := cap_linear
      (show -(2 * t) ≤ l + r - TL - TR + Y + X₀ by linarith)
    have hlin₁ := cap_linear
      (show -(2 * t) ≤ l + r - TL - TR + Y + X₁ by linarith)
    have hlow₀ : TH + (t - (l + r - TL - TR + Y + X₀) / 10) ≤ h₀ := by
      linarith
    have hlow₁ : TH + (t - (l + r - TL - TR + Y + X₁) / 10) ≤ h₁ := by
      linarith
    have hmul₀ := mul_le_mul_of_nonneg_left hlow₀ (sub_nonneg.mpr ha.2)
    have hmul₁ := mul_le_mul_of_nonneg_left hlow₁ ha.1
    have hY'' := mul_le_mul_of_nonneg_right hrho.le hY
    nlinarith only [hmul₀, hmul₁, hscaled, htop, hbottom, hl, hr, hX, hY'']

set_option maxHeartbeats 2000000 in
private lemma unequal_slack
    (a b t TH TL TR l r h₀ h₁ XL XR YL YR Z : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1 / 32)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hTH : 1 / 2 + 8 * t ≤ TH)
    (hTL : 1 / 2 + 8 * t ≤ TL)
    (hTR : 1 / 2 + 8 * t ≤ TR)
    (hscaled : 3 - 2 * t / 5 < TL + TR + 2 * TH)
    (hl : TL - 6 * t / 5 ≤ l) (hr : TR - 6 * t / 5 ≤ r)
    (hh₀ : TH - 6 * t / 5 ≤ h₀) (hh₁ : TH - 6 * t / 5 ≤ h₁)
    (hxL : 0 ≤ XL) (hxR : 0 ≤ XR)
    (hyL : 0 ≤ YL) (hyR : 0 ≤ YR) (hz : 0 ≤ Z)
    (hleft : l + a * XL + (1 - b) * YL ≤ a + 1 - b)
    (hright : r + (1 - a) * XR + (1 - b) * YR ≤ 1 - a + 1 - b)
    (hbot : (1 - a) * h₀ + a * h₁ + b * Z ≤ b) :
    (l - TL + 6 * t / 5) + (r - TR + 6 * t / 5) +
      (h₀ - TH + 6 * t / 5) + (h₁ - TH + 6 * t / 5) +
      XL + XR + YL + YR + Z < 4 / 5 := by
  have ha' := sub_nonneg.mpr ha.2
  have hb' := sub_nonneg.mpr hb.2
  have hmin : TH - 6 * t / 5 ≤ b := by
    have m₀ := mul_le_mul_of_nonneg_left hh₀ ha'
    have m₁ := mul_le_mul_of_nonneg_left hh₁ ha.1
    nlinarith only [m₀, m₁, hbot, mul_nonneg hb.1 hz]
  have hl' : l ≤ a + 1 - b := by
    linarith only [hleft, mul_nonneg ha.1 hxL, mul_nonneg hb' hyL]
  have hr' : r ≤ 1 - a + 1 - b := by
    linarith only [hright, mul_nonneg ha' hxR, mul_nonneg hb' hyR]
  have ha₁ : 34 * t / 5 ≤ a := by linarith
  have ha₂ : 34 * t / 5 ≤ 1 - a := by linarith
  have hb₁ : 34 * t / 5 ≤ 1 - b := by linarith
  have hb₂ : 34 * t / 5 ≤ 2 * b := by linarith
  have ht₁ : 34 * t / 5 ≤ 1 := by linarith
  have hdl : 0 ≤ l - TL + 6 * t / 5 := by linarith
  have hdr : 0 ≤ r - TR + 6 * t / 5 := by linarith
  have hd₀ : 0 ≤ h₀ - TH + 6 * t / 5 := by linarith
  have hd₁ : 0 ≤ h₁ - TH + 6 * t / 5 := by linarith
  have e₁ := mul_le_mul_of_nonneg_right ht₁ hdl
  have e₂ := mul_le_mul_of_nonneg_right ht₁ hdr
  have e₃ := mul_le_mul_of_nonneg_right
    (show 34 * t / 5 ≤ 2 * (1 - a) by linarith) hd₀
  have e₄ := mul_le_mul_of_nonneg_right
    (show 34 * t / 5 ≤ 2 * a by linarith) hd₁
  have e₅ := mul_le_mul_of_nonneg_right ha₁ hxL
  have e₆ := mul_le_mul_of_nonneg_right ha₂ hxR
  have e₇ := mul_le_mul_of_nonneg_right hb₁ hyL
  have e₈ := mul_le_mul_of_nonneg_right hb₁ hyR
  have e₉ := mul_le_mul_of_nonneg_right hb₂ hz
  by_contra! hn
  have hbad := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ 34 * t / 5 by linarith)
  have hfalse : (0 : ℝ) < 0 := by
    linear_combination hbad + e₁ + e₂ + e₃ + e₄ + e₅ + e₆ + e₇ + e₈ + e₉ +
      hleft + hright + 2 * hbot + hscaled + (6 / 25) * ht
  exact (lt_irrefl _ hfalse)

set_option maxHeartbeats 4000000 in
private lemma unequal_constant_no_square (T : Triple) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1 / 32)
    (hT : ∀ i, 1 / 2 + 8 * t ≤ T i)
    (hscaled : ∀ H L R : Fin 3, H ≠ L → H ≠ R → L ≠ R →
      3 - 2 * t / 5 < T L + T R + 2 * T H)
    (hscaled' : ∀ H L R : Fin 3, H ≠ L → H ≠ R → L ≠ R →
      3 - 2 * t / 5 < T L + T R + T H + 1 / 2 + 8 * t)
    (p : Bool)
    (q : Tile (fun _ => Failure (unequalScale T) (unequalBonus T t) p)) :
    False := by
  refine arrange_square
    (F := fun _ => Failure (unequalScale T) (unequalBonus T t) p)
    (fun i x => T i - 6 * t / 5 ≤ x) ?_ ?_ ?_ q
  · intro i x hx
    linarith only [hx, hT i, ht]
  · intro _ v hv
    obtain ⟨i, hi⟩ := hv
    exact ⟨i, unequal_block T t ht p v i hi⟩
  intro u _ H L R hHL hHR hLR hA hB hC hD _ _ _
  let XL := u.D L - u.C L + 1
  let XR := u.C R - u.D R + 1
  let YL := u.A L - u.C L + 1
  let YR := u.B R - u.D R + 1
  let Z := u.C H - u.A H + 1
  have hxL : 0 ≤ XL := by
    unfold XL
    linarith only [(abs_le.mp (u.row L).flipY.horizontal).1]
  have hxR : 0 ≤ XR := by
    unfold XR
    linarith only [(abs_le.mp (u.row R).opposite.horizontal).1]
  have hyL : 0 ≤ YL := by
    unfold YL
    linarith only [(abs_le.mp (u.row L).flipY.vertical).1]
  have hyR : 0 ≤ YR := by
    unfold YR
    linarith only [(abs_le.mp (u.row R).opposite.vertical).1]
  have hz : 0 ≤ Z := by
    unfold Z
    linarith only [(abs_le.mp (u.row H).vertical).1]
  have hleft : u.C L + u.a * XL + (1 - u.b) * YL ≤ u.a + 1 - u.b := by
    unfold XL YL
    nlinarith only [(u.row L).flipY.value]
  have hright : u.D R + (1 - u.a) * XR + (1 - u.b) * YR ≤
      1 - u.a + 1 - u.b := by
    unfold XR YR
    nlinarith only [(u.row R).opposite.value]
  have hbot : (1 - u.a) * u.A H + u.a * u.B H + u.b * Z ≤ u.b := by
    unfold Z
    nlinarith only [(u.row H).value]
  have hs := hscaled H L R hHL hHR hLR
  have hs' := hscaled' H L R hHL hHR hLR
  have hsl := unequal_slack u.a u.b t (T H) (T L) (T R)
    (u.C L) (u.D R) (u.A H) (u.B H) XL XR YL YR Z
    ht ht' u.ha u.hb (hT H) (hT L) (hT R) hs
    hC hD hA hB hxL hxR hyL hyR hz hleft hright hbot
  have sL : u.C L - T L + XL + YL < 4 / 5 := by
    linarith only [hsl, hA, hB, hD, hxR, hyR, hz, ht]
  have sR : u.D R - T R + XR + YR < 4 / 5 := by
    linarith only [hsl, hA, hB, hC, hxL, hyL, hz, ht]
  have sA : u.A H - T H + Z < 4 / 5 := by
    linarith only [hsl, hB, hC, hD, hxL, hxR, hyL, hyR, ht]
  have sB : u.B H - T H + Z < 4 / 5 := by
    linarith only [hsl, hA, hC, hD, hxL, hxR, hyL, hyR, ht]
  have eAL : u.A L = u.C L - 1 + YL := by
    unfold YL
    ring
  have eDL : u.D L = u.C L - 1 + XL := by
    unfold XL
    ring
  have eBL : u.B L = u.C L - 2 + XL + YL := by
    linarith only [eAL, eDL, (u.row L).diagonal]
  have eBR : u.B R = u.D R - 1 + YR := by
    unfold YR
    ring
  have eCR : u.C R = u.D R - 1 + XR := by
    unfold XR
    ring
  have eAR : u.A R = u.D R - 2 + XR + YR := by
    linarith only [eBR, eCR, (u.row R).diagonal]
  have eCH : u.C H = u.A H - 1 + Z := by
    unfold Z
    ring
  have eDH : u.D H = u.B H - 1 + Z := by
    linarith only [eCH, (u.row H).diagonal]
  have hAL : u.A L ≤ T L - 1 / 5 := by
    linarith only [sL, eAL, hxL]
  have hAR : u.A R ≤ T R - 1 / 5 := by
    linarith only [sR, eAR]
  have hBL : u.B L ≤ T L - 1 / 5 := by
    linarith only [sL, eBL]
  have hBR : u.B R ≤ T R - 1 / 5 := by
    linarith only [sR, eBR, hxR]
  have hCH : u.C H ≤ T H - 1 / 5 := by
    linarith only [sA, eCH]
  have hCR : u.C R ≤ T R - 1 / 5 := by
    linarith only [sR, eCR, hyR]
  have hDH : u.D H ≤ T H - 1 / 5 := by
    linarith only [sB, eDH]
  have hDL : u.D L ≤ T L - 1 / 5 := by
    linarith only [sL, eDL, hyL]
  have hmA : min (u.A L - T L) (u.A R - T R) < -(11 / 10) :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith only [sR, eAR])
  have hmB : min (u.B L - T L) (u.B R - T R) < -(11 / 10) :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith only [sL, eBL])
  have hmC : ¬ min (u.C H - T H) (u.C R - T R) < -(11 / 10) := by
    apply not_lt.mpr
    apply le_min
    · linarith only [hA, ht', hz, eCH]
    · linarith only [hD, ht', hxR, eCR]
  have hmD : ¬ min (u.D H - T H) (u.D L - T L) < -(11 / 10) := by
    apply not_lt.mpr
    apply le_min
    · linarith only [hB, ht', hz, eDH]
    · linarith only [hC, ht', hxL, eDL]
  have eA : u.A L - T L + (u.A R - T R) + 3 =
      u.C L + u.D R - T L - T R + (YL + YR) + XR := by
    linarith only [eAL, eAR]
  have eB : u.B L - T L + (u.B R - T R) + 3 =
      u.C L + u.D R - T L - T R + (YL + YR) + XL := by
    linarith only [eBL, eBR]
  have ha' := unequal_designated T t ht ht' p u.A
    hHL hHR hLR hAL hAR u.fA
  have hb' := unequal_designated T t ht ht' p u.B
    hHL hHR hLR hBL hBR u.fB
  have hc' := unequal_designated T t ht ht' p u.C
    (Ne.symm hHL) hLR hHR hCH hCR u.fC
  have hd' := unequal_designated T t ht ht' p u.D
    (Ne.symm hHR) (Ne.symm hLR) hHL hDH hDL u.fD
  rw [offset, if_pos hmA, eA] at ha'
  rw [offset, if_pos hmB, eB] at hb'
  rw [offset, if_neg hmC] at hc'
  rw [offset, if_neg hmD] at hd'
  have htop : u.C L + u.D R + ((1 - u.a) * XR + u.a * XL) +
      (1 - u.b) * (YL + YR) ≤ 1 + 2 * (1 - u.b) := by
    rw [mul_add (1 - u.b) YL YR]
    linarith only [hleft, hright]
  have hbottom : (1 - u.a) * u.A H + u.a * u.B H ≤ u.b := by
    linarith only [hbot, mul_nonneg u.hb.1 hz]
  exact unequal_final_arithmetic u.a u.b t (T H) (T L) (T R)
    (u.C L) (u.D R) (u.A H) (u.B H) XR XL (YL + YR)
    ht ht' u.ha hxR hxL (add_nonneg hyL hyR) hs hs'
    htop hbottom u.hb p hc' hd' ha' hb'

private lemma sum_permutation (T : Triple) (H L R : Fin 3)
    (hHL : H ≠ L) (hHR : H ≠ R) (hLR : L ≠ R) :
    T L + T R + T H = T 0 + T 1 + T 2 := by
  fin_cases H <;> fin_cases L <;> fin_cases R <;> simp_all <;> ring

private lemma choose_unequal_scale (M : Triple)
    (hMpos : ∀ i, 0 < M i) (hMlt1 : ∀ i, M i < 1)
    (hHyp :
      let R := fun i => (M i)⁻¹
      let Rmin := min (R 0) (min (R 1) (R 2))
      R 0 + R 1 + R 2 + Rmin > 6 - (Rmin - 1) / 20) :
    ∃ (T : Triple) (t : ℝ),
      0 < t ∧ t ≤ 1 / 32 ∧
      (∀ i, 1 / 2 + 8 * t ≤ T i) ∧
      (∀ i, T i ≤ 3 / 2) ∧
      (∀ i, 2 * T i * M i ≤ 1) ∧
      (∀ H L R : Fin 3, H ≠ L → H ≠ R → L ≠ R →
        3 - 2 * t / 5 < T L + T R + 2 * T H) ∧
      (∀ H L R : Fin 3, H ≠ L → H ≠ R → L ≠ R →
        3 - 2 * t / 5 < T L + T R + T H + 1 / 2 + 8 * t) := by
  let R : Triple := fun i => (M i)⁻¹
  let r := min (R 0) (min (R 1) (R 2))
  let t := min (1 / 32 : ℝ) ((r - 1) / 16)
  let T : Triple := fun i => min (3 / 2) (R i / 2)
  change R 0 + R 1 + R 2 + r > 6 - (r - 1) / 20 at hHyp
  have hR : ∀ i, 1 < R i := by
    intro i
    unfold R
    rw [← one_div]
    exact (lt_div_iff₀ (hMpos i)).mpr (by simpa using hMlt1 i)
  have hr : 1 < r := lt_min (hR 0) (lt_min (hR 1) (hR 2))
  have hr' : ∀ i, r ≤ R i := by
    intro i
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have ht : 0 < t := lt_min (by norm_num) (by linarith)
  have ht' : t ≤ 1 / 32 := min_le_left _ _
  have ht'' : t ≤ (r - 1) / 16 := min_le_right _ _
  have hT : ∀ i, 1 / 2 + 8 * t ≤ T i := by
    intro i
    exact le_min (by linarith) (by linarith [hr' i])
  have hT' : ∀ i, T i ≤ 3 / 2 := fun _ => min_le_left _ _
  have hM : ∀ i, 2 * T i * M i ≤ 1 := by
    intro i
    have hi : T i ≤ R i / 2 := min_le_right _ _
    have he : R i * M i = 1 := inv_mul_cancel₀ (hMpos i).ne'
    nlinarith only [he, mul_le_mul_of_nonneg_right hi (hMpos i).le]
  have hsum : 3 - 2 * t / 5 < T 0 + T 1 + T 2 + 1 / 2 + 8 * t := by
    by_cases hclip : ∃ i, 3 / 2 ≤ R i / 2
    · obtain ⟨i, hi⟩ := hclip
      have he : T i = 3 / 2 := min_eq_left hi
      have h₀ := hT 0
      have h₁ := hT 1
      have h₂ := hT 2
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl <;>
        linarith only [he, h₀, h₁, h₂, ht]
    · push_neg at hclip
      have he : ∀ i, T i = R i / 2 := fun i => min_eq_right (hclip i).le
      rw [he 0, he 1, he 2]
      rcases le_total (1 / 32 : ℝ) ((r - 1) / 16) with h | h
      · have he' : t = 1 / 32 := min_eq_left h
        linarith [hr' 0, hr' 1, hr' 2]
      · have he' : t = (r - 1) / 16 := min_eq_right h
        linarith
  refine ⟨T, t, ht, ht', hT, hT', hM, ?_, ?_⟩
  · intro H L R' hHL hHR hLR
    have he := sum_permutation T H L R' hHL hHR hLR
    linarith [hT H]
  · intro H L R' hHL hHR hLR
    rw [sum_permutation T H L R' hHL hHR hLR]
    exact hsum

private def freeCoordinates {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j => x j ≠ 0 ∧ x j ≠ 1

private def respects {d : ℕ} (p x : Fin d → ℝ) : Prop :=
  ∀ j, (p j = 0 → x j = 0) ∧ (p j = 1 → x j = 1)

private lemma respects_trans {d : ℕ} {p x y : Fin d → ℝ}
    (hpx : respects p x) (hxy : respects x y) : respects p y := by
  intro i
  exact ⟨fun h => (hxy i).1 ((hpx i).1 h),
    fun h => (hxy i).2 ((hpx i).2 h)⟩

private lemma free_mem {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    j ∈ freeCoordinates x ↔ x j ≠ 0 ∧ x j ≠ 1 := by
  simp [freeCoordinates]

private lemma subface_step {d : ℕ} (q v : Fin d → ℝ)
    (hq : q ∈ unitCube d)
    (hv : ∀ j, j ∉ freeCoordinates q → v j = 0)
    (hne : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ q + t • v ∈ unitCube d ∧
      respects q (q + t • v) ∧
      (freeCoordinates (q + t • v)).card < (freeCoordinates q).card := by
  classical
  let J := Finset.univ.filter fun j => v j ≠ 0
  have hJ : J.Nonempty := by
    by_contra hn
    apply hne
    funext j
    by_contra h
    exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let r : Fin d → ℝ := fun j =>
    if 0 < v j then (1 - q j) / v j else -q j / v j
  have hr : ∀ j ∈ J, 0 < r j := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have hf : j ∈ freeCoordinates q := by
      by_contra h
      exact hj' (hv j h)
    obtain ⟨h₀, h₁⟩ := (free_mem q j).mp hf
    have hq₀ := lt_of_le_of_ne (hq j).1 (Ne.symm h₀)
    have hq₁ := lt_of_le_of_ne (hq j).2 h₁
    unfold r
    split_ifs with h
    · exact div_pos (sub_pos.mpr hq₁) h
    · exact div_pos_of_neg_of_neg (by linarith) (by
        exact lt_of_le_of_ne (le_of_not_gt h) hj')
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image J r hJ
  let t := r i
  have ht : 0 < t := hr i hi
  have hcube : q + t • v ∈ unitCube d := by
    intro j
    change 0 ≤ q j + t * v j ∧ q j + t * v j ≤ 1
    by_cases hj : v j = 0
    · simpa [hj] using hq j
    have hm : t ≤ r j :=
      hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    unfold r at hm
    split_ifs at hm with h
    · have hu := (le_div_iff₀ h).mp hm
      constructor
      · linarith [(hq j).1, mul_pos ht h]
      · linarith
    · have hneg : v j < 0 := lt_of_le_of_ne (le_of_not_gt h) hj
      have hu := (le_div_iff_of_neg hneg).mp hm
      constructor
      · linarith
      · linarith [(hq j).2, mul_neg_of_pos_of_neg ht hneg]
  have hrespect : respects q (q + t • v) := by
    intro j
    have hfix : q j = 0 ∨ q j = 1 → v j = 0 := by
      intro h
      apply hv
      rw [free_mem]
      tauto
    constructor
    · intro h
      simp [hfix (Or.inl h), h]
    · intro h
      simp [hfix (Or.inr h), h]
  have hsub : freeCoordinates (q + t • v) ⊆ freeCoordinates q := by
    intro j hj
    rw [free_mem] at hj ⊢
    exact ⟨fun h => hj.1 ((hrespect j).1 h), fun h => hj.2 ((hrespect j).2 h)⟩
  have hi' := (Finset.mem_filter.mp hi).2
  have hif : i ∈ freeCoordinates q := by
    by_contra h
    exact hi' (hv i h)
  have hbound : (q + t • v) i = 0 ∨ (q + t • v) i = 1 := by
    change q i + r i * v i = 0 ∨ q i + r i * v i = 1
    unfold r
    split_ifs with h
    · right
      rw [div_mul_cancel₀ _ hi']
      ring
    · left
      rw [div_mul_cancel₀ _ hi']
      ring
  have hnot : i ∉ freeCoordinates (q + t • v) := by
    rw [free_mem]
    tauto
  have hstrict : freeCoordinates (q + t • v) ⊂ freeCoordinates q :=
    ⟨hsub, fun h => hnot (h hif)⟩
  exact ⟨t, ht, hcube, hrespect, Finset.card_lt_card hstrict⟩

private lemma affine_step {d : ℕ}
    (Y : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (q v : Fin d → ℝ) (t : ℝ) :
    Y (q + t • v) = Y q + t * Y.linear v := by
  have h : Y (q + t • v) = Y q + Y.linear (t • v) := by
    simpa [vadd_eq_add, add_comm] using Y.map_vadd q (t • v)
  rw [h, map_smul, smul_eq_mul]

private lemma thin_target {d : ℕ}
    (Y : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (I : Finset (Fin 3)) (hne : I.Nonempty)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d)
    (hY : ∀ i ∈ I, Y i p = 0) :
    ∃ q : Fin d → ℝ, q ∈ unitCube d ∧ respects p q ∧
      (∀ i ∈ I, Y i q ≤ 0) ∧
      (freeCoordinates q).card < I.card ∧
      ∀ b : Fin d → Bool, respects q (cornerVec b) →
        ∃ i ∈ I, Y i (cornerVec b) ≤ 0 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ x : Fin d → ℝ, x ∈ unitCube d ∧ respects p x ∧
      (∀ i ∈ I, Y i x ≤ 0) ∧ (freeCoordinates x).card = n
  have hP : ∃ n, P n := by
    refine ⟨(freeCoordinates p).card, p, hp, ?_, ?_, rfl⟩
    · exact fun _ => ⟨id, id⟩
    · intro i hi
      exact (hY i hi).le
  obtain ⟨q, hq, hpq, hqY, hcard⟩ := Nat.find_spec hP
  have hzero : ∀ v : Fin d → ℝ,
      (∀ j, j ∉ freeCoordinates q → v j = 0) →
      (∀ i ∈ I, (Y i).linear v ≤ 0) → v = 0 := by
    intro v hv hdir
    by_contra hn
    obtain ⟨t, ht, hcube, hfix, hlt⟩ := subface_step q v hq hv hn
    have hnew : P (freeCoordinates (q + t • v)).card := by
      refine ⟨q + t • v, hcube, respects_trans hpq hfix, ?_, rfl⟩
      intro i hi
      rw [affine_step]
      exact add_nonpos (hqY i hi) (mul_nonpos_of_nonneg_of_nonpos ht.le (hdir i hi))
    have hmin := Nat.find_min' hP hnew
    omega
  have hdim : (freeCoordinates q).card < I.card := by
    let J := freeCoordinates q
    let E : (↥J → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun z j => if h : j ∈ J then z ⟨j, h⟩ else 0
        map_add' := by
          intro x y
          funext j
          by_cases h : j ∈ J <;> simp [h]
        map_smul' := by
          intro c x
          funext j
          by_cases h : j ∈ J <;> simp [h] }
    let L : ((↥J → ℝ) × ℝ) →ₗ[ℝ] (↥I → ℝ) :=
      { toFun := fun z i => (Y i.val).linear (E z.1) + z.2
        map_add' := by
          intro x y
          funext i
          simp [map_add]
          ring
        map_smul' := by
          intro c x
          funext i
          simp [map_smul, smul_eq_mul, mul_add] }
    have hker : ∀ z, L z = 0 → 0 ≤ z.2 → z = 0 := by
      intro z hz hz₂
      have hE : E z.1 = 0 := by
        apply hzero
        · intro j hj
          change j ∉ J at hj
          simp [E, hj]
        · intro i hi
          have he := congrFun hz (⟨i, hi⟩ : ↥I)
          change (Y i).linear (E z.1) + z.2 = 0 at he
          linarith
      have hz₁ : z.1 = 0 := by
        funext j
        have he := congrFun hE j.val
        simpa [E, j.property] using he
      obtain ⟨i, hi⟩ := hne
      have he := congrFun hz (⟨i, hi⟩ : ↥I)
      change (Y i).linear (E z.1) + z.2 = 0 at he
      rw [hE, map_zero, zero_add] at he
      exact Prod.ext hz₁ he
    have hinj : Function.Injective L := by
      intro x y hxy
      have hz : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      by_cases hs : 0 ≤ (x - y).2
      · exact sub_eq_zero.mp (hker _ hz hs)
      · have hz' : L (y - x) = 0 := by rw [map_sub, hxy, sub_self]
        have hs' : 0 ≤ (y - x).2 := by
          change 0 ≤ y.2 - x.2
          change ¬ 0 ≤ x.2 - y.2 at hs
          linarith
        exact (sub_eq_zero.mp (hker _ hz' hs')).symm
    have hd := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_prod, J, Nat.succ_le_iff] using hd
  refine ⟨q, hq, hpq, hqY, hdim, ?_⟩
  intro b hb
  by_contra! hn
  have hv : q - cornerVec b = 0 := by
    apply hzero
    · intro j hj
      rw [free_mem] at hj
      push_neg at hj
      by_cases h : q j = 0
      · simp [h, (hb j).1 h]
      · have h' := hj h
        simp [h', (hb j).2 h']
    · intro i hi
      have he := affine_step (Y i) (cornerVec b) (q - cornerVec b) 1
      simp only [one_smul, add_sub_cancel, one_mul] at he
      linarith [hqY i hi, hn i hi]
  have he := sub_eq_zero.mp hv
  obtain ⟨i, hi⟩ := hne
  have hy := hqY i hi
  rw [he] at hy
  exact (not_lt_of_ge hy) (hn i hi)

private lemma reflected_slope {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (i : Fin 3)
    (s : Bool) (j : Fin d) :
    |(reflectedHeight f i s).linear (Pi.single j (1 : ℝ))| =
      |slabCoeff f i j| := by
  cases s <;> simp [reflectedHeight, slabCoeff]

private lemma fixed_corner {d : ℕ} (q : Fin d → ℝ)
    (h : (freeCoordinates q).card = 0) :
    ∃ b : Fin d → Bool, cornerVec b = q := by
  let b : Fin d → Bool := fun j => decide (q j = 1)
  refine ⟨b, ?_⟩
  funext j
  have hj : j ∉ freeCoordinates q := by
    rw [Finset.card_eq_zero.mp h]
    simp
  rw [free_mem] at hj
  by_cases h₁ : q j = 1
  · simp [cornerVec, b, h₁]
  · have h₀ : q j = 0 := by
      by_contra hn
      exact hj ⟨hn, h₁⟩
    simp [cornerVec, b, h₀]

private lemma rounded_edge {d : ℕ}
    (Y : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (I : Finset (Fin 3)) (S : Triple)
    (hS : ∀ i, 0 < S i)
    (hcoeff : ∀ i j, S i * |(Y i).linear (Pi.single j (1 : ℝ))| ≤ 1)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (hY : ∀ i ∈ I, Y i q ≤ 0)
    (hd : (freeCoordinates q).card ≤ 1) :
    ∃ b : Fin d → Bool, respects q (cornerVec b) ∧
      ∀ i ∈ I, S i * Y i (cornerVec b) ≤ 1 / 2 := by
  by_cases hz : (freeCoordinates q).card = 0
  · obtain ⟨b, hb⟩ := fixed_corner q hz
    refine ⟨b, ?_, ?_⟩
    · rw [hb]
      exact fun _ => ⟨id, id⟩
    · intro i hi
      rw [hb]
      linarith [mul_nonpos_of_nonneg_of_nonpos (hS i).le (hY i hi)]
  have hone : (freeCoordinates q).card = 1 := by omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hone
  let b : Fin d → Bool := fun k => decide (1 / 2 < q k)
  have hfix : respects q (cornerVec b) := by
    intro k
    constructor
    · intro h
      simp [cornerVec, b, h]
    · intro h
      norm_num [cornerVec, b, h]
  let t := cornerVec b j - q j
  have ht : |t| ≤ 1 / 2 := by
    have hq₀ := (hq j).1
    have hq₁ := (hq j).2
    unfold t
    by_cases h : 1 / 2 < q j
    · simp only [cornerVec, b, decide_eq_true h, ↓reduceIte]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hbj : b j = false := decide_eq_false h
      have hz' : cornerVec b j = 0 := by simp [cornerVec, hbj]
      rw [hz']
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : cornerVec b = q + t • Pi.single j (1 : ℝ) := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [t]
    · have hnf : k ∉ freeCoordinates q := by simp [hj, hk]
      rw [free_mem] at hnf
      have hq' : q k = 0 ∨ q k = 1 := by tauto
      have he' : cornerVec b k = q k := by
        rcases hq' with h | h
        · exact ((hfix k).1 h).trans h.symm
        · exact ((hfix k).2 h).trans h.symm
      simp [Pi.single_eq_of_ne hk, he']
  refine ⟨b, hfix, ?_⟩
  intro i hi
  rw [he, affine_step]
  have hm := mul_nonpos_of_nonneg_of_nonpos (hS i).le (hY i hi)
  have habs : |S i * (t * (Y i).linear (Pi.single j (1 : ℝ)))| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (hS i)]
    calc
      _ = |t| * (S i * |(Y i).linear (Pi.single j (1 : ℝ))|) := by ring
      _ ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul ht (hcoeff i j)
          (mul_nonneg (hS i).le (abs_nonneg _)) (by norm_num)
      _ = 1 / 2 := by ring
  nlinarith only [hm, (abs_le.mp habs).2]

private lemma square_from_target {d : ℕ}
    (Y : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (S : Triple)
    (hS : ∀ i, 0 < S i)
    (hcoeff : ∀ i j, S i * |(Y i).linear (Pi.single j (1 : ℝ))| ≤ 1)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (hY : ∀ i, Y i q ≤ 0)
    (hd : (freeCoordinates q).card = 2)
    (s : Signs) (F : Bool → Triple → Prop)
    (hF : ∀ b : Fin d → Bool, respects q (cornerVec b) →
      F (matched b s) (fun i => S i * Y i (cornerVec b))) :
    Nonempty (Tile F) := by
  classical
  obtain ⟨j, k, hjk, hfree⟩ := Finset.card_eq_two.mp hd
  have hj : q j ≠ 0 ∧ q j ≠ 1 := by
    apply (free_mem q j).mp
    simp [hfree]
  have hk : q k ≠ 0 ∧ q k ≠ 1 := by
    apply (free_mem q k).mp
    simp [hfree]
  have hfixed : ∀ l, l ≠ j → l ≠ k → q l = 0 ∨ q l = 1 := by
    intro l hlj hlk
    have h : l ∉ freeCoordinates q := by simp [hfree, hlj, hlk]
    rw [free_mem] at h
    tauto
  let c : Bool → Bool → Fin d → Bool := fun x y l =>
    if l = j then x else if l = k then y else decide (q l = 1)
  have hc : ∀ x y, respects q (cornerVec (c x y)) := by
    intro x y l
    by_cases hlj : l = j
    · subst l
      exact ⟨fun h => (hj.1 h).elim, fun h => (hj.2 h).elim⟩
    by_cases hlk : l = k
    · subst l
      exact ⟨fun h => (hk.1 h).elim, fun h => (hk.2 h).elim⟩
    constructor <;> intro h <;> simp [cornerVec, c, hlj, hlk, h]
  let z := cornerVec (c false false)
  let e : Fin d → Fin d → ℝ := fun l => Pi.single l (1 : ℝ)
  have hpoint (x y : Bool) :
      cornerVec (c x y) =
        z + (if x then (1 : ℝ) else 0) • e j +
          (if y then (1 : ℝ) else 0) • e k := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlj : l = j
    · subst l
      simp [z, cornerVec, c, e, hjk, Pi.single_eq_of_ne hjk]
    by_cases hlk : l = k
    · subst l
      simp [z, cornerVec, c, e, Ne.symm hjk, Pi.single_eq_of_ne (Ne.symm hjk)]
    simp [z, cornerVec, c, e, hlj, hlk,
      Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlk]
  have hqpoint : q = z + q j • e j + q k • e k := by
    funext l
    by_cases hlj : l = j
    · subst l
      simp [z, cornerVec, c, e, hjk, Pi.single_eq_of_ne hjk]
    by_cases hlk : l = k
    · subst l
      simp [z, cornerVec, c, e, Ne.symm hjk, Pi.single_eq_of_ne (Ne.symm hjk)]
    rcases hfixed l hlj hlk with h | h <;>
      simp [z, cornerVec, c, e, hlj, hlk, h,
        Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlk]
  have mx (y : Bool) :
      matched (c true y) s = !(matched (c false y) s) := by
    apply match_change_corner _ _ _ j
    · simp [c]
    · intro l hl
      simp [c, hl]
  have my :
      matched (c false true) s = !(matched (c false false) s) := by
    apply match_change_corner _ _ _ k
    · simp [c, Ne.symm hjk]
    · intro l hl
      simp [c, hl]
  let V : Bool → Bool → Triple :=
    fun x y i => S i * Y i (cornerVec (c x y))
  have hf (x y : Bool) : F (matched (c x y) s) (V x y) :=
    hF (c x y) (hc x y)
  have hB := hf true false
  have hC := hf false true
  have hD := hf true true
  rw [mx] at hB
  rw [my] at hC
  rw [mx, my, Bool.not_not] at hD
  refine ⟨⟨q j, q k, V false false, V true false, V false true, V true true,
    matched (c false false) s, hq j, hq k, ?_, hf false false, hB, hC, hD⟩⟩
  intro i
  let X := S i * (Y i).linear (e j)
  let Z := S i * (Y i).linear (e k)
  have hX : |X| ≤ 1 := by
    unfold X
    rw [abs_mul, abs_of_pos (hS i)]
    exact hcoeff i j
  have hZ : |Z| ≤ 1 := by
    unfold Z
    rw [abs_mul, abs_of_pos (hS i)]
    exact hcoeff i k
  have hv (x y : Bool) :
      V x y i = S i * Y i z + (if x then (1 : ℝ) else 0) * X +
        (if y then (1 : ℝ) else 0) * Z := by
    unfold V
    rw [hpoint, affine_step, affine_step]
    unfold X Z
    ring
  have hval : S i * Y i z + q j * X + q k * Z ≤ 0 := by
    have hu := hY i
    rw [hqpoint, affine_step, affine_step] at hu
    have hm := mul_nonpos_of_nonneg_of_nonpos (hS i).le hu
    unfold X Z
    nlinarith only [hm]
  rw [hv false false, hv true false, hv false true, hv true true]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, add_zero]
  refine ⟨by ring, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    exact hX
  · rw [add_sub_cancel_left]
    exact hZ
  · rw [add_sub_cancel_left, add_sub_cancel_left]
    exact hval

private lemma failure_of_miss {d : ℕ}
    (S : Triple) (bonus : Bonus) (hS : ∀ i, 0 < S i)
    (hsafe : SafeBonus S bonus)
    (hlarge : ∀ p v i, Loss S bonus p v i → 1 / 2 < v i)
    (hmid : ∀ i, 1 < S i)
    (b : Fin d → Bool) (Y : Fin 3 → Bool → ℝ)
    (hY : ∀ i a, Y i (!a) = 1 - Y i a)
    (s : Signs) (hmiss : ∃ i, ¬ want S bonus b Y i (s i)) :
    Failure S bonus (matched b s) (scaledValues S Y s) := by
  obtain ⟨i, hi⟩ := hmiss
  by_cases hn : ∀ j, j ≠ i → Y j (s j) < 1 / 2
  · exact ⟨i, missing_loss hS hY s i hi hn hsafe⟩
  push_neg at hn
  obtain ⟨j, hji, hj⟩ := hn
  by_cases hbj : bonus (matched b s) (scaledValues S Y s) j
  · have hother := (hsafe (matched b s) (fun k => Y k (s k)) j hbj).2.2.1
    have hnear : Y i (s i) < 1 / 2 := (hother i (Ne.symm hji)).1
    have hf : forced S bonus b Y i (!(s i)) := by
      by_contra h
      exact hi (Or.inr ⟨hnear, h⟩)
    have hw : want S bonus b Y j (s j) := Or.inl ⟨s, rfl, hbj⟩
    have hp := forced_pair hsafe hY hji hf hw
    rw [hY] at hp
    linarith
  · refine ⟨j, Or.inl ⟨?_, hbj⟩⟩
    change S j / 2 ≤ S j * Y j (s j)
    nlinarith only [mul_le_mul_of_nonneg_left hj (hS j).le]

private lemma closed_slab_body {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    IsClosed (slabCubeBody f) := by
  have hc : IsClosed (unitCube d) := (isConvexBody_unitCube d).isClosed
  have hf : ∀ i, Continuous (f i) := by
    intro i
    have he : (fun x => f i x) = fun x => f i 0 + (f i).linear x := by
      funext x
      simpa using affine_step (f i) 0 x 1
    rw [show (⇑(f i)) = fun x => f i 0 + (f i).linear x from he]
    exact continuous_const.add ((f i).linear.continuous_of_finiteDimensional)
  have he : slabCubeBody f =
      unitCube d ∩ ⋂ i, (f i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [slabCubeBody]
  rw [he]
  exact hc.inter (isClosed_iInter fun i => isClosed_Icc.preimage (hf i))

set_option maxHeartbeats 2000000 in
private lemma illumination_with_color {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (M S : Triple) (bonus : Bonus)
    (hMbound : ∀ i j, |slabCoeff f i j| ≤ M i)
    (hS : ∀ i, 1 < S i)
    (hSM : ∀ i, S i * M i ≤ 1)
    (hsafe : SafeBonus S bonus)
    (hlarge : ∀ p v i, Loss S bonus p v i → 1 / 2 < v i)
    (color : (Fin d → Bool) → Bool → Bool)
    (g : Signs → Bool → Bool)
    (hc : ∀ b p, color b (!p) = !(color b p))
    (hg : ∀ b s, color b (matched b s) = g s (matched b s))
    (hno : ∀ s : Signs, ∀ t : Tile (fun p => Failure S bonus (g s p)), False) :
    ∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w) := by
  classical
  have hpos : ∀ i, 0 < S i := fun i => by linarith [hS i]
  let B : (Fin d → Bool) → Bonus := fun b p => bonus (color b p)
  have safe : ∀ b, SafeBonus S (B b) := by
    intro b p x i h
    have hh := hsafe (color b p) x i h
    simpa only [B, hc] using hh
  have liftLoss : ∀ b p v i, Loss S (B b) p v i →
      Loss S bonus (color b p) v i := by
    intro b p v i h
    simpa only [Loss, B, hc] using h
  have large : ∀ b p v i, Loss S (B b) p v i → 1 / 2 < v i := by
    intro b p v i h
    exact hlarge _ _ _ (liftLoss b p v i h)
  choose w hw hserve using fun b => corner_choice f hNorm S (B b) (safe b) b
  refine ⟨w, hw, ?_⟩
  intro p hp
  rw [intrinsicFrontier_eq_sdiff (closed_slab_body f)] at hp
  have hpK : p ∈ slabCubeBody f := hp.1
  let s : Signs := fun i => decide (f i p = 1)
  let Y : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun i => reflectedHeight f i (s i)
  let I : Finset (Fin 3) := Finset.univ.filter fun i => Y i p = 0
  have hact : ∀ i a, reflectedHeight f i a p = 0 → s i = a ∧ i ∈ I := by
    intro i a h
    have hsa : s i = a := by
      cases a
      · have hz : f i p = 0 := by simpa [reflectedHeight] using h
        simp [s, hz]
      · have hz : f i p = 1 := by
          simp [reflectedHeight] at h
          linarith
        simp [s, hz]
    refine ⟨hsa, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [Y, hsa] using h
  have hcoeff : ∀ i j, S i * |(Y i).linear (Pi.single j (1 : ℝ))| ≤ 1 := by
    intro i j
    unfold Y
    rw [reflected_slope]
    exact (mul_le_mul_of_nonneg_left (hMbound i j) (hpos i).le).trans (hSM i)
  have finish : ∀ b : Fin d → Bool, respects p (cornerVec b) →
      (∀ i ∈ I, 0 < (Y i).linear (w b)) →
      ∃ v ∈ Set.range w, IlluminatesBy (slabCubeBody f) v p := by
    intro b hb hY
    refine ⟨w b, ⟨b, rfl⟩, slab_illuminatesBy_of_active f hNorm p hpK b ?_
      (w b) (hw b) ?_⟩
    · intro j
      constructor
      · intro h
        have h' := (hb j).1 h
        cases he : b j
        · rfl
        · simp [cornerVec, he] at h'
      · intro h
        have h' := (hb j).2 h
        cases he : b j
        · simp [cornerVec, he] at h'
        · rfl
    · intro i a h
      obtain ⟨hsa, hi⟩ := hact i a h
      subst a
      exact hY i hi
  by_cases hne : I.Nonempty
  · have hY : ∀ i ∈ I, Y i p = 0 := fun i hi => (Finset.mem_filter.mp hi).2
    obtain ⟨q, hq, hpq, hqY, hdim, hext⟩ :=
      thin_target Y I hne p hpK.1 hY
    have he : ∀ b : Fin d → Bool, respects q (cornerVec b) → exterior f b := by
      intro b hb
      obtain ⟨i, _, hi⟩ := hext b hb
      exact ⟨i, s i, hi⟩
    have hmiss : ∀ b : Fin d → Bool, respects q (cornerVec b) →
        (¬ ∀ i ∈ I, 0 < (Y i).linear (w b)) →
        ∃ i ∈ I, ¬ want S (B b) b
          (fun j a => reflectedHeight f j a (cornerVec b)) i (s i) := by
      intro b hb hn
      push_neg at hn
      obtain ⟨i, hi, hle⟩ := hn
      refine ⟨i, hi, ?_⟩
      intro h
      exact (not_lt_of_ge hle) (hserve b (he b hb) i (s i) h)
    by_cases hd : (freeCoordinates q).card ≤ 1
    · obtain ⟨b, hb, hsmall⟩ := rounded_edge Y I S hpos hcoeff q hq hqY hd
      apply finish b (respects_trans hpq hb)
      by_contra hn
      obtain ⟨i, hi, hm⟩ := hmiss b hb hn
      have hbig := missing_block hpos (safe b) (large b)
        (reflection_complement f (cornerVec b)) s i hm
      exact (not_lt_of_ge (hsmall i hi)) hbig
    · have hcard : I.card ≤ 3 := by
        simpa using Finset.card_le_univ I
      have hd' : (freeCoordinates q).card = 2 := by omega
      have hI : I = Finset.univ := by
        apply Finset.eq_univ_of_card
        simp
        omega
      have hqY' : ∀ i, Y i q ≤ 0 := by
        intro i
        exact hqY i (by rw [hI]; simp)
      by_contra hn
      have hF : ∀ b : Fin d → Bool, respects q (cornerVec b) →
          Failure S bonus (g s (matched b s)) (fun i => S i * Y i (cornerVec b)) := by
        intro b hb
        have hbad : ¬ ∀ i ∈ I, 0 < (Y i).linear (w b) :=
          fun h => hn (finish b (respects_trans hpq hb) h)
        obtain ⟨i, _, hm⟩ := hmiss b hb hbad
        obtain ⟨k, hk⟩ := failure_of_miss S (B b) hpos (safe b) (large b) hS b _
          (reflection_complement f (cornerVec b)) s ⟨i, hm⟩
        rw [← hg b s]
        exact ⟨k, liftLoss b _ _ _ hk⟩
      obtain ⟨tile⟩ := square_from_target Y S hpos hcoeff q hq hqY' hd' s
        (fun p => Failure S bonus (g s p)) hF
      exact hno s tile
  · let b : Fin d → Bool := fun j => decide (p j = 1)
    have hb : respects p (cornerVec b) := by
      intro j
      constructor
      · intro h
        simp [cornerVec, b, h]
      · intro h
        simp [cornerVec, b, h]
    exact finish b hb (fun i hi => False.elim (hne ⟨i, hi⟩))

private lemma illumination_from_rule {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (M S : Triple) (bonus : Bonus)
    (hMbound : ∀ i j, |slabCoeff f i j| ≤ M i)
    (hS : ∀ i, 1 < S i)
    (hSM : ∀ i, S i * M i ≤ 1)
    (hsafe : SafeBonus S bonus)
    (hlarge : ∀ p v i, Loss S bonus p v i → 1 / 2 < v i)
    (hno : ∀ t : Tile (Failure S bonus), False) :
    ∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w) := by
  exact illumination_with_color f hNorm M S bonus hMbound hS hSM hsafe hlarge
    (fun _ p => p) (fun _ p => p)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => hno)

private lemma number_from_orthants {d : ℕ}
    (K : Set (Fin d → ℝ)) (w : (Fin d → Bool) → (Fin d → ℝ))
    (hw : Illuminates K (Set.range w)) : illuminationNumber K ≤ 2 ^ d := by
  classical
  let V : Finset (Fin d → ℝ) := Finset.univ.image w
  have he : (V : Set (Fin d → ℝ)) = Set.range w := by
    ext x
    simp [V]
  have hV : Illuminates K (V : Set (Fin d → ℝ)) := by rwa [he]
  have hne : V.Nonempty :=
    ⟨w (fun _ => false), Finset.mem_image.mpr
      ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩
  calc
    illuminationNumber K ≤ V.card :=
      illuminationNumber_le_of_illuminates_body hV hne
    _ ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
    _ = 2 ^ d := by simp [Fintype.card_fun]

/-- **Theorem 1.12 (`\label{W:main}`, App. C):** One light per open coordinate orthant suffices
(so `I(K) ≤ 2^d`) for a normalized three-slab cube body under `(i) max M_i ≤ 8/11` or
`(ii) R₁ + R₂ + R₃ + R > 6 - (R - 1)/20`. -/
theorem theorem_1_12_proof {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (M : Fin 3 → ℝ) (hMpos : ∀ i, 0 < M i) (hMlt1 : ∀ i, M i < 1)
    (hMbound : ∀ i j, |slabCoeff f i j| ≤ M i)
    (hHyp : (∀ i, M i ≤ 8 / 11) ∨
      let R := fun i => (M i)⁻¹
      let Rmin := min (R 0) (min (R 1) (R 2))
      R 0 + R 1 + R 2 + Rmin > 6 - (Rmin - 1) / 20) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  have hlights : ∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w) := by
    rcases hHyp with heq | huneq
    · apply illumination_from_rule f hNorm M equalScale equalBonus hMbound
      · intro i
        norm_num [equalScale]
      · intro i
        unfold equalScale
        linarith [heq i]
      · exact equal_safe
      · exact equal_block
      · exact equal_no_square
    · obtain ⟨T, t, ht, ht', hT, hT', hM, hscaled, hscaled'⟩ :=
        choose_unequal_scale M hMpos hMlt1 huneq
      refine illumination_with_color f hNorm M (unequalScale T) (unequalBonus T t)
        hMbound ?_ hM (unequal_safe T t ht ht' hT hT') ?_
        (fun b p => if parity b = 0 then p else !p)
        (fun s _ => decide (parity s = 0)) ?_ ?_ ?_
      · intro i
        unfold unequalScale
        linarith [hT i]
      · intro p v i h
        linarith [unequal_block T t ht p v i h, hT i]
      · intro b p
        by_cases hb : parity b = 0 <;> simp [hb]
      · intro b s
        have hb := parity_lt b
        have hs := parity_lt s
        by_cases e : parity b = 0
        · simp [matched, e, eq_comm]
        · by_cases e' : parity s = 0
          · simp [matched, e, e']
          · have he : parity b = parity s := by omega
            simp [matched, he, e']
      · intro s
        exact unequal_constant_no_square T t ht ht' hT hscaled hscaled'
          (decide (parity s = 0))
  refine ⟨hlights, ?_⟩
  obtain ⟨w, _, hw⟩ := hlights
  exact number_from_orthants (slabCubeBody f) w hw

end SlabsIllumination
