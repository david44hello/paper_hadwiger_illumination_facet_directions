-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.ThreeSlabsCore
public import SlabsIllumination.OneSidedRounding
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Family X (`§21`): Avoiding Missing Corners (`Theorem 1.19`)

Proves `theorem_1_19_proof` (`\label{X:omit}`): under `(a) Λ_j ≤ 1` for all `j` or
`(b) W < 1 ∧ B_j + W_j < 1` for all `j`, any subset of missing corners `Z` with pairwise Hamming
distance `≥ 3` can be omitted simultaneously, yielding
`I(K) ≤ 2^d - ⌈|Z| / 2^{⌈log₂(d + 1)⌉}⌉` and `I(K) = 2^d ↔ K = C`; and in case `(b)` with a
common witness, distance `≥ 2` suffices, yielding `I(K) ≤ 2^d - ⌈|Z| / 2⌉`.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace SlabsIllumination

set_option maxHeartbeats 1600000

private def omitSeparated {d : ℕ} (k : ℕ) (S : Finset (Fin d → Bool)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → k ≤ boolHammingDist u v

private def omitAdjacent {d : ℕ} (b e : Fin d → Bool) (j : Fin d) : Prop :=
  b j ≠ e j ∧ ∀ k, k ≠ j → b k = e k

private def omitFlip {d : ℕ} (b : Fin d → Bool) (j : Fin d) : Fin d → Bool :=
  Function.update b j (!b j)

private theorem omitFlip_adjacent {d : ℕ} (b : Fin d → Bool) (j : Fin d) :
    omitAdjacent b (omitFlip b j) j := by
  constructor
  · simp [omitFlip]
  · intro k hk
    simp [omitFlip, hk]

private theorem omitAdjacent_ne {d : ℕ} {b e : Fin d → Bool} {j : Fin d}
    (h : omitAdjacent b e j) : b ≠ e := by
  intro he
  exact h.1 (congrFun he j)

private theorem omitAdjacent_dist {d : ℕ} {b e : Fin d → Bool} {j : Fin d}
    (h : omitAdjacent b e j) : boolHammingDist b e = 1 := by
  have hs : (Finset.univ.filter fun i : Fin d => b i ≠ e i) = {j} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hij
      exact hi (h.2 i hij)
    · rintro rfl
      exact h.1
  unfold boolHammingDist
  rw [hs, Finset.card_singleton]

private theorem omitAdjacent_retained {d : ℕ} {S : Finset (Fin d → Bool)}
    (hS : omitSeparated 2 S) {b e : Fin d → Bool} {j : Fin d}
    (hb : b ∈ S) (h : omitAdjacent b e j) : e ∉ S := by
  intro he
  have hh := hS b hb e he (omitAdjacent_ne h)
  rw [omitAdjacent_dist h] at hh
  omega

private theorem omitSeparated_weaken {d : ℕ} {S : Finset (Fin d → Bool)}
    (hS : omitSeparated 3 S) : omitSeparated 2 S := by
  intro u hu v hv huv
  exact le_trans (by decide : 2 ≤ 3) (hS u hu v hv huv)

private theorem omitAdjacent_unique {d : ℕ} {S : Finset (Fin d → Bool)}
    (hS : omitSeparated 3 S) {b c e : Fin d → Bool} {j k : Fin d}
    (hb : b ∈ S) (hc : c ∈ S) (hbe : omitAdjacent b e j)
    (hce : omitAdjacent c e k) : b = c := by
  by_contra hbc
  have hl := hS b hb c hc hbc
  have hs : (Finset.univ.filter fun i : Fin d => b i ≠ c i) ⊆ {j, k} := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    by_contra hm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact hn ((hbe.2 i hm.1).trans (hce.2 i hm.2).symm)
  have hu := Finset.card_le_card hs
  have hp : ({j, k} : Finset (Fin d)).card ≤ 2 := by
    by_cases hjk : j = k
    · simp [hjk]
    · simp [hjk]
  unfold boolHammingDist at hl
  omega

private theorem omitAdjacent_coord_unique {d : ℕ} {b e : Fin d → Bool}
    {j k : Fin d} (hj : omitAdjacent b e j) (hk : omitAdjacent b e k) : j = k := by
  by_contra h
  exact hj.1 (hk.2 j h)

private theorem omit_retained_nonempty {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin d → Bool)} (hS : omitSeparated 2 S) :
    Nonempty {v : Fin d → Bool // v ∉ S} := by
  let b : Fin d → Bool := fun _ => false
  by_cases hb : b ∈ S
  · let j : Fin d := ⟨0, hd⟩
    exact ⟨⟨omitFlip b j, omitAdjacent_retained hS hb (omitFlip_adjacent b j)⟩⟩
  · exact ⟨⟨b, hb⟩⟩

private theorem omit_affine_sub {d : ℕ} (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x y : Fin d → ℝ) : g x - g y = g.linear (x - y) := by
  have h := g.map_vadd y (x - y)
  simp only [vadd_eq_add, sub_add_cancel] at h
  linarith

private theorem omit_affine_expand {d : ℕ} (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x y : Fin d → ℝ) :
    g x - g y = ∑ j : Fin d, g.linear (Pi.single j (1 : ℝ)) * (x j - y j) := by
  have hv : x - y = ∑ j : Fin d, (x j - y j) • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [omit_affine_sub, hv, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem omit_affine_edge {d : ℕ} (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {x y : Fin d → ℝ} {j : Fin d} (hxy : ∀ k, k ≠ j → x k = y k) :
    g x - g y = g.linear (Pi.single j (1 : ℝ)) * (x j - y j) := by
  rw [omit_affine_expand]
  apply Finset.sum_eq_single j
  · intro k _ hk
    rw [hxy k hk, sub_self, mul_zero]
  · simp

private theorem omit_affine_adjacent {d : ℕ} (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {b e : Fin d → Bool} {j : Fin d} (h : omitAdjacent b e j) :
    |g (cornerVec e) - g (cornerVec b)| = |g.linear (Pi.single j (1 : ℝ))| := by
  have hd : |cornerVec e j - cornerVec b j| = 1 := by
    have hn := h.1
    cases hb : b j <;> cases he : e j <;>
      simp [cornerVec, hb, he] at hn ⊢
  rw [omit_affine_edge g (j := j) (by
    intro k hk
    simp [cornerVec, h.2 k hk]), abs_mul, hd, mul_one]

private theorem omit_reflected_nonneg {d m : ℕ}
    {f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ} {x : Fin d → ℝ}
    (hx : x ∈ slabCubeBody f) (i : Fin m) (s : Bool) :
    0 ≤ reflectedHeight f i s x := by
  have hi := hx.2 i
  cases s
  · simpa [reflectedHeight] using hi.1
  · simp [reflectedHeight]
    exact hi.2

private theorem omit_reflected_central {d m : ℕ}
    {f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ} {t : Fin m → ℝ}
    {x : Fin d → ℝ} {i : Fin m}
    (hi : t i ≤ f i x ∧ f i x ≤ 1 - t i) (s : Bool) :
    t i ≤ reflectedHeight f i s x := by
  cases s
  · simpa [reflectedHeight] using hi.1
  · simp [reflectedHeight]
    linarith [hi.2]

private theorem omit_reflected_coeff {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (i : Fin m) (s : Bool) (j : Fin d) :
    |(reflectedHeight f i s).linear (Pi.single j (1 : ℝ))| = |slabCoeff f i j| := by
  cases s <;> simp [reflectedHeight, slabCoeff]

private theorem omit_slab_closed {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    IsClosed (slabCubeBody f) := by
  have hc : ∀ i, Continuous (f i) := by
    intro i
    have he : (fun x => f i x) = fun x => (f i).linear x + f i 0 := by
      funext x
      have h := (f i).map_vadd (0 : Fin d → ℝ) x
      simpa [vadd_eq_add] using h
    rw [show ⇑(f i) = _ from he]
    exact (f i).linear.continuous_of_finiteDimensional.add continuous_const
  have he : slabCubeBody f =
      unitCube d ∩ ⋂ i : Fin m, (f i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [slabCubeBody]
  rw [he]
  exact (isConvexBody_unitCube d).isClosed.inter
    (isClosed_iInter fun i => isClosed_Icc.preimage (hc i))

private theorem omit_corner_extremum {d : ℕ} (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    ∃ b : Fin d → Bool, g (cornerVec b) ≤ g x := by
  let b : Fin d → Bool := fun j => decide (g.linear (Pi.single j (1 : ℝ)) < 0)
  refine ⟨b, sub_nonpos.mp ?_⟩
  rw [omit_affine_expand]
  apply Finset.sum_nonpos
  intro j _
  by_cases hj : g.linear (Pi.single j (1 : ℝ)) < 0
  · have hb : cornerVec b j = 1 := by simp [cornerVec, b, hj]
    rw [hb]
    exact mul_nonpos_of_nonpos_of_nonneg hj.le (sub_nonneg.mpr (hx j).2)
  · have hb : cornerVec b j = 0 := by simp [cornerVec, b, hj]
    rw [hb]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hj) (sub_nonpos.mpr (hx j).1)

private theorem omit_body_eq_cube_of_corners {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (h : ∀ b : Fin d → Bool, cornerVec b ∈ slabCubeBody f) :
    slabCubeBody f = unitCube d := by
  apply Set.Subset.antisymm
  · exact fun _ hx => hx.1
  · intro x hx
    refine ⟨hx, fun i => ⟨?_, ?_⟩⟩
    · obtain ⟨b, hb⟩ := omit_corner_extremum (f i) hx
      exact ((h b).2 i).1.trans hb
    · obtain ⟨b, hb⟩ := omit_corner_extremum (reflectedHeight f i true) hx
      have hn := (omit_reflected_nonneg (h b) i true).trans hb
      simpa [reflectedHeight] using hn

private theorem omit_missing_nonempty {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hne : slabCubeBody f ≠ unitCube d) :
    (Finset.univ.filter fun v : Fin d → Bool =>
      cornerVec v ∉ slabCubeBody f).Nonempty := by
  by_contra hempty
  apply hne
  apply omit_body_eq_cube_of_corners
  intro b
  by_contra hb
  exact hempty ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩

private def omitExterior {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (e : Fin d → Bool) : Prop :=
  ∃ (i : Fin m) (s : Bool), reflectedHeight f i s (cornerVec e) ≤ 0

private def omitExtra {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (S : Finset (Fin d → Bool))
    (e : Fin d → Bool) (i : Fin m) (s : Bool) : Prop :=
  omitSeparated 3 S ∧ reflectedHeight f i s (cornerVec e) = t i ∧
    ∃ b ∈ S, ∃ j : Fin d, omitAdjacent b e j ∧
      reflectedHeight f i s (cornerVec b) = 0 ∧
      ∀ k : Fin m, k ≠ i → slabCoeff f k j = 0

private def omitLow {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (S : Finset (Fin d → Bool))
    (e : Fin d → Bool) (i : Fin m) (s : Bool) : Prop :=
  reflectedHeight f i s (cornerVec e) < t i ∨ omitExtra f t S e i s

private theorem omit_extra_unique {d m : ℕ}
    {f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ} {t : Fin m → ℝ}
    (ht0 : ∀ i, 0 < t i) {S : Finset (Fin d → Bool)}
    {e : Fin d → Bool} {i k : Fin m} {s r : Bool}
    (hi : omitExtra f t S e i s) (hk : omitExtra f t S e k r) :
    (i, s) = (k, r) := by
  obtain ⟨hsep, hie, b, hb, j, hj, hib, hz⟩ := hi
  obtain ⟨_, hke, c, hc, l, hl, hkc, _⟩ := hk
  have hbc := omitAdjacent_unique hsep hb hc hj hl
  subst c
  have hjl := omitAdjacent_coord_unique hj hl
  subst l
  have hik : k = i := by
    by_contra hki
    have hd := omit_affine_adjacent (reflectedHeight f k r) hj
    rw [omit_reflected_coeff, hz k hki, abs_zero, hke, hkc, sub_zero,
      abs_of_pos (ht0 k)] at hd
    exact (ht0 k).ne' hd
  subst k
  have hsr : s = r := by
    cases s <;> cases r <;> simp [reflectedHeight] at hib hkc ⊢ <;> linarith
  subst r
  rfl

private theorem omit_low_le {d m : ℕ}
    {f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ} {t : Fin m → ℝ}
    {S : Finset (Fin d → Bool)} {e : Fin d → Bool} {i : Fin m} {s : Bool}
    (h : omitLow f t S e i s) :
    reflectedHeight f i s (cornerVec e) ≤ t i := by
  rcases h with h | h
  · exact h.le
  · exact h.2.1.le

private theorem omit_feasible_witness {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (e : Fin d → Bool) (R : Finset (Fin m × Bool))
    (z : Fin d → ℝ) (hz : z ∈ unitCube d)
    (hle : ∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec e) ≤
      reflectedHeight f r.1 r.2 z)
    (hsmall : ∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec e) < 1)
    (hunique : ∀ r ∈ R, ∀ q ∈ R,
      reflectedHeight f r.1 r.2 (cornerVec e) = reflectedHeight f r.1 r.2 z →
      reflectedHeight f q.1 q.2 (cornerVec e) = reflectedHeight f q.1 q.2 z →
      r = q) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner e w ∧
      ∀ r ∈ R, 0 < (reflectedHeight f r.1 r.2).linear w := by
  by_cases hne : R.Nonempty
  · by_contra hno
    obtain ⟨lam, hpos, ⟨r, hr, hr1⟩, _, hmax, hone⟩ :=
      slab_infeasible_sep f hNorm e R hne hno
    have hzero : ∀ q ∈ R, 0 < lam q →
        reflectedHeight f q.1 q.2 (cornerVec e) = reflectedHeight f q.1 q.2 z := by
      intro q hq hqpos
      by_contra hneq
      have hlt := lt_of_le_of_ne (hle q hq) hneq
      have hsum :
          ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 (cornerVec e) <
          ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 z := by
        apply Finset.sum_lt_sum
        · intro a ha
          exact mul_le_mul_of_nonneg_left (hle a ha) (hpos a ha)
        · exact ⟨q, hq, mul_lt_mul_of_pos_left hlt hqpos⟩
      exact (not_lt_of_ge (hmax z hz)) hsum
    have heqr := hzero r hr (by rw [hr1]; exact zero_lt_one)
    have hsingle :
        ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 (cornerVec e) =
          lam r * reflectedHeight f r.1 r.2 (cornerVec e) := by
      apply Finset.sum_eq_single_of_mem r hr
      intro q hq hqr
      have hq0 : lam q = 0 := by
        by_contra hn
        have hp : 0 < lam q := lt_of_le_of_ne (hpos q hq) (Ne.symm hn)
        exact hqr (hunique q hq r hr (hzero q hq hp) heqr)
      rw [hq0, zero_mul]
    rw [hsingle, hr1, one_mul] at hone
    exact (not_lt_of_ge hone) (hsmall r hr)
  · apply slab_feasible_of_sum_pos_lt f hNorm e R
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private theorem omit_low_feasible {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t) (S : Finset (Fin d → Bool))
    (e : Fin d → Bool) (he : omitExterior f e ∨ HasCommonWitness f t) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner e w ∧
      ∀ (i : Fin m) (s : Bool), omitLow f t S e i s →
        0 < (reflectedHeight f i s).linear w := by
  let R := Finset.univ.filter fun r : Fin m × Bool => omitLow f t S e r.1 r.2
  have hR : ∀ r ∈ R, omitLow f t S e r.1 r.2 := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  have hsmall : ∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec e) < 1 := by
    intro r hr
    exact lt_of_le_of_lt (omit_low_le (hR r hr))
      (lt_of_le_of_lt (ht1 r.1) (by norm_num))
  have hwit : ∃ z ∈ unitCube d,
      (∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec e) ≤
        reflectedHeight f r.1 r.2 z) ∧
      (∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec e) =
        reflectedHeight f r.1 r.2 z →
        omitExtra f t S e r.1 r.2 ∨
          reflectedHeight f r.1 r.2 (cornerVec e) ≤ 0) := by
    rcases he with ⟨i, s, his⟩ | ⟨z, hz, hzc⟩
    · obtain ⟨z, hz, hzc⟩ := hWit i
      have hsame : ∀ r ∈ R, r.1 = i → r.2 = s := by
        rintro ⟨k, r⟩ hr hki
        change k = i at hki
        subst k
        have hl := omit_low_le (hR (i, r) hr)
        change reflectedHeight f i r (cornerVec e) ≤ t i at hl
        change r = s
        cases r <;> cases s <;>
          simp [reflectedHeight] at his hl ⊢ <;> linarith [ht1 i]
      refine ⟨z, hz.1, ?_, ?_⟩
      · intro r hr
        by_cases hri : r.1 = i
        · rw [hsame r hr hri, hri]
          exact his.trans (omit_reflected_nonneg hz i s)
        · exact (omit_low_le (hR r hr)).trans
            (omit_reflected_central (hzc r.1 hri) r.2)
      · intro r hr heq
        by_cases hri : r.1 = i
        · right
          rw [hsame r hr hri, hri]
          exact his
        · left
          rcases hR r hr with hlt | hex
          · have hh := omit_reflected_central (hzc r.1 hri) r.2
            exact False.elim (by linarith)
          · exact hex
    · refine ⟨z, hz.1, ?_, ?_⟩
      · intro r hr
        exact (omit_low_le (hR r hr)).trans (omit_reflected_central (hzc r.1) r.2)
      · intro r hr heq
        left
        rcases hR r hr with hlt | hex
        · have hh := omit_reflected_central (hzc r.1) r.2
          exact False.elim (by linarith)
        · exact hex
  obtain ⟨z, hz, hle, heq⟩ := hwit
  have hfeas : ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner e w ∧
      ∀ r ∈ R, 0 < (reflectedHeight f r.1 r.2).linear w := by
    by_cases hne : R.Nonempty
    · by_contra hno
      obtain ⟨lam, hpos, ⟨r, hr, hr1⟩, hbound, hmax, hone⟩ :=
        slab_infeasible_sep f hNorm e R hne hno
      have hsupport : ∀ q ∈ R, 0 < lam q →
          omitExtra f t S e q.1 q.2 ∨
            reflectedHeight f q.1 q.2 (cornerVec e) ≤ 0 := by
        intro q hq hqp
        apply heq q hq
        by_contra hn
        have hlt := lt_of_le_of_ne (hle q hq) hn
        have hsum :
            ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 (cornerVec e) <
            ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 z := by
          apply Finset.sum_lt_sum
          · intro a ha
            exact mul_le_mul_of_nonneg_left (hle a ha) (hpos a ha)
          · exact ⟨q, hq, mul_lt_mul_of_pos_left hlt hqp⟩
        exact (not_lt_of_ge (hmax z hz)) hsum
      by_cases hex : ∃ q ∈ R, omitExtra f t S e q.1 q.2
      · obtain ⟨q, hq, hqex⟩ := hex
        have hu :
            ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 (cornerVec e) ≤
              ∑ a ∈ R, if a = q then t q.1 else (0 : ℝ) := by
          apply Finset.sum_le_sum
          intro a ha
          by_cases haq : a = q
          · subst a
            rw [if_pos rfl, hqex.2.1]
            exact mul_le_of_le_one_left (ht0 q.1).le (hbound q hq)
          · rw [if_neg haq]
            by_cases hp : 0 < lam a
            · rcases hsupport a ha hp with haex | han
              · exact False.elim (haq (omit_extra_unique ht0 haex hqex))
              · exact mul_nonpos_of_nonneg_of_nonpos hp.le han
            · have h0 := le_antisymm (le_of_not_gt hp) (hpos a ha)
              rw [h0, zero_mul]
        simp [hq] at hu
        linarith [ht1 q.1]
      · have hu :
            ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 (cornerVec e) ≤ 0 := by
          apply Finset.sum_nonpos
          intro a ha
          by_cases hp : 0 < lam a
          · rcases hsupport a ha hp with haex | han
            · exact False.elim (hex ⟨a, ha, haex⟩)
            · exact mul_nonpos_of_nonneg_of_nonpos hp.le han
          · have h0 := le_antisymm (le_of_not_gt hp) (hpos a ha)
            rw [h0, zero_mul]
        linarith
    · apply slab_feasible_of_sum_pos_lt f hNorm e R
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  obtain ⟨w, hw, hwR⟩ := hfeas
  refine ⟨w, hw, fun i s his => hwR (i, s) ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩

private theorem omit_negative_feasible {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    {b e : Fin d → Bool} {j : Fin d} (hbe : omitAdjacent b e j) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner e w ∧
      ∀ (i : Fin m) (s : Bool), reflectedHeight f i s (cornerVec b) < 0 →
        0 < (reflectedHeight f i s).linear w := by
  obtain ⟨z, hz, hzj⟩ : ∃ z ∈ slabCubeBody f, z j = cornerVec b j := by
    cases hb : b j
    · simpa [cornerVec, hb] using (hNorm.2.2.1 j).1
    · simpa [cornerVec, hb] using (hNorm.2.2.1 j).2
  let x := cornerVec e + (z - cornerVec b)
  have hx : x ∈ unitCube d := by
    intro k
    by_cases hkj : k = j
    · subst k
      simpa [x, hzj] using (cornerVec_mem_unitCube e j)
    · have heq : cornerVec e k = cornerVec b k := by
        simp [cornerVec, hbe.2 k hkj]
      have hxk : x k = z k := by
        simp only [x, Pi.add_apply, Pi.sub_apply, heq]
        ring
      rw [hxk]
      exact hz.1 k
  let R := Finset.univ.filter fun r : Fin m × Bool =>
    reflectedHeight f r.1 r.2 (cornerVec b) < 0
  have hlt : ∀ r ∈ R,
      reflectedHeight f r.1 r.2 (cornerVec e) < reflectedHeight f r.1 r.2 x := by
    intro r hr
    have hn := (Finset.mem_filter.mp hr).2
    have h0 := omit_reflected_nonneg hz r.1 r.2
    have heq :
        reflectedHeight f r.1 r.2 x - reflectedHeight f r.1 r.2 (cornerVec e) =
          reflectedHeight f r.1 r.2 z - reflectedHeight f r.1 r.2 (cornerVec b) := by
      rw [omit_affine_sub, omit_affine_sub]
      simp [x]
    linarith
  have hfeas : ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner e w ∧
      ∀ r ∈ R, 0 < (reflectedHeight f r.1 r.2).linear w := by
    by_cases hne : R.Nonempty
    · by_contra hno
      obtain ⟨lam, hpos, ⟨r, hr, hr1⟩, _, hmax, _⟩ :=
        slab_infeasible_sep f hNorm e R hne hno
      have hsum :
          ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 (cornerVec e) <
            ∑ a ∈ R, lam a * reflectedHeight f a.1 a.2 x := by
        apply Finset.sum_lt_sum
        · intro a ha
          exact mul_le_mul_of_nonneg_left (hlt a ha).le (hpos a ha)
        · exact ⟨r, hr, mul_lt_mul_of_pos_left (hlt r hr) (by rw [hr1]; exact zero_lt_one)⟩
      exact (not_lt_of_ge (hmax x hx)) hsum
    · apply slab_feasible_of_sum_pos_lt f hNorm e R
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  obtain ⟨w, hw, hwR⟩ := hfeas
  refine ⟨w, hw, fun i s his => hwR (i, s) ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩

private theorem omit_two_largest_ge {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) (j : Fin d) :
    |M i j| ≤ colTwoLargest M j := by
  unfold colTwoLargest
  split
  · rename_i hm
    have hi := i.isLt
    omega
  · split
    · rename_i hm
      have hi : i = ⟨0, by omega⟩ := by
        apply Fin.ext
        omega
      rw [hi]
    · rename_i hm
      obtain ⟨k, hik⟩ : ∃ k : Fin m, i ≠ k := by
        by_cases hi : i.val = 0
        · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; simp at this; omega⟩
        · exact ⟨⟨0, by omega⟩, by intro h; exact hi (congrArg Fin.val h)⟩
      let T := {x : ℝ | ∃ i₁ i₂ : Fin m, i₁ ≠ i₂ ∧ x = |M i₁ j| + |M i₂ j|}
      have hfin : T.Finite := by
        apply (Set.finite_range (fun p : Fin m × Fin m => |M p.1 j| + |M p.2 j|)).subset
        rintro x ⟨a, b, _, rfl⟩
        exact ⟨(a, b), rfl⟩
      have hmem : |M i j| + |M k j| ∈ T := ⟨i, k, hik, rfl⟩
      exact le_trans (le_add_of_nonneg_right (abs_nonneg _))
        (le_csSup hfin.bddAbove hmem)

private theorem omit_excl_nonneg {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) : 0 ≤ roundWExcl M j := by
  let T := {x : ℝ | ∃ S : Finset (Fin d), j ∉ S ∧ S.card + 1 < m ∧
    LinearIndependent ℝ (fun k : (insert j S : Finset (Fin d)) =>
      fun i : Fin m => M i k.1) ∧ x = ∑ l ∈ S, roundColWeight M l}
  have hfin : T.Finite := by
    apply (Set.finite_range (fun S : Finset (Fin d) =>
      ∑ l ∈ S, roundColWeight M l)).subset
    rintro x ⟨S, _, _, _, rfl⟩
    exact ⟨S, rfl⟩
  change 0 ≤ sSup (insert (0 : ℝ) T)
  exact le_csSup (hfin.insert 0).bddAbove (Set.mem_insert 0 T)

private theorem omit_coeff_le {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (ht0 : ∀ i, 0 < t i)
    (hHyp : (∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1))
    (i : Fin m) (j : Fin d) : |slabCoeff f i j| ≤ t i := by
  let M := scaledSlabMatrix f t
  have hM : |M i j| ≤ 1 := by
    rcases hHyp with ha | hb
    · have hu : |M i j| ≤ colSumAbs M j := by
        unfold colSumAbs
        exact Finset.single_le_sum (fun k _ => abs_nonneg (M k j)) (Finset.mem_univ i)
      exact hu.trans (ha j)
    · have hu := omit_two_largest_ge M i j
      have hn := omit_excl_nonneg M j
      have hh : colTwoLargest M j + roundWExcl M j < 1 := hb.2 j
      linarith
  change |slabCoeff f i j / t i| ≤ 1 at hM
  rw [abs_div, abs_of_pos (ht0 i), div_le_iff₀ (ht0 i), one_mul] at hM
  exact hM

private theorem omit_negative_low {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (hcoeff : ∀ i j, |slabCoeff f i j| ≤ t i)
    {b e : Fin d → Bool} {j : Fin d} (hbe : omitAdjacent b e j)
    (i : Fin m) (s : Bool) (hn : reflectedHeight f i s (cornerVec b) < 0) :
    reflectedHeight f i s (cornerVec e) < t i := by
  have he := omit_affine_adjacent (reflectedHeight f i s) hbe
  rw [omit_reflected_coeff] at he
  have hu := (le_abs_self
    (reflectedHeight f i s (cornerVec e) - reflectedHeight f i s (cornerVec b))).trans
      (he.le.trans (hcoeff i j))
  linarith

private def omitRequests {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (S : Finset (Fin d → Bool)) (e : Fin d → Bool) (i : Fin m) (s : Bool) : Prop :=
  (omitExterior f e ∧ omitLow f t S e i s) ∨
    ∃ b ∈ S, ∃ j : Fin d, omitAdjacent b e j ∧ reflectedHeight f i s (cornerVec b) < 0

private theorem omit_choose_light {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t) (hcoeff : ∀ i j, |slabCoeff f i j| ≤ t i)
    (S : Finset (Fin d → Bool)) (hsep : omitSeparated 3 S ∨ HasCommonWitness f t)
    (e : Fin d → Bool) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner e w ∧
      ∀ (i : Fin m) (s : Bool), omitRequests f t S e i s →
        0 < (reflectedHeight f i s).linear w := by
  by_cases he : omitExterior f e ∨ HasCommonWitness f t
  · obtain ⟨w, hw, hlow⟩ := omit_low_feasible f hNorm t ht0 ht1 hWit S e he
    refine ⟨w, hw, ?_⟩
    intro i s his
    apply hlow i s
    rcases his with h | ⟨b, _, j, hj, hn⟩
    · exact h.2
    · exact Or.inl (omit_negative_low f t hcoeff hj i s hn)
  · have h3 := hsep.resolve_right (fun h => he (Or.inr h))
    by_cases hn : ∃ b ∈ S, ∃ j : Fin d, omitAdjacent b e j
    · obtain ⟨b, hb, j, hj⟩ := hn
      obtain ⟨w, hw, hneg⟩ := omit_negative_feasible f hNorm hj
      refine ⟨w, hw, ?_⟩
      intro i s his
      rcases his with h | ⟨c, hc, k, hk, hnc⟩
      · exact False.elim (he (Or.inl h.1))
      · have hbc := omitAdjacent_unique h3 hb hc hj hk
        subst c
        exact hneg i s hnc
    · obtain ⟨w, hw, _⟩ := slab_feasible_of_sum_pos_lt f hNorm e ∅ (by simp)
      refine ⟨w, hw, ?_⟩
      intro i s his
      rcases his with h | ⟨b, hb, j, hj, _⟩
      · exact False.elim (he (Or.inl h.1))
      · exact False.elim (hn ⟨b, hb, j, hj⟩)

private def omitOnFace {d : ℕ} (p : Fin d → ℝ) (b : Fin d → Bool) : Prop :=
  ∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)

private theorem omit_face_corner {d : ℕ} (p : Fin d → ℝ) :
    ∃ b : Fin d → Bool, omitOnFace p b := by
  refine ⟨fun j => decide (p j = 1), ?_⟩
  intro j
  constructor
  · intro hj
    simp [hj]
  · intro hj
    simp [hj]

private theorem omit_face_free {d : ℕ} {p : Fin d → ℝ} {b : Fin d → Bool}
    (hb : omitOnFace p b) (hne : p ≠ cornerVec b) :
    ∃ j : Fin d, p j ≠ 0 ∧ p j ≠ 1 := by
  by_contra hn
  apply hne
  ext j
  by_cases hj : p j = 0
  · simp [cornerVec, (hb j).1 hj, hj]
  · have hj1 : p j = 1 := by
      by_contra hj1
      exact hn ⟨j, hj, hj1⟩
    simp [cornerVec, (hb j).2 hj1, hj1]

private theorem omit_flip_on_face {d : ℕ} {p : Fin d → ℝ} {b : Fin d → Bool}
    (hb : omitOnFace p b) {j : Fin d} (hj0 : p j ≠ 0) (hj1 : p j ≠ 1) :
    omitOnFace p (omitFlip b j) := by
  intro k
  by_cases hkj : k = j
  · subst k
    exact ⟨fun h => False.elim (hj0 h), fun h => False.elim (hj1 h)⟩
  · simpa [omitFlip, hkj] using hb k

private theorem omit_retained_face {d m : ℕ}
    {f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ}
    {S : Finset (Fin d → Bool)}
    (hmiss : ∀ b ∈ S, cornerVec b ∉ slabCubeBody f)
    (hsep : omitSeparated 2 S) {p : Fin d → ℝ} (hp : p ∈ slabCubeBody f) :
    ∃ e : Fin d → Bool, e ∉ S ∧ omitOnFace p e := by
  obtain ⟨b, hb⟩ := omit_face_corner p
  by_cases hbs : b ∈ S
  · have hne : p ≠ cornerVec b := by
      intro he
      exact hmiss b hbs (he ▸ hp)
    obtain ⟨j, hj0, hj1⟩ := omit_face_free hb hne
    exact ⟨omitFlip b j, omitAdjacent_retained hsep hbs (omitFlip_adjacent b j),
      omit_flip_on_face hb hj0 hj1⟩
  · exact ⟨b, hbs, hb⟩

private theorem omit_zero_neighbor {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) {p : Fin d → ℝ} (hp : p ∈ unitCube d)
    {b : Fin d → Bool} (hb : omitOnFace p b) (hne : p ≠ cornerVec b)
    (hgp : g p = 0) (hgb : g (cornerVec b) = 0) :
    ∃ j : Fin d, p j ≠ 0 ∧ p j ≠ 1 ∧ g (cornerVec (omitFlip b j)) ≤ 0 := by
  by_contra hn
  have hpos : ∀ j : Fin d, p j ≠ 0 → p j ≠ 1 →
      0 < g.linear (Pi.single j (1 : ℝ)) * (p j - cornerVec b j) := by
    intro j hj0 hj1
    have hg : 0 < g (cornerVec (omitFlip b j)) :=
      lt_of_not_ge (fun h => hn ⟨j, hj0, hj1, h⟩)
    have he := omit_affine_edge g
      (x := cornerVec (omitFlip b j)) (y := cornerVec b) (j := j) (by
        intro k hk
        simp [cornerVec, omitFlip, hk])
    rw [hgb, sub_zero] at he
    have hp0 := lt_of_le_of_ne (hp j).1 (Ne.symm hj0)
    have hp1 := lt_of_le_of_ne (hp j).2 hj1
    cases hbj : b j
    · simp [cornerVec, omitFlip, hbj] at he hg ⊢
      exact mul_pos (by linarith) hp0
    · simp [cornerVec, omitFlip, hbj] at he hg ⊢
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hnonneg : ∀ j : Fin d,
      0 ≤ g.linear (Pi.single j (1 : ℝ)) * (p j - cornerVec b j) := by
    intro j
    by_cases hj0 : p j = 0
    · simp [cornerVec, hj0, (hb j).1 hj0]
    by_cases hj1 : p j = 1
    · simp [cornerVec, hj1, (hb j).2 hj1]
    exact (hpos j hj0 hj1).le
  obtain ⟨j, hj0, hj1⟩ := omit_face_free hb hne
  have hsum : 0 < ∑ k : Fin d, g.linear (Pi.single k (1 : ℝ)) *
      (p k - cornerVec b k) := by
    exact Finset.sum_pos' (fun k _ => hnonneg k)
      ⟨j, Finset.mem_univ _, hpos j hj0 hj1⟩
  rw [← omit_affine_expand, hgp, hgb, sub_zero] at hsum
  exact lt_irrefl _ hsum

private theorem omit_col_eq_one {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) {j : Fin d}
    (hcol : colSumAbs M j ≤ 1) {i : Fin m} (hi : |M i j| = 1) :
    ∀ k : Fin m, k ≠ i → M k j = 0 := by
  intro k hki
  have hsub : ({i, k} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  have hu : ∑ a ∈ ({i, k} : Finset (Fin m)), |M a j| ≤ colSumAbs M j := by
    unfold colSumAbs
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_insert (by simp [Ne.symm hki]), Finset.sum_singleton, hi] at hu
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

private theorem omit_edge_low {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (ht0 : ∀ i, 0 < t i) {S : Finset (Fin d → Bool)}
    (hcase :
      (omitSeparated 3 S ∧ ∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1))
    {b e : Fin d → Bool} {j : Fin d} (hb : b ∈ S) (hbe : omitAdjacent b e j)
    (i : Fin m) (s : Bool) (hbi : reflectedHeight f i s (cornerVec b) ≤ 0) :
    omitLow f t S e i s := by
  have hHyp : (∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1) :=
    hcase.imp And.right id
  have hcoeff := omit_coeff_le f t ht0 hHyp i j
  have hed := omit_affine_adjacent (reflectedHeight f i s) hbe
  rw [omit_reflected_coeff] at hed
  have hu := (le_abs_self
    (reflectedHeight f i s (cornerVec e) - reflectedHeight f i s (cornerVec b))).trans hed.le
  by_cases hlt : reflectedHeight f i s (cornerVec e) < t i
  · exact Or.inl hlt
  have heq : reflectedHeight f i s (cornerVec e) = t i := by linarith
  have hzero : reflectedHeight f i s (cornerVec b) = 0 := by linarith
  have hceq : |slabCoeff f i j| = t i := by linarith
  have hm : |scaledSlabMatrix f t i j| = 1 := by
    change |slabCoeff f i j / t i| = 1
    rw [abs_div, abs_of_pos (ht0 i), hceq, div_self (ht0 i).ne']
  rcases hcase with ⟨h3, ha⟩ | ⟨_, hB⟩
  · right
    refine ⟨h3, heq, b, hb, j, hbe, hzero, ?_⟩
    intro k hki
    have hz := omit_col_eq_one (scaledSlabMatrix f t) (ha j) hm k hki
    change slabCoeff f k j / t k = 0 at hz
    exact (div_eq_zero_iff.mp hz).resolve_right (ht0 k).ne'
  · have htwo := omit_two_largest_ge (scaledSlabMatrix f t) i j
    have hnon := omit_excl_nonneg (scaledSlabMatrix f t) j
    have hh := hB j
    linarith

private theorem omit_nonpositive_corner {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (ht0 : ∀ i, 0 < t i) {S : Finset (Fin d → Bool)}
    (hmiss : ∀ b ∈ S, cornerVec b ∉ slabCubeBody f)
    (hsep : omitSeparated 2 S)
    (hcase :
      (omitSeparated 3 S ∧ ∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1))
    {p : Fin d → ℝ} (hp : p ∈ slabCubeBody f)
    {R : Finset (Fin m × Bool)} (hR : R.Nonempty)
    (hact : ∀ r ∈ R, reflectedHeight f r.1 r.2 p = 0)
    {b : Fin d → Bool} (hb : omitOnFace p b)
    (hn : ∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec b) ≤ 0) :
    ∃ e : Fin d → Bool, e ∉ S ∧ omitOnFace p e ∧
      ∀ r ∈ R, omitRequests f t S e r.1 r.2 := by
  by_cases hbs : b ∈ S
  · have hne : p ≠ cornerVec b := by
      intro he
      exact hmiss b hbs (he ▸ hp)
    by_cases hz : ∃ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec b) = 0
    · obtain ⟨r, hr, hrz⟩ := hz
      obtain ⟨j, hj0, hj1, hj⟩ := omit_zero_neighbor
        (reflectedHeight f r.1 r.2) hp.1 hb hne (hact r hr) hrz
      have hadj := omitFlip_adjacent b j
      refine ⟨omitFlip b j, omitAdjacent_retained hsep hbs hadj,
        omit_flip_on_face hb hj0 hj1, ?_⟩
      intro q hq
      exact Or.inl ⟨⟨r.1, r.2, hj⟩,
        omit_edge_low f t ht0 hcase hbs hadj q.1 q.2 (hn q hq)⟩
    · obtain ⟨j, hj0, hj1⟩ := omit_face_free hb hne
      have hadj := omitFlip_adjacent b j
      refine ⟨omitFlip b j, omitAdjacent_retained hsep hbs hadj,
        omit_flip_on_face hb hj0 hj1, ?_⟩
      intro q hq
      exact Or.inr ⟨b, hbs, j, hadj,
        lt_of_le_of_ne (hn q hq) (fun h => hz ⟨q, hq, h⟩)⟩
  · obtain ⟨r, hr⟩ := hR
    refine ⟨b, hbs, hb, ?_⟩
    intro q hq
    exact Or.inl ⟨⟨r.1, r.2, hn r hr⟩, Or.inl (lt_of_le_of_lt (hn q hq) (ht0 _))⟩

private theorem omit_active_singleton {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (ht0 : ∀ i, 0 < t i) {S : Finset (Fin d → Bool)}
    (hmiss : ∀ b ∈ S, cornerVec b ∉ slabCubeBody f)
    (hsep : omitSeparated 2 S)
    (hcase :
      (omitSeparated 3 S ∧ ∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1))
    {p : Fin d → ℝ} (hp : p ∈ slabCubeBody f)
    {R : Finset (Fin m × Bool)} (hR : R.Nonempty) (hcard : R.card ≤ 1)
    (hact : ∀ r ∈ R, reflectedHeight f r.1 r.2 p = 0) :
    ∃ e : Fin d → Bool, e ∉ S ∧ omitOnFace p e ∧
      ∀ r ∈ R, omitRequests f t S e r.1 r.2 := by
  obtain ⟨fix, hfix, _, hcorn⟩ := slab_target_reduce f p hp R hR hact
  let b : Fin d → Bool := fun j => (fix j).getD false
  have hb : cornerOnFace fix b := by
    intro j a h
    simp [b, h]
  have hface : omitOnFace p b := by
    intro j
    exact ⟨fun hj => hb j false ((hfix j).1 hj),
      fun hj => hb j true ((hfix j).2 hj)⟩
  obtain ⟨r, hr, hn⟩ := hcorn b hb
  apply omit_nonpositive_corner f t ht0 hmiss hsep hcase hp hR hact hface
  intro q hq
  have hqr := Finset.card_le_one.mp hcard q hq r hr
  rw [hqr]
  exact hn

private theorem omit_weight_zero {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (ha : ∀ j, colSumAbs M j ≤ 1) (j : Fin d) :
    roundColWeight M j = 0 := by
  have hs : Real.sqrt (colSumAbs M j) ≤ 1 := by
    simpa using Real.sqrt_le_sqrt (ha j)
  unfold roundColWeight roundWeight
  rw [max_eq_left (sub_nonpos.mpr hs)]
  norm_num

private theorem omit_roundW_zero {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (ha : ∀ j, colSumAbs M j ≤ 1) :
    roundW M Finset.univ = 0 := by
  let T := {x : ℝ | ∃ S : Finset (Fin d), S ⊆ Finset.univ ∧ S.card ≤ m - 1 ∧
    LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) ∧
      x = ∑ j ∈ S, roundColWeight M j}
  have he : T = {0} := by
    ext x
    constructor
    · rintro ⟨S, _, _, _, rfl⟩
      simp [omit_weight_zero M ha]
    · intro hx
      have hx0 : x = 0 := Set.mem_singleton_iff.mp hx
      subst x
      refine ⟨∅, Finset.empty_subset _, by simp, ?_, by simp⟩
      exact linearIndependent_empty_type
  change sSup T = 0
  rw [he, csSup_singleton]

private theorem omit_column_payment (L P N x w : ℝ)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hPN : P + N ≤ L) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hw : w = roundWeight L)
    (hleft : w < x * N) (hright : w < (1 - x) * P) :
    (1 - x) * P + x * N ≤ 1 + w := by
  have hw0 : 0 ≤ w := by
    rw [hw]
    exact sq_nonneg _
  let u := max (0 : ℝ) (Real.sqrt L - 1)
  have hu : 0 ≤ u := le_max_left _ _
  have hsu : Real.sqrt L ≤ u + 1 := by
    have hh : Real.sqrt L - 1 ≤ u := le_max_right _ _
    linarith
  have hLu : L ≤ (u + 1) ^ 2 := by
    nlinarith [Real.sq_sqrt hL, Real.sqrt_nonneg L]
  have hwu : w = u ^ 2 := hw
  have haux : ∀ a b c : ℝ, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → 0 ≤ c →
      b + c ≤ L → w < a * c →
      (1 - a) * b + a * c ≤ 1 + w := by
    intro a b c ha0 ha1 hb hc hbc hac
    have ha : 0 < a := by
      by_contra hn
      have he : a = 0 := le_antisymm (le_of_not_gt hn) ha0
      rw [he, zero_mul] at hac
      linarith
    have hpoly : a * (1 - a) * L ≤ a + (1 - a) * w := by
      have hmul := mul_le_mul_of_nonneg_left hLu
        (show 0 ≤ a * (1 - a) from mul_nonneg ha0 (by linarith))
      rw [hwu]
      nlinarith [sq_nonneg ((1 - a) * (u + 1) - 1)]
    have hmul := mul_le_mul_of_nonneg_left hbc
      (show 0 ≤ a * (1 - a) from mul_nonneg ha0 (by linarith))
    have hcost := mul_le_mul_of_nonneg_left hac.le
      (show 0 ≤ 1 - 2 * a by linarith)
    apply le_of_mul_le_mul_left _ ha
    nlinarith
  by_cases hx : x ≤ 1 / 2
  · exact haux x P N hx0 hx hP hN hPN hleft
  · have hh := haux (1 - x) N P (by linarith) (by linarith)
      hN hP (by linarith) hright
    linarith

private theorem omit_roundW_bound {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    {J : Finset (Fin d)} (hcard : J.card ≤ m - 1)
    (hind : LinearIndependent ℝ (fun j : J => fun i : Fin m => M i j.1)) :
    ∑ j ∈ J, roundColWeight M j ≤ roundW M Finset.univ := by
  let T := {x : ℝ | ∃ S : Finset (Fin d), S ⊆ Finset.univ ∧ S.card ≤ m - 1 ∧
    LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) ∧
      x = ∑ j ∈ S, roundColWeight M j}
  have hfin : T.Finite := by
    apply (Set.finite_range (fun S : Finset (Fin d) =>
      ∑ j ∈ S, roundColWeight M j)).subset
    rintro x ⟨S, _, _, _, rfl⟩
    exact ⟨S, rfl⟩
  change _ ≤ sSup T
  exact le_csSup hfin.bddAbove ⟨J, Finset.subset_univ _, hcard, hind, rfl⟩

private theorem omit_roundWExcl_bound {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    {J : Finset (Fin d)} (hcard : J.card < m)
    (hind : LinearIndependent ℝ (fun j : J => fun i : Fin m => M i j.1))
    {j : Fin d} (hj : j ∈ J) :
    ∑ k ∈ J.erase j, roundColWeight M k ≤ roundWExcl M j := by
  let T := {x : ℝ | ∃ S : Finset (Fin d), j ∉ S ∧ S.card + 1 < m ∧
    LinearIndependent ℝ (fun k : (insert j S : Finset (Fin d)) =>
      fun i : Fin m => M i k.1) ∧ x = ∑ l ∈ S, roundColWeight M l}
  have hfin : T.Finite := by
    apply (Set.finite_range (fun S : Finset (Fin d) =>
      ∑ l ∈ S, roundColWeight M l)).subset
    rintro x ⟨S, _, _, _, rfl⟩
    exact ⟨S, rfl⟩
  have hmem : (∑ k ∈ J.erase j, roundColWeight M k) ∈ T := by
    refine ⟨J.erase j, Finset.notMem_erase _ _, ?_, ?_, rfl⟩
    · have hcard' := Finset.card_erase_add_one hj
      omega
    · rw [Finset.insert_erase hj]
      exact hind
  change _ ≤ sSup (insert (0 : ℝ) T)
  exact le_csSup (hfin.insert 0).bddAbove (Set.mem_insert_of_mem _ hmem)

private def omitFree {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j => x j ≠ 0 ∧ x j ≠ 1

private def omitInside {d : ℕ} (x y : Fin d → ℝ) : Prop :=
  ∀ j, j ∉ omitFree x → y j = x j

private theorem omit_free_iff {d : ℕ} {x : Fin d → ℝ} {j : Fin d} :
    j ∈ omitFree x ↔ x j ≠ 0 ∧ x j ≠ 1 := by
  simp [omitFree]

private theorem omit_inside_mono {d : ℕ} {x y : Fin d → ℝ}
    (h : omitInside x y) : omitFree y ⊆ omitFree x := by
  intro j hj
  by_contra hn
  have he := omit_free_iff.mp hj
  rw [h j hn] at he
  exact hn (omit_free_iff.mpr he)

private theorem omit_inside_trans {d : ℕ} {x y z : Fin d → ℝ}
    (h : omitInside x y) (k : omitInside y z) : omitInside x z := by
  intro j hj
  exact (k j (fun hy => hj (omit_inside_mono h hy))).trans (h j hj)

private theorem omit_inside_corner {d : ℕ} {x : Fin d → ℝ} {b : Fin d → Bool} :
    omitInside x (cornerVec b) ↔ omitOnFace x b := by
  constructor
  · intro h j
    constructor
    · intro hj
      have he := h j (by simp [omitFree, hj])
      cases hb : b j <;> simp [cornerVec, hb, hj] at he ⊢
    · intro hj
      have he := h j (by simp [omitFree, hj])
      cases hb : b j <;> simp [cornerVec, hb, hj] at he ⊢
  · intro h j hj
    by_cases h0 : x j = 0
    · simp [cornerVec, (h j).1 h0, h0]
    have h1 : x j = 1 := by
      by_contra hn
      exact hj (omit_free_iff.mpr ⟨h0, hn⟩)
    simp [cornerVec, (h j).2 h1, h1]

private theorem omit_min_free {d : ℕ} (P : (Fin d → ℝ) → Prop)
    (hne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → (omitFree x).card ≤ (omitFree y).card := by
  have hn : ∃ n : ℕ, ∃ x, P x ∧ (omitFree x).card = n := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec hn
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' hn ⟨y, hy, rfl⟩

private theorem omit_free_interior {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) {j : Fin d} (hj : j ∈ omitFree x) :
    0 < x j ∧ x j < 1 := by
  obtain ⟨h0, h1⟩ := omit_free_iff.mp hj
  exact ⟨lt_of_le_of_ne (hx j).1 (Ne.symm h0), lt_of_le_of_ne (hx j).2 h1⟩

private theorem omit_move {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d)
    (c : ↥(omitFree x) → ℝ) (hc : ∃ i, c i ≠ 0) :
    ∃ y ∈ unitCube d, omitInside x y ∧
      (omitFree y).card < (omitFree x).card ∧
      ∃ a : ℝ, 0 < a ∧ ∀ i : omitFree x, y i.1 - x i.1 = a * c i := by
  let D := Finset.univ.filter fun i : omitFree x => c i ≠ 0
  have hD : D.Nonempty := by
    obtain ⟨i, hi⟩ := hc
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let τ : ↥(omitFree x) → ℝ := fun i =>
    if 0 < c i then (1 - x i.1) / c i else x i.1 / (-c i)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image D τ hD
  have hci := (Finset.mem_filter.mp hi).2
  let a := τ i
  have ha : 0 < a := by
    obtain ⟨hx0, hx1⟩ := omit_free_interior hx i.2
    dsimp [a, τ]
    split
    · rename_i h
      exact div_pos (sub_pos.mpr hx1) h
    · rename_i h
      exact div_pos hx0 (neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hci))
  let y : Fin d → ℝ := fun j =>
    if hj : j ∈ omitFree x then x j + a * c ⟨j, hj⟩ else x j
  have hy (k : omitFree x) : y k.1 = x k.1 + a * c k := by
    simp [y, k.2]
  have hsub : omitInside x y := by
    intro j hj
    simp [y, hj]
  have hcube : y ∈ unitCube d := by
    intro j
    by_cases hj : j ∈ omitFree x
    · let k : omitFree x := ⟨j, hj⟩
      change y k.1 ∈ Set.Icc (0 : ℝ) 1
      rw [hy]
      obtain ⟨hx0, hx1⟩ := omit_free_interior hx k.2
      by_cases hk : c k = 0
      · simpa [hk] using hx k.1
      have hle : a ≤ τ k :=
        hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      by_cases hp : 0 < c k
      · rw [show τ k = (1 - x k.1) / c k by simp [τ, hp]] at hle
        have hu := (le_div_iff₀ hp).mp hle
        exact ⟨by linarith [mul_pos ha hp], by linarith⟩
      · have hn : 0 < -c k := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hk)
        rw [show τ k = x k.1 / (-c k) by simp [τ, hp]] at hle
        have hu := (le_div_iff₀ hn).mp hle
        exact ⟨by linarith, by linarith [mul_pos ha hn]⟩
    · rw [hsub j hj]
      exact hx j
  have hiend : y i.1 = 0 ∨ y i.1 = 1 := by
    rw [hy]
    by_cases hp : 0 < c i
    · right
      have he : a = (1 - x i.1) / c i := by simp [a, τ, hp]
      rw [he, div_mul_cancel₀ _ hci]
      ring
    · left
      have he : a = x i.1 / (-c i) := by simp [a, τ, hp]
      have hm := div_mul_cancel₀ (x i.1) (neg_ne_zero.mpr hci)
      rw [he]
      linarith
  have hout : i.1 ∉ omitFree y := by
    intro h
    have hh := omit_free_iff.mp h
    exact hiend.elim hh.1 hh.2
  refine ⟨y, hcube, hsub, Finset.card_lt_card
    ⟨omit_inside_mono hsub, fun h => hout (h i.2)⟩, a, ha, ?_⟩
  intro k
  rw [hy]
  ring

private def omitLaw {d m : ℕ} (V : Fin m × Bool → (Fin d → ℝ) → ℝ)
    (A : Fin m × Bool → Fin d → ℝ) : Prop :=
  ∀ r y x, V r y - V r x = ∑ j : Fin d, (y j - x j) * A r j

private def omitFlat {d m : ℕ} (A : Fin m × Bool → Fin d → ℝ)
    (J : Finset (Fin d)) (U : Finset (Fin m × Bool)) : Prop :=
  ∀ c : ↥J → ℝ, (∀ r ∈ U, (∑ j : J, c j * A r j.1) ≤ 0) →
    ∀ j, c j = 0

private theorem omit_delta {d m : ℕ}
    {V : Fin m × Bool → (Fin d → ℝ) → ℝ}
    {A : Fin m × Bool → Fin d → ℝ} (hlaw : omitLaw V A)
    {x y : Fin d → ℝ} (hsub : omitInside x y) (r : Fin m × Bool) :
    V r y - V r x = ∑ j ∈ omitFree x, (y j - x j) * A r j := by
  rw [hlaw]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [hsub j hj, sub_self, zero_mul]

private theorem omit_delta_subtype {d m : ℕ}
    {V : Fin m × Bool → (Fin d → ℝ) → ℝ}
    {A : Fin m × Bool → Fin d → ℝ} (hlaw : omitLaw V A)
    {x y : Fin d → ℝ} (hsub : omitInside x y) (r : Fin m × Bool) :
    V r y - V r x =
      ∑ j : omitFree x, (y j.1 - x j.1) * A r j.1 := by
  rw [omit_delta hlaw hsub]
  exact (Finset.sum_attach (omitFree x) (fun j => (y j - x j) * A r j)).symm

private theorem omit_flat_of_min {d m : ℕ}
    {V : Fin m × Bool → (Fin d → ℝ) → ℝ}
    {A : Fin m × Bool → Fin d → ℝ} (hlaw : omitLaw V A)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) (U : Finset (Fin m × Bool))
    (hmin : ∀ y ∈ unitCube d, omitInside x y →
      (∀ r ∈ U, V r y ≤ V r x) →
      (omitFree y).card < (omitFree x).card → False) :
    omitFlat A (omitFree x) U := by
  intro c hc i
  by_contra hi
  obtain ⟨y, hy, hsub, hlt, a, ha, he⟩ := omit_move hx c ⟨i, hi⟩
  apply hmin y hy hsub _ hlt
  intro r hr
  apply sub_nonpos.mp
  rw [omit_delta_subtype hlaw hsub]
  have heq :
      (∑ j : omitFree x, (y j.1 - x j.1) * A r j.1) =
        a * ∑ j : omitFree x, c j * A r j.1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [he, mul_assoc]
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos ha.le (hc r hr)

private theorem omit_flat_card {d m : ℕ}
    {A : Fin m × Bool → Fin d → ℝ}
    {J : Finset (Fin d)} {U : Finset (Fin m × Bool)}
    (hne : J.Nonempty) (hflat : omitFlat A J U) :
    J.card < U.card := by
  have hU : U.Nonempty := by
    by_contra hn
    obtain ⟨j, hj⟩ := hne
    have hh := hflat (fun _ => 1)
      (fun r hr => False.elim (hn ⟨r, hr⟩)) ⟨j, hj⟩
    exact one_ne_zero hh
  let v : Option ↥J → (↥U → ℝ)
    | none => fun _ => 1
    | some j => fun r => A r.1 j.1
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have he (r : Fin m × Bool) (hr : r ∈ U) :
        g none + ∑ j : J, g (some j) * A r j.1 = 0 := by
      have h := congrFun hg (⟨r, hr⟩ : U)
      simpa [Fintype.sum_option, Finset.sum_apply, v, smul_eq_mul, add_comm] using h
    have hz : ∀ j : J, g (some j) = 0 := by
      by_cases hp : 0 ≤ g none
      · apply hflat (fun j => g (some j))
        intro r hr
        linarith [he r hr]
      · have hh := hflat (fun j => -g (some j)) (by
          intro r hr
          simp only [neg_mul, Finset.sum_neg_distrib]
          linarith [he r hr])
        intro j
        exact neg_eq_zero.mp (hh j)
    intro k
    cases k with
    | some j => exact hz j
    | none =>
      obtain ⟨r, hr⟩ := hU
      simpa [hz] using he r hr
  have hdim := hv.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hdim

private theorem omit_flat_independent {d m : ℕ}
    {A : Fin m × Bool → Fin d → ℝ}
    {J : Finset (Fin d)} {U : Finset (Fin m × Bool)}
    (M : Matrix (Fin m) (Fin d) ℝ)
    (hsign : ∀ r j, A r j = (if r.2 then -(1 : ℝ) else 1) * M r.1 j)
    (hflat : omitFlat A J U) :
    LinearIndependent ℝ (fun j : J => fun i : Fin m => M i j.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply hflat c
  intro r _
  have h := congrFun hc r.1
  have hz : (∑ j : J, c j * M r.1 j.1) = 0 := by
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have he : (∑ j : J, c j * A r j.1) =
      (if r.2 then -(1 : ℝ) else 1) * ∑ j : J, c j * M r.1 j.1 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hsign, mul_left_comm]
  rw [he, hz, mul_zero]

private theorem omit_flat_exterior {d m : ℕ}
    {V : Fin m × Bool → (Fin d → ℝ) → ℝ}
    {A : Fin m × Bool → Fin d → ℝ} (hlaw : omitLaw V A)
    {x : Fin d → ℝ} {U : Finset (Fin m × Bool)}
    (hne : (omitFree x).Nonempty) (hflat : omitFlat A (omitFree x) U)
    (hval : ∀ r ∈ U, V r x ≤ 0)
    {b : Fin d → Bool} (hb : omitInside x (cornerVec b)) :
    ∃ r ∈ U, V r (cornerVec b) ≤ 0 := by
  by_contra hn
  let c : ↥(omitFree x) → ℝ := fun j => x j.1 - cornerVec b j.1
  have hc : ∀ r ∈ U, (∑ j : omitFree x, c j * A r j.1) ≤ 0 := by
    intro r hr
    have hp : 0 < V r (cornerVec b) := lt_of_not_ge (fun h => hn ⟨r, hr, h⟩)
    have he := omit_delta_subtype hlaw hb r
    have heq : (∑ j : omitFree x, c j * A r j.1) =
        -(∑ j : omitFree x, (cornerVec b j.1 - x j.1) * A r j.1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [c]
      ring
    rw [heq, ← he]
    linarith [hval r hr]
  obtain ⟨j, hj⟩ := hne
  have hz := hflat c hc ⟨j, hj⟩
  change x j - cornerVec b j = 0 at hz
  have hh := omit_free_iff.mp hj
  cases hbj : b j
  · exact hh.1 (by simpa [cornerVec, hbj] using hz)
  · exact hh.2 (by simpa [cornerVec, hbj] using sub_eq_zero.mp hz)

private def omitLive {d m : ℕ} (V : Fin m × Bool → (Fin d → ℝ) → ℝ)
    (R : Finset (Fin m × Bool)) (x : Fin d → ℝ) : Finset (Fin m × Bool) :=
  R.filter fun r => ∃ b : Fin d → Bool,
    omitInside x (cornerVec b) ∧ 1 ≤ V r (cornerVec b)

private def omitCharge {d m : ℕ} (V : Fin m × Bool → (Fin d → ℝ) → ℝ)
    (R : Finset (Fin m × Bool)) (x : Fin d → ℝ) : ℝ :=
  ∑ r ∈ omitLive V R x, max (V r x) 0

private theorem omit_live_mono {d m : ℕ}
    (V : Fin m × Bool → (Fin d → ℝ) → ℝ) (R : Finset (Fin m × Bool))
    {x y : Fin d → ℝ} (h : omitInside x y) :
    omitLive V R y ⊆ omitLive V R x := by
  intro r hr
  obtain ⟨hrR, b, hb, hu⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨hrR, b, omit_inside_trans h hb, hu⟩

private theorem omit_charge_bound {d m : ℕ}
    (V : Fin m × Bool → (Fin d → ℝ) → ℝ) (R : Finset (Fin m × Bool))
    {x y : Fin d → ℝ} (h : omitInside x y) :
    omitCharge V R y ≤ ∑ r ∈ omitLive V R x, max (V r y) 0 := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (omit_live_mono V R h)
    (fun _ _ _ => le_max_right _ _)

private theorem omit_weight_nonneg {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) :
    0 ≤ roundColWeight M j := by
  exact sq_nonneg _

private theorem omit_mul_max (a b : ℝ) (ha : 0 ≤ a) :
    max (a * b) 0 = a * max b 0 := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb, max_eq_left (mul_nonneg ha hb)]
  · have hn := le_of_not_ge hb
    rw [max_eq_right hn, max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha hn), mul_zero]

private theorem omit_cheap_endpoint {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ)
    {V : Fin m × Bool → (Fin d → ℝ) → ℝ}
    {A : Fin m × Bool → Fin d → ℝ} (hlaw : omitLaw V A)
    (habs : ∀ r j, |A r j| = |M r.1 j|)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d)
    (U : Finset (Fin m × Bool))
    (hinj : Set.InjOn Prod.fst (↑U : Set (Fin m × Bool)))
    (hcard : (omitFree x).card < U.card)
    (hbudget : (∑ r ∈ U, max (V r x) 0) +
      (∑ j ∈ omitFree x, roundColWeight M j) < 1)
    (hlive : ∀ r ∈ U, ∃ b : Fin d → Bool,
      omitInside x (cornerVec b) ∧ 1 ≤ V r (cornerVec b)) :
    ∃ j ∈ omitFree x, ∃ z : ℝ, (z = 0 ∨ z = 1) ∧
      (∑ r ∈ U, max ((z - x j) * A r j) 0) ≤ roundColWeight M j := by
  by_contra hn
  let cost : ℝ → Fin d → Fin m × Bool → ℝ :=
    fun z j r => max ((z - x j) * A r j) 0
  have hcol (j : Fin d) (hj : j ∈ omitFree x) :
      (∑ r ∈ U, (cost 1 j r + cost 0 j r)) ≤ 1 + roundColWeight M j := by
    let P := ∑ r ∈ U, max (A r j) 0
    let N := ∑ r ∈ U, max (-A r j) 0
    have hp : 0 ≤ P := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    have hneg : 0 ≤ N := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
    have hpn : P + N ≤ colSumAbs M j := by
      have he : P + N = ∑ r ∈ U, |M r.1 j| := by
        dsimp [P, N]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r _
        rw [← habs]
        by_cases h : 0 ≤ A r j
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
        · have hh := le_of_not_ge h
          rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), zero_add,
            abs_of_nonpos hh]
      rw [he]
      have him : (∑ i ∈ U.image Prod.fst, |M i j|) = ∑ r ∈ U, |M r.1 j| := by
        rw [Finset.sum_image hinj]
      rw [← him]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)
    have he1 : (∑ r ∈ U, cost 1 j r) = (1 - x j) * P := by
      dsimp [P]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact omit_mul_max _ _ (sub_nonneg.mpr (hx j).2)
    have he0 : (∑ r ∈ U, cost 0 j r) = x j * N := by
      dsimp [N]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      dsimp [cost]
      rw [show (0 - x j) * A r j = x j * (-A r j) by ring]
      exact omit_mul_max _ _ (hx j).1
    have h0 : roundColWeight M j < x j * N := by
      rw [← he0]
      exact lt_of_not_ge (fun h => hn ⟨j, hj, 0, Or.inl rfl, h⟩)
    have h1 : roundColWeight M j < (1 - x j) * P := by
      rw [← he1]
      exact lt_of_not_ge (fun h => hn ⟨j, hj, 1, Or.inr rfl, h⟩)
    rw [Finset.sum_add_distrib, he1, he0]
    exact omit_column_payment (colSumAbs M j) P N (x j) (roundColWeight M j)
      (by linarith) hp hneg hpn (hx j).1 (hx j).2 rfl h0 h1
  have hrow (r : Fin m × Bool) (hr : r ∈ U) :
      (1 : ℝ) ≤ max (V r x) 0 +
        ∑ j ∈ omitFree x, (cost 1 j r + cost 0 j r) := by
    obtain ⟨b, hb, hu⟩ := hlive r hr
    have hle : V r (cornerVec b) - V r x ≤
        ∑ j ∈ omitFree x, (cost 1 j r + cost 0 j r) := by
      rw [omit_delta hlaw hb]
      apply Finset.sum_le_sum
      intro j _
      cases hbj : b j
      · have he : cornerVec b j = 0 := by simp [cornerVec, hbj]
        rw [he]
        exact le_trans (le_max_left _ _)
          (le_add_of_nonneg_left (show 0 ≤ cost 1 j r from le_max_right _ _))
      · have he : cornerVec b j = 1 := by simp [cornerVec, hbj]
        rw [he]
        exact le_trans (le_max_left _ _)
          (le_add_of_nonneg_right (show 0 ≤ cost 0 j r from le_max_right _ _))
    linarith [le_max_left (V r x) 0]
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have htotal := Finset.sum_le_sum hcol
  rw [Finset.sum_add_distrib] at htotal
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum htotal
  have hnat : (omitFree x).card + 1 ≤ U.card := hcard
  have hreal : ((omitFree x).card : ℝ) + 1 ≤ (U.card : ℝ) := by
    exact_mod_cast hnat
  linarith

private theorem omit_reach_edge {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ)
    {V : Fin m × Bool → (Fin d → ℝ) → ℝ}
    {A : Fin m × Bool → Fin d → ℝ} (hlaw : omitLaw V A)
    (habs : ∀ r j, |A r j| = |M r.1 j|)
    (R : Finset (Fin m × Bool))
    (hinj : Set.InjOn Prod.fst (↑R : Set (Fin m × Bool)))
    {q : Fin d → ℝ} (hq : q ∈ unitCube d)
    (hqne : (omitFree q).Nonempty) (hqval : ∀ r ∈ R, V r q ≤ 0)
    (hW : (∑ j ∈ omitFree q, roundColWeight M j) < 1) :
    ∃ x ∈ unitCube d, omitInside q x ∧
      omitCharge V R x + (∑ k ∈ omitFree x, roundColWeight M k) ≤
        ∑ k ∈ omitFree q, roundColWeight M k ∧
      ∃ j ∈ omitFree x, ∃ y ∈ unitCube d, omitInside x y ∧
        (∀ r ∈ omitLive V R x, V r y ≤ V r x) ∧
        ∀ k ∈ omitFree y, k = j := by
  let P : (Fin d → ℝ) → Prop := fun x =>
    x ∈ unitCube d ∧ omitInside q x ∧ (omitFree x).Nonempty ∧
      omitCharge V R x + (∑ k ∈ omitFree x, roundColWeight M k) ≤
        ∑ k ∈ omitFree q, roundColWeight M k
  have hpq : P q := by
    refine ⟨hq, fun _ _ => rfl, hqne, ?_⟩
    have hz : omitCharge V R q = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      exact max_eq_right (hqval r (Finset.mem_filter.mp hr).1)
    rw [hz, zero_add]
  obtain ⟨x, ⟨hx, hqx, hxne, hpay⟩, hmin⟩ := omit_min_free P ⟨q, hpq⟩
  refine ⟨x, hx, hqx, hpay, ?_⟩
  by_contra hn
  let U := omitLive V R x
  have hmany (j : Fin d) (hj : j ∈ omitFree x) :
      ∃ k ∈ omitFree x, k ≠ j := by
    by_contra h
    apply hn
    refine ⟨j, hj, x, hx, fun _ _ => rfl, fun _ _ => le_rfl, ?_⟩
    intro k hk
    by_contra hkj
    exact h ⟨k, hk, hkj⟩
  have hflat : omitFlat A (omitFree x) U := by
    apply omit_flat_of_min hlaw hx U
    intro y hy hxy hval hlt
    by_cases hyne : (omitFree y).Nonempty
    · have hc : omitCharge V R y ≤ omitCharge V R x := by
        apply le_trans (omit_charge_bound V R hxy)
        apply Finset.sum_le_sum
        intro r hr
        exact max_le_max (hval r hr) le_rfl
      have hw : (∑ k ∈ omitFree y, roundColWeight M k) ≤
          ∑ k ∈ omitFree x, roundColWeight M k :=
        Finset.sum_le_sum_of_subset_of_nonneg (omit_inside_mono hxy)
          (fun k _ _ => omit_weight_nonneg M k)
      have hpy : P y :=
        ⟨hy, omit_inside_trans hqx hxy, hyne, (add_le_add hc hw).trans hpay⟩
      exact (not_lt_of_ge (hmin y hpy)) hlt
    · obtain ⟨j, hj⟩ := hxne
      exact hn ⟨j, hj, y, hy, hxy, hval, fun k hk => False.elim (hyne ⟨k, hk⟩)⟩
  have hcard := omit_flat_card hxne hflat
  have hinjU : Set.InjOn Prod.fst (↑U : Set (Fin m × Bool)) := by
    intro r hr s hs he
    exact hinj (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hs).1 he
  have hbudget : (∑ r ∈ U, max (V r x) 0) +
      (∑ j ∈ omitFree x, roundColWeight M j) < 1 := lt_of_le_of_lt hpay hW
  obtain ⟨j, hj, z, hz, hcost⟩ := omit_cheap_endpoint M hlaw habs hx U
    hinjU hcard hbudget (fun r hr => (Finset.mem_filter.mp hr).2)
  let y := Function.update x j z
  have hyj : y j = z := by simp [y]
  have hyk (k : Fin d) (hk : k ≠ j) : y k = x k := by simp [y, hk]
  have hy : y ∈ unitCube d := by
    intro k
    by_cases hk : k = j
    · subst k
      rw [hyj]
      rcases hz with h | h <;> simp [h]
    · rw [hyk k hk]
      exact hx k
  have hxy : omitInside x y := by
    intro k hk
    exact hyk k (by intro he; subst k; exact hk hj)
  have hfree : omitFree y = (omitFree x).erase j := by
    ext k
    by_cases hk : k = j
    · subst k
      rcases hz with h | h <;> simp [omitFree, hyj, h]
    · simp [omitFree, hyk k hk, hk]
  have hyne : (omitFree y).Nonempty := by
    obtain ⟨k, hk, hkj⟩ := hmany j hj
    rw [hfree]
    exact ⟨k, Finset.mem_erase.mpr ⟨hkj, hk⟩⟩
  have hc : omitCharge V R y ≤ omitCharge V R x + roundColWeight M j := by
    apply le_trans (omit_charge_bound V R hxy)
    apply le_trans _ (add_le_add_right hcost (omitCharge V R x))
    change (∑ r ∈ U, max (V r y) 0) ≤
      (∑ r ∈ U, max (V r x) 0) + ∑ r ∈ U, max ((z - x j) * A r j) 0
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro r _
    have he : V r y - V r x = (z - x j) * A r j := by
      rw [omit_delta hlaw hxy, Finset.sum_eq_single_of_mem j hj]
      · rw [hyj]
      · intro k _ hk
        rw [hyk k hk, sub_self, zero_mul]
    apply max_le
    · linarith [le_max_left (V r x) 0, le_max_left ((z - x j) * A r j) 0]
    · exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hpy : P y := by
    refine ⟨hy, omit_inside_trans hqx hxy, hyne, ?_⟩
    rw [hfree]
    have he := Finset.add_sum_erase (omitFree x) (roundColWeight M) hj
    linarith
  have hlt : (omitFree y).card < (omitFree x).card := by
    rw [hfree]
    exact Finset.card_erase_lt_of_mem hj
  exact (not_lt_of_ge (hmin y hpy)) hlt

private theorem omit_finish_active {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i)
    {S : Finset (Fin d → Bool)}
    (hmiss : ∀ b ∈ S, cornerVec b ∉ slabCubeBody f)
    (hsep : omitSeparated 2 S)
    (hcase :
      (omitSeparated 3 S ∧ ∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1))
    {p : Fin d → ℝ} (hp : p ∈ slabCubeBody f)
    {R : Finset (Fin m × Bool)} (hcard : 2 ≤ R.card)
    (hact : ∀ r ∈ R, reflectedHeight f r.1 r.2 p = 0)
    (hno : ¬ ∃ b : Fin d → Bool, omitOnFace p b ∧
      ∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec b) ≤ 0) :
    ∃ e : Fin d → Bool, e ∉ S ∧ omitOnFace p e ∧
      omitExterior f e ∧ ∀ r ∈ R, omitLow f t S e r.1 r.2 := by
  let M := scaledSlabMatrix f t
  let V : Fin m × Bool → (Fin d → ℝ) → ℝ :=
    fun r x => reflectedHeight f r.1 r.2 x / t r.1
  let A : Fin m × Bool → Fin d → ℝ :=
    fun r j => (reflectedHeight f r.1 r.2).linear (Pi.single j (1 : ℝ)) / t r.1
  have hlaw : omitLaw V A := by
    intro r y x
    dsimp [V, A]
    rw [← sub_div, omit_affine_expand, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsign : ∀ r j, A r j = (if r.2 then -(1 : ℝ) else 1) * M r.1 j := by
    rintro ⟨i, s⟩ j
    cases s <;> simp [A, M, scaledSlabMatrix, reflectedHeight, slabCoeff, neg_div]
  have habs : ∀ r j, |A r j| = |M r.1 j| := by
    intro r j
    rw [hsign, abs_mul]
    cases r.2 <;> simp
  have hinj : Set.InjOn Prod.fst (↑R : Set (Fin m × Bool)) := by
    rintro ⟨i, s⟩ hi ⟨k, u⟩ hk he
    change i = k at he
    subst k
    have hs := hact (i, s) hi
    have hu := hact (i, u) hk
    cases s <;> cases u <;> simp [reflectedHeight] at hs hu ⊢ <;> linarith
  have hRcard : R.card ≤ m := by
    have he := Finset.card_image_iff.mpr hinj
    have hh := Finset.card_le_univ (R.image Prod.fst)
    rw [he, Fintype.card_fin] at hh
    exact hh
  have hVnonpos (r : Fin m × Bool) (x : Fin d → ℝ) :
      V r x ≤ 0 ↔ reflectedHeight f r.1 r.2 x ≤ 0 := by
    change reflectedHeight f r.1 r.2 x / t r.1 ≤ 0 ↔ _
    rw [div_le_iff₀ (ht0 _), zero_mul]
  have hVlow (r : Fin m × Bool) (x : Fin d → ℝ) :
      V r x < 1 ↔ reflectedHeight f r.1 r.2 x < t r.1 := by
    change reflectedHeight f r.1 r.2 x / t r.1 < 1 ↔ _
    rw [div_lt_iff₀ (ht0 _), one_mul]
  let P : (Fin d → ℝ) → Prop := fun x =>
    x ∈ unitCube d ∧ omitInside p x ∧ ∀ r ∈ R, V r x ≤ 0
  have hpp : P p := by
    refine ⟨hp.1, fun _ _ => rfl, fun r hr => ?_⟩
    exact (hVnonpos r p).mpr (hact r hr).le
  obtain ⟨q, ⟨hq, hpq, hqval⟩, hmin⟩ := omit_min_free P ⟨p, hpp⟩
  have hqne : (omitFree q).Nonempty := by
    by_contra hn
    obtain ⟨b, hb⟩ := omit_face_corner q
    have hqb := omit_inside_corner.mpr hb
    have he : cornerVec b = q := by
      funext j
      exact hqb j (fun hj => hn ⟨j, hj⟩)
    apply hno
    refine ⟨b, omit_inside_corner.mp (omit_inside_trans hpq hqb), ?_⟩
    intro r hr
    rw [he]
    exact (hVnonpos r q).mp (hqval r hr)
  have hflat : omitFlat A (omitFree q) R := by
    apply omit_flat_of_min hlaw hq R
    intro y hy hqy hval hlt
    have hpy : P y :=
      ⟨hy, omit_inside_trans hpq hqy, fun r hr => (hval r hr).trans (hqval r hr)⟩
    exact (not_lt_of_ge (hmin y hpy)) hlt
  have hdim : (omitFree q).card < m :=
    lt_of_lt_of_le (omit_flat_card hqne hflat) hRcard
  have hind := omit_flat_independent M hsign hflat
  have hW : (∑ j ∈ omitFree q, roundColWeight M j) < 1 := by
    apply lt_of_le_of_lt (omit_roundW_bound M (by omega) hind)
    rcases hcase with ⟨_, ha⟩ | ⟨hw, _⟩
    · rw [omit_roundW_zero M ha]
      exact zero_lt_one
    · exact hw
  obtain ⟨x, hx, hqx, hpay, j, hj, y, hy, hxy, hval, hyfree⟩ :=
    omit_reach_edge M hlaw habs R hinj hq hqne hqval hW
  have hjq := omit_inside_mono hqx hj
  obtain ⟨b, hb⟩ := omit_face_corner y
  have hyb := omit_inside_corner.mpr hb
  obtain ⟨e, he, heq, hor⟩ :
      ∃ e : Fin d → Bool, e ∉ S ∧
        (∀ k, k ≠ j → cornerVec e k = y k) ∧
        (e = b ∨ (b ∈ S ∧ omitAdjacent b e j)) := by
    by_cases hbs : b ∈ S
    · have hadj := omitFlip_adjacent b j
      refine ⟨omitFlip b j, omitAdjacent_retained hsep hbs hadj, ?_,
        Or.inr ⟨hbs, hadj⟩⟩
      intro k hk
      have hk' : k ∉ omitFree y := fun h => hk (hyfree k h)
      rw [← hyb k hk']
      simp [cornerVec, omitFlip, hk]
    · refine ⟨b, hbs, ?_, Or.inl rfl⟩
      intro k hk
      exact hyb k (fun h => hk (hyfree k h))
  have hxe : omitInside x (cornerVec e) := by
    intro k hk
    have hkj : k ≠ j := by
      intro h
      subst k
      exact hk hj
    exact (heq k hkj).trans (hxy k hk)
  have hqe := omit_inside_trans hqx hxe
  have hface := omit_inside_corner.mp (omit_inside_trans hpq hqe)
  have hext : omitExterior f e := by
    obtain ⟨r, _, hr⟩ := omit_flat_exterior hlaw hqne hflat hqval hqe
    exact ⟨r.1, r.2, (hVnonpos r _).mp hr⟩
  refine ⟨e, he, hface, hext, ?_⟩
  intro r hr
  by_cases hlow : V r (cornerVec e) < 1
  · exact Or.inl ((hVlow r _).mp hlow)
  have hhigh : 1 ≤ V r (cornerVec e) := le_of_not_gt hlow
  have hlive : r ∈ omitLive V R x :=
    Finset.mem_filter.mpr ⟨hr, e, hxe, hhigh⟩
  have hc : V r x ≤ omitCharge V R x := by
    apply le_trans (le_max_left (V r x) 0)
    exact Finset.single_le_sum (fun a _ => le_max_right (V a x) 0) hlive
  have hdec := hval r hlive
  have hweight : roundColWeight M j ≤ ∑ k ∈ omitFree x, roundColWeight M k :=
    Finset.single_le_sum (fun k _ => omit_weight_nonneg M k) hj
  have hpaid : V r y + roundColWeight M j ≤
      ∑ k ∈ omitFree q, roundColWeight M k := by
    linarith
  have hedge : V r (cornerVec e) - V r y =
      (cornerVec e j - y j) * A r j := by
    rw [hlaw]
    apply Finset.sum_eq_single j
    · intro k _ hk
      rw [heq k hk, sub_self, zero_mul]
    · simp
  have hd : |cornerVec e j - y j| ≤ 1 := by
    have hu := cornerVec_mem_unitCube e j
    exact abs_le.mpr ⟨by linarith [hu.1, (hy j).2], by linarith [hu.2, (hy j).1]⟩
  have hu : V r (cornerVec e) - V r y ≤ |cornerVec e j - y j| * |M r.1 j| := by
    rw [hedge, ← habs, ← abs_mul]
    exact le_abs_self _
  have hu' : V r (cornerVec e) - V r y ≤ |M r.1 j| :=
    hu.trans (mul_le_of_le_one_left (abs_nonneg _) hd)
  rcases hcase with ⟨h3, ha⟩ | ⟨hw, hB⟩
  · have hz : (∑ k ∈ omitFree q, roundColWeight M k) = 0 := by
      simp [omit_weight_zero M ha]
    have hyv : V r y ≤ 0 := by
      linarith [omit_weight_nonneg M j]
    have hmj : |M r.1 j| ≤ 1 := by
      apply le_trans _ (ha j)
      exact Finset.single_le_sum (fun k _ => abs_nonneg (M k j))
        (Finset.mem_univ r.1)
    have hdist : 1 ≤ |cornerVec e j - y j| := by
      have hh := mul_le_of_le_one_right (abs_nonneg (cornerVec e j - y j)) hmj
      linarith
    have hjfix : j ∉ omitFree y := by
      intro hjy
      obtain ⟨hy0, hy1⟩ := omit_free_interior hy hjy
      have hcorner := cornerVec_mem_unitCube e j
      have hlt : |cornerVec e j - y j| < 1 := by
        exact abs_lt.mpr ⟨by linarith [hcorner.1], by linarith [hcorner.2]⟩
      exact (not_lt_of_ge hdist) hlt
    have hby : cornerVec b = y := by
      funext k
      apply hyb
      intro hk
      have hkj := hyfree k hk
      subst k
      exact hjfix hk
    rcases hor with heb | ⟨hbs, hadj⟩
    · rw [heb, hby, sub_self, abs_zero] at hdist
      norm_num at hdist
    · apply omit_edge_low f t ht0 (Or.inl ⟨h3, ha⟩) hbs hadj r.1 r.2
      rw [hby]
      exact (hVnonpos r y).mp hyv
  · have hex := omit_roundWExcl_bound M hdim hind hjq
    have hew := Finset.add_sum_erase (omitFree q) (roundColWeight M) hjq
    have htwo := omit_two_largest_ge M r.1 j
    have hbj : colTwoLargest M j + roundWExcl M j < 1 := hB j
    exfalso
    linarith

private theorem omit_select_target {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i)
    {S : Finset (Fin d → Bool)}
    (hmiss : ∀ b ∈ S, cornerVec b ∉ slabCubeBody f)
    (hsep : omitSeparated 2 S)
    (hcase :
      (omitSeparated 3 S ∧ ∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1))
    {p : Fin d → ℝ} (hp : p ∈ slabCubeBody f) :
    ∃ e : Fin d → Bool, e ∉ S ∧ omitOnFace p e ∧
      ∀ (i : Fin m) (s : Bool), reflectedHeight f i s p = 0 →
        omitRequests f t S e i s := by
  let R := Finset.univ.filter fun r : Fin m × Bool => reflectedHeight f r.1 r.2 p = 0
  have hact : ∀ r ∈ R, reflectedHeight f r.1 r.2 p = 0 := by
    intro r hr
    exact (Finset.mem_filter.mp hr).2
  have hgoal : ∃ e : Fin d → Bool, e ∉ S ∧ omitOnFace p e ∧
      ∀ r ∈ R, omitRequests f t S e r.1 r.2 := by
    by_cases hR : R.Nonempty
    · by_cases hsmall : R.card ≤ 1
      · exact omit_active_singleton f t ht0 hmiss hsep hcase hp hR hsmall hact
      by_cases hzero : ∃ b : Fin d → Bool, omitOnFace p b ∧
          ∀ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec b) ≤ 0
      · obtain ⟨b, hb, hn⟩ := hzero
        exact omit_nonpositive_corner f t ht0 hmiss hsep hcase hp hR hact hb hn
      obtain ⟨e, he, hface, hext, hlow⟩ :=
        omit_finish_active hm f hNorm t ht0 hmiss hsep hcase hp
          (show 2 ≤ R.card by omega) hact hzero
      exact ⟨e, he, hface, fun r hr => Or.inl ⟨hext, hlow r hr⟩⟩
    · obtain ⟨e, he, hface⟩ := omit_retained_face hmiss hsep hp
      exact ⟨e, he, hface, fun r hr => False.elim (hR ⟨r, hr⟩)⟩
  obtain ⟨e, he, hface, hreq⟩ := hgoal
  refine ⟨e, he, hface, fun i s his => hreq (i, s) ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩

private def omitIllumination {d : ℕ}
    (K : Set (Fin d → ℝ)) (S : Finset (Fin d → Bool)) : Prop :=
  ∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
    (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧ Illuminates K (Set.range w)

private theorem omit_illumination {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t)
    {S : Finset (Fin d → Bool)}
    (hmiss : ∀ b ∈ S, cornerVec b ∉ slabCubeBody f)
    (hsep : omitSeparated 2 S)
    (hwsep : omitSeparated 3 S ∨ HasCommonWitness f t)
    (hcase :
      (omitSeparated 3 S ∧ ∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1)) :
    omitIllumination (slabCubeBody f) S := by
  have hHyp : (∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1) :=
    hcase.imp And.right id
  have hcoeff := omit_coeff_le f t ht0 hHyp
  have hchoose : ∀ v : {v : Fin d → Bool // v ∉ S},
      ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner v.1 w ∧
        ∀ (i : Fin m) (s : Bool), omitRequests f t S v.1 i s →
          0 < (reflectedHeight f i s).linear w := by
    intro v
    exact omit_choose_light f hNorm t ht0 ht1 hWit hcoeff S hwsep v.1
  choose w hw hreq using hchoose
  refine ⟨w, hw, ?_⟩
  intro p hp
  rw [intrinsicFrontier_eq_sdiff (omit_slab_closed f)] at hp
  obtain ⟨e, he, hface, htarget⟩ :=
    omit_select_target hm f hNorm t ht0 hmiss hsep hcase hp.1
  let v : {v : Fin d → Bool // v ∉ S} := ⟨e, he⟩
  refine ⟨w v, ⟨v, rfl⟩, ?_⟩
  apply slab_illuminatesBy_of_active f hNorm p hp.1 e hface (w v) (hw v)
  intro i s his
  exact hreq v i s (htarget i s his)

private theorem omit_card_bound {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Fin d → ℝ)} {S : Finset (Fin d → Bool)}
    (hsep : omitSeparated 2 S) (hill : omitIllumination K S) :
    illuminationNumber K + S.card ≤ 2 ^ d := by
  obtain ⟨w, _, hw⟩ := hill
  let V := Finset.univ.image w
  have hV : Illuminates K (V : Set (Fin d → ℝ)) := by
    intro p hp
    obtain ⟨v, ⟨u, rfl⟩, hv⟩ := hw p hp
    exact ⟨w u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩, hv⟩
  obtain ⟨u⟩ := omit_retained_nonempty hd hsep
  have hVne : V.Nonempty :=
    ⟨w u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
  have hle := illuminationNumber_le_of_illuminates_body hV hVne
  have hcard : V.card ≤ Fintype.card {v : Fin d → Bool // v ∉ S} := by
    exact Finset.card_image_le.trans (by simp)
  have hc : Fintype.card {v : Fin d → Bool // v ∉ S} + S.card = 2 ^ d := by
    have hsum := Fintype.card_subtype_compl (fun v : Fin d → Bool => v ∈ S)
    have htot : Fintype.card (Fin d → Bool) = 2 ^ d := by
      simp [Fintype.card_fun]
    have hsub : Fintype.card {v : Fin d → Bool // v ∈ S} = S.card := by
      simp
    have hS : S.card ≤ 2 ^ d := by
      rw [← htot]
      exact Finset.card_le_univ _
    rw [hsum, hsub, htot]
    omega
  omega

private theorem omit_pigeonhole {α β : Type*} [Fintype β] [Nonempty β]
    (Z : Finset α) (c : α → β) :
    ∃ S : Finset α, S ⊆ Z ∧ (∀ u ∈ S, ∀ v ∈ S, c u = c v) ∧
      (Z.card + Fintype.card β - 1) / Fintype.card β ≤ S.card := by
  let F := fun b : β => Z.filter fun a => c a = b
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (fun b => (F b).card)
    Finset.univ_nonempty
  refine ⟨F b, Finset.filter_subset _ _, ?_, ?_⟩
  · intro u hu v hv
    exact (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
  · have hsum : ∑ a : β, (F a).card = Z.card := by
      simpa [F] using
        (Finset.sum_card_fiberwise_eq_card_filter (s := Z) (t := Finset.univ) c)
    have hu : Z.card ≤ Fintype.card β * (F b).card := by
      rw [← hsum]
      calc
        _ ≤ ∑ _a : β, (F b).card := Finset.sum_le_sum (fun a ha => hb a ha)
        _ = _ := by simp
    have hn : 0 < Fintype.card β := Fintype.card_pos
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    rw [Nat.succ_mul, Nat.mul_comm (F b).card]
    omega

private def omitSyndrome {d n : ℕ} (a : Fin d → Fin n → ZMod 2)
    (b : Fin d → Bool) : Fin n → ZMod 2 :=
  ∑ j : Fin d, if b j then a j else 0

private theorem omit_neg_bit {n : ℕ} (v : Fin n → ZMod 2) : -v = v := by
  ext i
  change -(v i) = v i
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hh : v i + v i = 0 := by rw [← two_mul, htwo, zero_mul]
  exact neg_eq_of_add_eq_zero_left hh

private theorem omit_syndrome_diff {d n : ℕ}
    (a : Fin d → Fin n → ZMod 2) (u v : Fin d → Bool) :
    omitSyndrome a u - omitSyndrome a v =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d => u j ≠ v j), a j := by
  unfold omitSyndrome
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases hu : u j <;> cases hv : v j <;> simp [omit_neg_bit]

private theorem omit_syndrome_sep_two {d n : ℕ}
    (a : Fin d → Fin n → ZMod 2) (ha : ∀ j, a j ≠ 0)
    {u v : Fin d → Bool} (hne : u ≠ v)
    (heq : omitSyndrome a u = omitSyndrome a v) :
    2 ≤ boolHammingDist u v := by
  let D := Finset.univ.filter fun j : Fin d => u j ≠ v j
  have hD : D.Nonempty := by
    by_contra hn
    apply hne
    ext j
    by_contra hj
    exact hn ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have hsum : ∑ j ∈ D, a j = 0 := by
    rw [show (∑ j ∈ D, a j) = _ from (omit_syndrome_diff a u v).symm, heq, sub_self]
  change 2 ≤ D.card
  by_contra hn
  have hpos := Finset.card_pos.mpr hD
  have hone : D.card = 1 := by omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hone
  rw [hj, Finset.sum_singleton] at hsum
  exact ha j hsum

private theorem omit_syndrome_sep_three {d n : ℕ}
    (a : Fin d → Fin n → ZMod 2) (ha : ∀ j, a j ≠ 0)
    (hinj : Function.Injective a)
    {u v : Fin d → Bool} (hne : u ≠ v)
    (heq : omitSyndrome a u = omitSyndrome a v) :
    3 ≤ boolHammingDist u v := by
  have htwo := omit_syndrome_sep_two a ha hne heq
  by_contra hn
  let D := Finset.univ.filter fun j : Fin d => u j ≠ v j
  have hcard : D.card = 2 := by
    change 2 ≤ D.card at htwo
    change ¬3 ≤ D.card at hn
    omega
  obtain ⟨j, k, hjk, hd⟩ := Finset.card_eq_two.mp hcard
  have hsum : ∑ i ∈ D, a i = 0 := by
    rw [show (∑ i ∈ D, a i) = _ from (omit_syndrome_diff a u v).symm, heq, sub_self]
  rw [hd, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at hsum
  have he : a j = -a k := eq_neg_of_add_eq_zero_left hsum
  rw [omit_neg_bit] at he
  exact hjk (hinj he)

private theorem omit_code_labels (d n : ℕ) (hn : d + 1 ≤ 2 ^ n) :
    ∃ a : Fin d → Fin n → ZMod 2, (∀ j, a j ≠ 0) ∧ Function.Injective a := by
  have hc : Fintype.card (Option (Fin d)) ≤ Fintype.card (Fin n → ZMod 2) := by
    simpa [Fintype.card_fun, ZMod.card] using hn
  let e : Option (Fin d) ↪ (Fin n → ZMod 2) :=
    (Fintype.equivFin (Option (Fin d))).toEmbedding.trans
      ((Fin.castLEEmb hc).trans (Fintype.equivFin (Fin n → ZMod 2)).symm.toEmbedding)
  refine ⟨fun j => e (some j) - e none, ?_, ?_⟩
  · intro j hj
    have he := e.injective (sub_eq_zero.mp hj)
    cases he
  · intro j k hjk
    have he : e (some j) = e (some k) := by
      simpa only [sub_add_cancel] using congrArg (fun z => z + e none) hjk
    exact Option.some.inj (e.injective he)

private theorem omit_pack_three {d : ℕ} (Z : Finset (Fin d → Bool)) :
    ∃ S : Finset (Fin d → Bool), S ⊆ Z ∧ omitSeparated 3 S ∧
      (Z.card + 2 ^ Nat.clog 2 (d + 1) - 1) / 2 ^ Nat.clog 2 (d + 1) ≤ S.card := by
  let n := Nat.clog 2 (d + 1)
  have hn : d + 1 ≤ 2 ^ n := Nat.le_pow_clog (by decide : 1 < 2) _
  obtain ⟨a, ha, hinj⟩ := omit_code_labels d n hn
  obtain ⟨S, hS, hc, hcard⟩ := omit_pigeonhole Z (omitSyndrome a)
  refine ⟨S, hS, ?_, ?_⟩
  · intro u hu v hv huv
    exact omit_syndrome_sep_three a ha hinj huv (hc u hu v hv)
  · simpa [Fintype.card_fun, ZMod.card, n] using hcard

private theorem omit_pack_two {d : ℕ} (Z : Finset (Fin d → Bool)) :
    ∃ S : Finset (Fin d → Bool), S ⊆ Z ∧ omitSeparated 2 S ∧
      (Z.card + 1) / 2 ≤ S.card := by
  let a : Fin d → Fin 1 → ZMod 2 := fun _ _ => 1
  have ha : ∀ j, a j ≠ 0 := by
    intro j hj
    have he := congrFun hj (0 : Fin 1)
    change (1 : ZMod 2) = 0 at he
    exact one_ne_zero he
  obtain ⟨S, hS, hc, hcard⟩ := omit_pigeonhole Z (omitSyndrome a)
  refine ⟨S, hS, ?_, ?_⟩
  · intro u hu v hv huv
    exact omit_syndrome_sep_two a ha huv (hc u hu v hv)
  · simp [Fintype.card_fun, ZMod.card] at hcard
    omega

private theorem omit_eq_iff {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hd : 1 ≤ d)
    (hill : ∀ S : Finset (Fin d → Bool),
      S ⊆ Finset.univ.filter (fun v : Fin d → Bool => cornerVec v ∉ slabCubeBody f) →
      omitSeparated 3 S → omitIllumination (slabCubeBody f) S) :
    illuminationNumber (slabCubeBody f) = 2 ^ d ↔ slabCubeBody f = unitCube d := by
  constructor
  · intro heq
    by_contra hne
    obtain ⟨b, hb⟩ := omit_missing_nonempty f hne
    have hs : omitSeparated 3 ({b} : Finset (Fin d → Bool)) := by
      intro u hu v hv huv
      simp only [Finset.mem_singleton] at hu hv
      exact False.elim (huv (hu.trans hv.symm))
    have hbound := omit_card_bound hd (omitSeparated_weaken hs)
      (hill {b} (Finset.singleton_subset_iff.mpr hb) hs)
    rw [Finset.card_singleton, heq] at hbound
    omega
  · intro h
    rw [h, illuminationNumber_unitCube]

/-- **Theorem 1.19 (`\label{X:omit}`, §21):** Simultaneous omission of missing corners at Hamming
distance `≥ 3` under `(a) Λ_j ≤ 1` or `(b) W < 1 ∧ B_j + W_j < 1`, plus distance `≥ 2` in case `(b)`
with a common witness. -/
theorem theorem_1_19_proof {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t)
    (hHyp : (∀ j : Fin d, colSumAbs (scaledSlabMatrix f t) j ≤ 1) ∨
      (roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
        ∀ j : Fin d,
          colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1)) :
    let K := slabCubeBody f
    let Z := Finset.univ.filter fun v : Fin d → Bool => cornerVec v ∉ K
    (∀ S : Finset (Fin d → Bool), S ⊆ Z →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 3 ≤ boolHammingDist u v) →
      ∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
        Illuminates K (Set.range w)) ∧
    illuminationNumber K +
      (Z.card + 2 ^ Nat.clog 2 (d + 1) - 1) / 2 ^ Nat.clog 2 (d + 1) ≤ 2 ^ d ∧
    (illuminationNumber K = 2 ^ d ↔ K = unitCube d) ∧
    ((roundW (scaledSlabMatrix f t) Finset.univ < 1 ∧
      (∀ j : Fin d,
        colTwoLargest (scaledSlabMatrix f t) j + roundWExcl (scaledSlabMatrix f t) j < 1) ∧
      HasCommonWitness f t) →
      (∀ S : Finset (Fin d → Bool), S ⊆ Z →
        (∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 ≤ boolHammingDist u v) →
        ∃ w : {v : Fin d → Bool // v ∉ S} → (Fin d → ℝ),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates K (Set.range w)) ∧
      illuminationNumber K + (Z.card + 1) / 2 ≤ 2 ^ d) := by
  let K := slabCubeBody f
  let Z := Finset.univ.filter fun v : Fin d → Bool => cornerVec v ∉ K
  have hmiss : ∀ S : Finset (Fin d → Bool), S ⊆ Z →
      ∀ b ∈ S, cornerVec b ∉ slabCubeBody f := by
    intro S hS b hb
    exact (Finset.mem_filter.mp (hS hb)).2
  have hthree : ∀ S : Finset (Fin d → Bool), S ⊆ Z →
      omitSeparated 3 S → omitIllumination K S := by
    intro S hS hs
    apply omit_illumination hm f hNorm t ht0 ht1 hWit (hmiss S hS)
      (omitSeparated_weaken hs) (Or.inl hs)
    exact hHyp.imp (fun ha => ⟨hs, ha⟩) id
  refine ⟨hthree, ?_, omit_eq_iff f hNorm.1 hthree, ?_⟩
  · obtain ⟨S, hS, hs, hcard⟩ := omit_pack_three Z
    have hbound := omit_card_bound hNorm.1 (omitSeparated_weaken hs) (hthree S hS hs)
    exact le_trans (Nat.add_le_add_left hcard _) hbound
  · rintro ⟨hW, hB, hcommon⟩
    have htwo : ∀ S : Finset (Fin d → Bool), S ⊆ Z →
        omitSeparated 2 S → omitIllumination K S := by
      intro S hS hs
      exact omit_illumination hm f hNorm t ht0 ht1 hWit (hmiss S hS)
        hs (Or.inr hcommon) (Or.inr ⟨hW, hB⟩)
    refine ⟨htwo, ?_⟩
    obtain ⟨S, hS, hs, hcard⟩ := omit_pack_two Z
    have hbound := omit_card_bound hNorm.1 hs (htwo S hS hs)
    exact le_trans (Nat.add_le_add_left hcard _) hbound

end SlabsIllumination
