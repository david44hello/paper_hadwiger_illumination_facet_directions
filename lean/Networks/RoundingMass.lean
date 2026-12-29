-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset

namespace Networks

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

private lemma rounding_share_combo (G : Net V E) (x y : E → ℝ)
    {a d : ℝ} (had : a + d = 1) (e : E) (v : V) :
    G.share (a • x + d • y) e v =
      a * G.share x e v + d * G.share y e v := by
  have hc : 1 - (a * x e + d * y e) =
      a * (1 - x e) + d * (1 - y e) := by
    rw [mul_sub, mul_sub, mul_one, mul_one, sub_add_sub_comm, had]
  simp only [Net.share, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc]
  split_ifs <;> ring

private lemma rounding_total_combo (G : Net V E) (S : Finset V)
    (x y : E → ℝ) {a d : ℝ} (had : a + d = 1) :
    (∑ v ∈ S, G.total (a • x + d • y) v) =
      a * (∑ v ∈ S, G.total x v) + d * (∑ v ∈ S, G.total y v) := by
  simp only [Net.total, rounding_share_combo G x y had,
    sum_add_distrib, ← Finset.mul_sum]

private lemma convex_rounding_threshold (G : Net V E) (S : Finset V)
    (t : ℝ) :
    Convex ℝ {q : E → ℝ | t ≤ ∑ v ∈ S, G.total q v} := by
  intro x hx y hy a d ha hd had
  change t ≤ ∑ v ∈ S, G.total x v at hx
  change t ≤ ∑ v ∈ S, G.total y v at hy
  change t ≤ ∑ v ∈ S, G.total (a • x + d • y) v
  rw [rounding_total_combo G S x y had]
  calc
    t = a * t + d * t := by rw [← add_mul, had, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hd)

private lemma exists_rounding_below_threshold (G : Net V E) (S : Finset V)
    {K : Set (E → ℝ)} {p : E → ℝ} {t : ℝ}
    (hp : p ∈ convexHull ℝ K)
    (hlt : (∑ v ∈ S, G.total p v) < t) :
    ∃ q ∈ K, (∑ v ∈ S, G.total q v) < t := by
  by_contra hn
  have hsub : K ⊆ {q : E → ℝ | t ≤ ∑ v ∈ S, G.total q v} := by
    intro q hq
    change t ≤ ∑ v ∈ S, G.total q v
    exact le_of_not_gt fun h => hn ⟨q, hq, h⟩
  exact hlt.not_ge (convexHull_min hsub (convex_rounding_threshold G S t) hp)

private lemma rounding_total_bits (G : Net V E) (o : E → Bool) :
    G.total (fun e => if o e then (1 : ℝ) else 0) =
      fun v => (G.indeg o v : ℝ) := by
  funext v
  unfold Net.total Net.indeg
  rw [← Finset.sum_boole]
  refine sum_congr rfl ?_
  intro e _
  cases he : o e <;> simp [Net.share, Net.head, he]

private lemma rounding_sum_indeg (G : Net V E) (o : E → Bool) :
    (∑ v, G.indeg o v) = Fintype.card E := by
  unfold Net.indeg
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp

private lemma exists_rounding_set (b : V → ℝ) (c : V → ℕ)
    (hc : ∀ v, c v = floorVec b v ∨ c v = ⌈b v⌉₊) :
    ∃ B ⊆ terminals b, c = rounded b B := by
  let B : Finset V := univ.filter fun v => floorVec b v < c v
  have hmem (v : V) : v ∈ B ↔ floorVec b v < c v := by
    simp [B]
  have hbounds (v : V) : floorVec b v ≤ c v ∧ c v ≤ ⌈b v⌉₊ := by
    rcases hc v with hv | hv
    · rw [hv]
      exact ⟨le_rfl, Nat.floor_le_ceil (b v)⟩
    · rw [hv]
      exact ⟨Nat.floor_le_ceil (b v), le_rfl⟩
  refine ⟨B, ?_, ?_⟩
  · intro v hv
    have hlt : floorVec b v < ⌈b v⌉₊ :=
      lt_of_lt_of_le ((hmem v).mp hv) (hbounds v).2
    rw [terminals, mem_filter]
    exact ⟨mem_univ v, sub_pos.mpr (Nat.lt_ceil.mp hlt)⟩
  · funext v
    unfold rounded
    by_cases hv : v ∈ B
    · rw [if_pos hv]
      exact le_antisymm
        ((hbounds v).2.trans (Nat.ceil_le_floor_add_one (b v)))
        (Nat.succ_le_of_lt ((hmem v).mp hv))
    · rw [if_neg hv, add_zero]
      exact le_antisymm
        (le_of_not_gt fun h => hv ((hmem v).mpr h)) (hbounds v).1

private lemma sum_rounded_sub_floor (b : V → ℝ) (B S : Finset V) :
    (∑ v ∈ S, ((rounded b B v : ℝ) - (floorVec b v : ℝ))) =
      ((S.filter fun v => v ∈ B).card : ℝ) := by
  rw [← Finset.sum_boole]
  refine sum_congr rfl ?_
  intro v _
  by_cases hv : v ∈ B <;> simp [rounded, hv]

private lemma rounding_set_card {b : V → ℝ} {B : Finset V} {n k : ℕ}
    (hsum : (∑ v, b v) = (n : ℝ))
    (hk : (∑ v, frac b v) = (k : ℝ))
    (hr : (∑ v, rounded b B v) = n) :
    B.card = k := by
  apply Nat.cast_injective (R := ℝ)
  calc
    (B.card : ℝ) =
        ∑ v, ((rounded b B v : ℝ) - (floorVec b v : ℝ)) := by
      rw [sum_rounded_sub_floor, filter_mem_eq_of_subset (subset_univ B)]
    _ = ∑ v, frac b v := by
      unfold frac
      rw [sum_sub_distrib, sum_sub_distrib, hsum, ← hr, Nat.cast_sum]
    _ = (k : ℝ) := hk

private lemma rounding_set_subset {b : V → ℝ} {A B : Finset V}
    (hB : B ⊆ terminals b)
    (hlt : (∑ v ∈ terminals b \ A,
      ((rounded b B v : ℝ) - (floorVec b v : ℝ))) < 1) :
    B ⊆ A := by
  rw [sum_rounded_sub_floor, Nat.cast_lt_one, card_filter_eq_zero_iff] at hlt
  intro v hv
  by_contra hn
  exact hlt v (mem_sdiff.mpr ⟨hB hv, hn⟩) hv

/-- If the fractional mass of the omitted terminals is less than one,
some usable rounding supported in `A` is realized at `p`. -/
theorem Net.exists_usable_rounded_subset (G : Net V E) (b : V → ℝ) (k : ℕ)
    (_hb : ∀ v, 0 ≤ b v)
    (hsum : (∑ v, b v) = (Fintype.card E : ℝ))
    (hk : (∑ v, frac b v) = (k : ℝ))
    {p : E → ℝ} (hp : p ∈ G.body b)
    (hhull : p ∈ convexHull ℝ {q : E → ℝ | ∃ o : E → Bool,
      Net.Respects o p ∧ G.Usable (G.indeg o) ∧
      (∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊) ∧
      q = (fun e => if o e then (1 : ℝ) else 0)})
    {A : Finset V} (_hA : A ⊆ terminals b)
    (hsmall : (∑ v ∈ terminals b \ A, frac b v) < 1) :
    ∃ B ⊆ A, B.card = k ∧ G.Usable (rounded b B) ∧
      G.Realizes (rounded b B) p := by
  have hlt : (∑ v ∈ terminals b \ A, G.total p v) <
      1 + ∑ v ∈ terminals b \ A, (floorVec b v : ℝ) := by
    rw [hp.2, ← sub_lt_iff_lt_add, ← sum_sub_distrib]
    exact hsmall
  obtain ⟨q, hq, hqsmall⟩ :=
    exists_rounding_below_threshold G (terminals b \ A) hhull hlt
  obtain ⟨o, ho, hu, hv, rfl⟩ := hq
  obtain ⟨B, hB, heq⟩ := exists_rounding_set b (G.indeg o) hv
  rw [rounding_total_bits G o, heq, ← sub_lt_iff_lt_add,
    ← sum_sub_distrib] at hqsmall
  have hBA : B ⊆ A := rounding_set_subset hB hqsmall
  have hcard : B.card = k := by
    apply rounding_set_card hsum hk
    rw [← heq]
    exact rounding_sum_indeg G o
  refine ⟨B, hBA, hcard, ?_, ⟨o, heq, ho⟩⟩
  rw [← heq]
  exact hu

end Networks
