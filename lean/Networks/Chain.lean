-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

section

variable {V : Type} [DecidableEq V]

private theorem exists_low_subset (D : Finset V) (f : V → ℝ)
    (m : ℕ) (hm : m ≤ D.card) :
    ∃ S ⊆ D, S.card = m ∧ ∀ j ∈ D \ S, ∀ i ∈ S, f i ≤ f j := by
  induction m generalizing D with
  | zero =>
    exact ⟨∅, empty_subset _, card_empty,
      fun _ _ i hi => (notMem_empty i hi).elim⟩
  | succ m ih =>
    obtain ⟨x, hx, hmin⟩ := D.exists_min_image f (card_pos.mp (by omega))
    have hsize : m ≤ (D.erase x).card := by
      rw [card_erase_of_mem hx]
      omega
    obtain ⟨S, hS, hc, hord⟩ := ih (D.erase x) hsize
    have hxS : x ∉ S := fun h => (mem_erase.mp (hS h)).1 rfl
    refine ⟨insert x S, insert_subset hx (hS.trans (erase_subset x D)), ?_, ?_⟩
    · rw [card_insert_of_notMem hxS, hc]
    · intro j hj i hi
      obtain ⟨hjD, hjS⟩ := mem_sdiff.mp hj
      rcases mem_insert.mp hi with rfl | hiS
      · exact hmin j hjD
      · have hje : j ∈ D.erase x :=
          mem_erase.mpr ⟨fun h => hjS (mem_insert.mpr (Or.inl h)), hjD⟩
        exact hord j (mem_sdiff.mpr
          ⟨hje, fun h => hjS (mem_insert.mpr (Or.inr h))⟩) i hiS

private theorem exists_extreme_subsets (D : Finset V) (a : V → ℝ)
    (p q : ℕ) (hpq : p + q ≤ D.card) :
    ∃ A B : Finset V, A ⊆ D ∧ B ⊆ D ∧ Disjoint A B ∧
      A.card = p ∧ B.card = q ∧
      (∀ j ∈ D \ A, ∀ i ∈ A, 1 - a i ≤ 1 - a j) ∧
      (∀ j ∈ D \ B, ∀ i ∈ B, a i ≤ a j) := by
  obtain ⟨A, hA, hcA, hoA⟩ :=
    exists_low_subset D (fun i => 1 - a i) p (by omega)
  have hleft : q ≤ (D \ A).card := by
    rw [card_sdiff_of_subset hA]
    omega
  obtain ⟨B, hB, hcB, hoB⟩ := exists_low_subset (D \ A) a q hleft
  obtain ⟨hBD, hBA⟩ := Finset.subset_sdiff.mp hB
  refine ⟨A, B, hA, hBD, hBA.symm, hcA, hcB, hoA, ?_⟩
  intro j hj i hi
  obtain ⟨hjD, hjB⟩ := mem_sdiff.mp hj
  by_cases hjA : j ∈ A
  · exact (sub_le_sub_iff_left (1 : ℝ)).mp (hoA i (hB hi) j hjA)
  · exact hoB j (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hjD, hjA⟩, hjB⟩) i hi

private theorem constant_of_cross_eq {D S : Finset V} (f : V → ℝ)
    (hs : 0 < S.card) (ht : S.card < D.card)
    (he : ∀ j ∈ D \ S, ∀ i ∈ S, f i = f j) :
    ∀ i ∈ D, ∀ j ∈ D, f i = f j := by
  obtain ⟨u, hu⟩ := card_pos.mp hs
  obtain ⟨v, hv⟩ := sdiff_nonempty_of_card_lt_card ht
  have hc (x : V) (hx : x ∈ D) : f x = f u := by
    by_cases h : x ∈ S
    · exact (he v hv x h).trans (he v hv u hu).symm
    · exact (he x (mem_sdiff.mpr ⟨hx, h⟩) u hu).symm
  exact fun i hi j hj => (hc i hi).trans (hc j hj).symm

private theorem low_average {D S : Finset V} (f : V → ℝ)
    (hS : S ⊆ D) (hs : 0 < S.card) (ht : S.card < D.card)
    (hord : ∀ j ∈ D \ S, ∀ i ∈ S, f i ≤ f j) :
    (D.card : ℝ) * (∑ i ∈ S, f i) ≤ (S.card : ℝ) * (∑ j ∈ D, f j) ∧
    ((D.card : ℝ) * (∑ i ∈ S, f i) = (S.card : ℝ) * (∑ j ∈ D, f j) →
      ∀ i ∈ D, ∀ j ∈ D, f i = f j) := by
  have hrow (j : V) (hj : j ∈ D \ S) :
      (∑ i ∈ S, f i) ≤ ∑ _i ∈ S, f j :=
    Finset.sum_le_sum (hord j hj)
  rw [← Finset.sum_sdiff hS, ← card_sdiff_add_card_eq_card hS,
    Nat.cast_add, add_mul, mul_add]
  constructor
  · refine add_le_add ?_ le_rfl
    simpa only [sum_const, nsmul_eq_mul, ← Finset.mul_sum] using
      Finset.sum_le_sum hrow
  · intro he
    apply constant_of_cross_eq f hs ht
    intro j hj
    apply (Finset.sum_eq_sum_iff_of_le (hord j hj)).mp
    refine (Finset.sum_eq_sum_iff_of_le hrow).mp ?_ j hj
    simpa only [sum_const, nsmul_eq_mul, ← Finset.mul_sum] using
      add_right_cancel he

private theorem small_product_eq {m r n : ℕ}
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hsize : m + 1 + r = n)
    (hn : n ≤ 6) (hprod : n ≤ m * r) :
    n = 6 ∧ m * r = n := by
  have hcases : m = 2 ∨ m = 3 := by omega
  rcases hcases with rfl | rfl <;> omega

private theorem low_sum_lt_one {D S : Finset V} (f : V → ℝ)
    (hS : S ⊆ D) (hord : ∀ j ∈ D \ S, ∀ i ∈ S, f i ≤ f j)
    (hf : ∀ i ∈ D, f i < 1)
    (r : ℕ) (htotal : ∑ i ∈ D, f i = (r : ℝ))
    (hr : 2 ≤ r) (hs : 0 < S.card)
    (hsize : S.card + 1 + r = D.card)
    (hcnt : D.card ≤ 5 ∨ D.card = 6 ∧ ∃ i ∈ D, ∃ j ∈ D, f i ≠ f j) :
    (∑ i ∈ S, f i) < 1 := by
  by_cases hone : S.card = 1
  · obtain ⟨x, rfl⟩ := card_eq_one.mp hone
    rw [sum_singleton]
    exact hf x (hS (mem_singleton_self x))
  obtain ⟨hle, heq⟩ := low_average f hS hs (by omega) hord
  rw [htotal, ← Nat.cast_mul] at hle heq
  refine lt_of_not_ge fun hb => ?_
  have hn : (D.card : ℝ) ≤ (D.card : ℝ) * (∑ i ∈ S, f i) :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hb
  have hprod : D.card ≤ S.card * r := Nat.cast_le.mp (hn.trans hle)
  have hd : D.card ≤ 6 := by
    rcases hcnt with h | ⟨h, _⟩ <;> omega
  obtain ⟨hn6, he⟩ := small_product_eq (by omega) hr hsize hd hprod
  rw [he] at hle heq
  have hconst := heq (le_antisymm hle hn)
  rcases hcnt with h | ⟨_, i, hi, j, hj, hne⟩
  · omega
  · exact hne (hconst i hi j hj)

private theorem exists_remaining_pair {D U : Finset V}
    (hU : U ⊆ D) (hc : U.card + 2 = D.card) :
    ∃ x y : V, D = insert x (insert y U) ∧ x ∉ U ∧ y ∉ U ∧ x ≠ y := by
  have htwo : (D \ U).card = 2 := by
    rw [card_sdiff_of_subset hU]
    omega
  obtain ⟨x, y, hxy, hpair⟩ := card_eq_two.mp htwo
  have hx : x ∈ D \ U := by simp [hpair]
  have hy : y ∈ D \ U := by simp [hpair]
  refine ⟨x, y, ?_, (mem_sdiff.mp hx).2, (mem_sdiff.mp hy).2, hxy⟩
  calc
    D = (D \ U) ∪ U := (sdiff_union_of_subset hU).symm
    _ = insert x (insert y U) := by
      rw [hpair, insert_union, singleton_union]

end

theorem exists_strict_demand_partition {V : Type} [Fintype V] [DecidableEq V]
    (D : Finset V) (a : V → ℝ)
    (hpos : ∀ v ∈ D, 0 < a v ∧ a v < 1)
    (k : ℕ) (hk : ∑ v ∈ D, a v = (k : ℝ))
    (hlo : 2 ≤ k) (hhi : k + 2 ≤ D.card)
    (hcnt : D.card ≤ 5 ∨ D.card = 6 ∧ ∃ i ∈ D, ∃ j ∈ D, a i ≠ a j) :
    ∃ (A B : Finset V) (x y : V),
      D = insert x (insert y (A ∪ B)) ∧ Disjoint A B ∧
      x ∉ A ∪ B ∧ y ∉ A ∪ B ∧ x ≠ y ∧ A.card + 1 = k ∧
      (∑ v ∈ A, (1 - a v)) < 1 ∧ (∑ v ∈ B, a v) < 1 := by
  obtain ⟨A, B, hA, hB, hd, hcA, hcB, hoA, hoB⟩ :=
    exists_extreme_subsets D a (k - 1) (D.card - k - 1) (by omega)
  have hU : A ∪ B ⊆ D := union_subset hA hB
  have hc : (A ∪ B).card + 2 = D.card := by
    rw [card_union_of_disjoint hd]
    omega
  obtain ⟨x, y, hD, hx, hy, hxy⟩ := exists_remaining_pair hU hc
  refine ⟨A, B, x, y, hD, hd, hx, hy, hxy, by omega, ?_, ?_⟩
  · have htotal : (∑ v ∈ D, (1 - a v)) = ((D.card - k : ℕ) : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hk,
        Nat.cast_sub (show k ≤ D.card by omega)]
    refine low_sum_lt_one (fun v => 1 - a v) hA hoA
      (fun v hv => sub_lt_self _ (hpos v hv).1)
      (D.card - k) htotal (by omega) (by omega) (by omega) ?_
    rcases hcnt with h | ⟨h, i, hi, j, hj, hne⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, i, hi, j, hj, fun he => hne (sub_right_inj.mp he)⟩
  · exact low_sum_lt_one a hB hoB (fun v hv => (hpos v hv).2)
      k hk hlo (by omega) (by omega) hcnt

end Networks
