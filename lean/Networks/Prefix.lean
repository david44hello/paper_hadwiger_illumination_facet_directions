-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

variable {V : Type*} [Fintype V]
variable (f : V ≃ Fin (Fintype.card V))

/-- The first `k` vertices in the order given by `f`. -/
def orderPrefix (k : ℕ) : Finset V :=
  univ.filter fun v => (f v).val < k

private theorem sum_orderPrefix_succ {A : Type*} [AddCommMonoid A]
    (g : V → A) (k : ℕ) (hk : k < Fintype.card V) :
    (∑ v ∈ orderPrefix f k.succ, g v) =
      (∑ v ∈ orderPrefix f k, g v) + g (f.symm ⟨k, hk⟩) := by
  classical
  let w := f.symm ⟨k, hk⟩
  have hw : (f w).val = k := by simp [w]
  have hs : orderPrefix f k.succ = insert w (orderPrefix f k) := by
    ext v
    have he : v = w ↔ (f v).val = k := by
      constructor
      · intro h
        rw [h, hw]
      · intro h
        exact f.injective (Fin.ext (h.trans hw.symm))
    simp only [orderPrefix, mem_insert, mem_filter, mem_univ, true_and,
      he, Nat.lt_succ_iff, le_iff_eq_or_lt]
  have hn : w ∉ orderPrefix f k := by simp [orderPrefix, hw]
  rw [hs, sum_insert hn, add_comm]

private theorem sum_orderInterval (g : V → ℝ) {i j : ℕ} (hij : i ≤ j) :
    (∑ v ∈ univ.filter (fun v => i ≤ (f v).val ∧ (f v).val < j), g v) =
      (∑ v ∈ orderPrefix f j, g v) - ∑ v ∈ orderPrefix f i, g v := by
  classical
  let s : Finset V := univ.filter fun v => i ≤ (f v).val ∧ (f v).val < j
  have hd : Disjoint s (orderPrefix f i) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hvi
    simp only [s, orderPrefix, mem_filter, mem_univ, true_and] at hv hvi
    exact (not_lt_of_ge hv.1) hvi
  have hu : s ∪ orderPrefix f i = orderPrefix f j := by
    ext v
    simp only [s, orderPrefix, mem_union, mem_filter, mem_univ, true_and]
    omega
  change (∑ v ∈ s, g v) =
    (∑ v ∈ orderPrefix f j, g v) - ∑ v ∈ orderPrefix f i, g v
  rw [eq_sub_iff_add_eq, ← sum_union hd, hu]

/-- Round by taking successive differences of floors of prefix sums. -/
def prefixFloorRound (b : V → ℝ) (v : V) : ℕ :=
  ⌊∑ w ∈ orderPrefix f (f v).val.succ, b w⌋₊ -
    ⌊∑ w ∈ orderPrefix f (f v).val, b w⌋₊

/-- Each rounded prefix total is the floor of the original prefix total. -/
theorem sum_prefixFloorRound (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    (∑ v ∈ orderPrefix f k, prefixFloorRound f b v) =
      ⌊∑ v ∈ orderPrefix f k, b v⌋₊ := by
  induction k with
  | zero =>
    simp [orderPrefix]
  | succ k ih =>
    have hlt : k < Fintype.card V := hk
    have hle : (∑ v ∈ orderPrefix f k, b v) ≤
        ∑ v ∈ orderPrefix f k.succ, b v := by
      rw [sum_orderPrefix_succ f b k hlt]
      exact le_add_of_nonneg_right (hb _)
    rw [sum_orderPrefix_succ f (prefixFloorRound f b) k hlt, ih hlt.le]
    simp only [prefixFloorRound, Equiv.apply_symm_apply]
    exact Nat.add_sub_of_le (Nat.floor_mono hle)

private theorem prefixFloorRound_error (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    (k : ℕ) (hk : k ≤ Fintype.card V) :
    (∑ v ∈ orderPrefix f k, ((prefixFloorRound f b v : ℝ) - b v)) ∈
      Set.Ioc (-1 : ℝ) 0 := by
  rw [sum_sub_distrib, ← Nat.cast_sum, sum_prefixFloorRound f b hb k hk]
  have hn : 0 ≤ ∑ v ∈ orderPrefix f k, b v :=
    sum_nonneg fun v _ => hb v
  refine ⟨?_, sub_nonpos.mpr (Nat.floor_le hn)⟩
  linarith only [Nat.lt_floor_add_one (∑ v ∈ orderPrefix f k, b v)]

/-- Prefix floor rounding preserves an integral total. -/
theorem sum_prefixFloorRound_eq (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    {m : ℕ} (hsum : (∑ v, b v) = (m : ℝ)) :
    (∑ v, prefixFloorRound f b v) = m := by
  have hfull : orderPrefix f (Fintype.card V) = univ := by
    unfold orderPrefix
    exact Finset.filter_eq_self.mpr fun v _ => (f v).isLt
  have h := sum_prefixFloorRound f b hb (Fintype.card V) le_rfl
  rw [hfull, hsum, Nat.floor_natCast] at h
  exact h

/-- The discrepancy on every half-open interval has modulus less than one. -/
theorem prefixFloorRound_interval (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Fintype.card V) :
    |∑ v ∈ univ.filter (fun v => i ≤ (f v).val ∧ (f v).val < j),
      ((prefixFloorRound f b v : ℝ) - b v)| < 1 := by
  rw [sum_orderInterval f (fun v => (prefixFloorRound f b v : ℝ) - b v) hij,
    abs_lt]
  have hi := prefixFloorRound_error f b hb i (hij.trans hj)
  have hj' := prefixFloorRound_error f b hb j hj
  constructor
  · linarith only [hj'.1, hi.2]
  · linarith only [hi.1, hj'.2]

/-- The prefix floor construction of Proposition 2.3. -/
theorem exists_prefix_floor_rounding (b : V → ℝ) (hb : ∀ v, 0 ≤ b v)
    {m : ℕ} (hsum : (∑ v, b v) = (m : ℝ)) :
    ∃ c : V → ℕ, (∑ v, c v) = m ∧
      ∀ i j : ℕ, i ≤ j → j ≤ Fintype.card V →
        |∑ v ∈ univ.filter (fun v => i ≤ (f v).val ∧ (f v).val < j),
          ((c v : ℝ) - b v)| < 1 := by
  refine ⟨prefixFloorRound f b, sum_prefixFloorRound_eq f b hb hsum, ?_⟩
  intro i j hij hj
  exact prefixFloorRound_interval f b hb hij hj

end Networks
