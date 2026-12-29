-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

private theorem blocks22_base_lt {x : ℝ}
    (hx : x ^ 5 ≤ 48 / (25 * Real.pi ^ 2)) :
    x < 0.72085 := by
  apply lt_of_pow_lt_pow_left₀ 5 (by norm_num)
  calc
    x ^ 5 ≤ 48 / (25 * Real.pi ^ 2) := hx
    _ ≤ 48 / (25 * (3.1415 : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 2) (by norm_num)
    _ < (0.72085 : ℝ) ^ 5 := by norm_num

private def blockMoment22 (r : ℕ) : ℝ :=
  (r : ℝ) + 11 / 16 * (r : ℝ) * ((r : ℝ) - 1)

private theorem blockMoment22_pos (r : ℕ) (hr : 1 ≤ r) :
    0 < blockMoment22 r := by
  have h : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one h
  unfold blockMoment22
  exact add_pos_of_pos_of_nonneg hp
    (mul_nonneg (mul_nonneg (by norm_num) hp.le) (sub_nonneg.mpr h))

private theorem blockMoment22_step (r : ℕ) (hr : 3 ≤ r) :
    (0.72085 : ℝ) ^ 2 * blockMoment22 (r + 1) ≤ blockMoment22 r := by
  have h : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  calc
    _ ≤ (9 / 16 : ℝ) * blockMoment22 (r + 1) :=
      mul_le_mul_of_nonneg_right (by norm_num)
        (blockMoment22_pos (r + 1) (by omega)).le
    _ ≤ blockMoment22 r := by
      unfold blockMoment22
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [h, sq_nonneg ((r : ℝ) - 3)]

private theorem blockMoment22_large (r : ℕ) (hr : 3 ≤ r) :
    ((0.72085 : ℝ) ^ r) ^ 2 * blockMoment22 r < 1 := by
  induction r, hr using Nat.le_induction with
  | base => norm_num [blockMoment22]
  | succ r hr ih =>
    rw [pow_succ (0.72085 : ℝ) r, mul_pow, mul_assoc]
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (blockMoment22_step r hr) (sq_nonneg _)) ih

theorem block_factor_lt_one_22_5 (r : ℕ) (hr : 1 ≤ r) :
    (0.72085 : ℝ) ^ r *
      Real.sqrt ((r : ℝ) + 11 / 16 * (r : ℝ) * ((r : ℝ) - 1)) < 1 := by
  change (0.72085 : ℝ) ^ r * Real.sqrt (blockMoment22 r) < 1
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rw [mul_pow, Real.sq_sqrt (blockMoment22_pos r hr).le, one_pow]
  by_cases h : 3 ≤ r
  · exact blockMoment22_large r h
  have hsmall : r = 1 ∨ r = 2 := by omega
  rcases hsmall with h1 | h2 <;> subst r <;> norm_num [blockMoment22]

private theorem blocks22_prod_le_one {ι : Type} (s : Finset ι)
    (r : ι → ℕ) (hr : ∀ i, 1 ≤ r i) :
    (0.72085 : ℝ) ^ (∑ i ∈ s, r i) *
      (∏ i ∈ s, Real.sqrt (blockMoment22 (r i))) ≤ 1 := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_one₀
  · intro i _
    exact mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  · intro i _
    exact (block_factor_lt_one_22_5 (r i) (hr i)).le

private theorem blocks22_allocate {ι : Type} (s : Finset ι)
    (r : ι → ℕ) (hr : ∀ i, 1 ≤ r i)
    {k : ℕ} (hk : k ≠ 0) (hs : (∑ i ∈ s, r i) ≤ k)
    {x : ℝ} (hx : 0 ≤ x) (hlt : x < 0.72085) :
    x ^ k * (∏ i ∈ s, Real.sqrt (blockMoment22 (r i))) < 1 := by
  have hp : 0 < ∏ i ∈ s, Real.sqrt (blockMoment22 (r i)) := by
    apply Finset.prod_pos
    intro i _
    exact Real.sqrt_pos.mpr (blockMoment22_pos (r i) (hr i))
  have hpow : x ^ k < (0.72085 : ℝ) ^ (∑ i ∈ s, r i) := by
    calc
      x ^ k < (0.72085 : ℝ) ^ k := pow_lt_pow_left₀ hlt hx hk
      _ ≤ (0.72085 : ℝ) ^ (∑ i ∈ s, r i) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hpow hp)
    (blocks22_prod_le_one s r hr)

theorem blocks_strict_22_5 (n : ℕ) (hn : 2 ≤ n)
    {ι : Type} [Fintype ι] (r : ι → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hsum : (∑ i, r i) ≤ n)
    (hcase : (∑ i, r i) < n ∨ ∃ i, r i = 1)
    (x : ℝ) (hx : 0 ≤ x)
    (hx5 : x ^ 5 ≤ 48 / (25 * Real.pi ^ 2)) :
    x ^ (n - 1) *
      (∏ i, Real.sqrt ((r i : ℝ) + 11 / 16 * (r i : ℝ) *
        ((r i : ℝ) - 1))) < 1 := by
  classical
  have hlt := blocks22_base_lt hx5
  have hk : n - 1 ≠ 0 := by omega
  let b : ι → ℝ := fun i => Real.sqrt (blockMoment22 (r i))
  change x ^ (n - 1) * (∏ i, b i) < 1
  rcases hcase with hshort | ⟨j, hj⟩
  · exact blocks22_allocate univ r hr hk (by omega) hx hlt
  · have hbj : b j = 1 := by simp [b, blockMoment22, hj]
    have herase := Finset.sum_erase_add univ r (mem_univ j)
    have hs : (∑ i ∈ univ.erase j, r i) ≤ n - 1 := by omega
    rw [← Finset.prod_erase univ (f := b) (a := j) hbj]
    exact blocks22_allocate (univ.erase j) r hr hk hs hx hlt

end Networks
