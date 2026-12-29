-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

variable {ι : Type*}

private lemma weighted_power_four {a : ℝ} (ha : 0 < a) (m : ℕ) (u : ℝ) :
    ((a ^ m) ^ (u / 8)) ^ (4 : ℕ) = a ^ (u * (m : ℝ) / 2) := by
  have he : u * (m : ℝ) / 2 = (m : ℝ) * (u / 8 * 4) := by ring
  rw [he, Real.rpow_mul ha.le (m : ℝ) (u / 8 * 4), Real.rpow_natCast a m,
    Real.rpow_mul (pow_pos ha m).le (u / 8) 4, Real.rpow_ofNat _ 4]

private lemma weighted_product_four {a : ℝ} (ha : 0 < a)
    (m : ι → ℕ) (w : ι → ℝ) (s : Finset ι) :
    (∏ i ∈ s, (a ^ m i) ^ (w i / 8)) ^ (4 : ℕ) =
      a ^ ((∑ i ∈ s, w i * (m i : ℝ)) / 2) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
      rw [prod_cons, mul_pow, ih, weighted_power_four ha, sum_cons,
        add_div, Real.rpow_add ha]

variable [Fintype ι]

theorem centered_weighted_rank_bound {k : ℕ} (hk : 1 ≤ k)
    (l L : ι → ℕ) (hl : ∀ i, k ≤ 2 * l i + L i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = 4) (hL : (∑ i, w i * (L i : ℝ)) ≤ 4) :
    ((k - 1 : ℕ) : ℝ) ≤ (∑ i, w i * (l i : ℝ)) / 2 := by
  have hsum : (∑ i, w i) * (k : ℝ) ≤
      2 * (∑ i, w i * (l i : ℝ)) + (∑ i, w i * (L i : ℝ)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (k : ℝ) ≤ 2 * (l i : ℝ) + (L i : ℝ) := by
      exact_mod_cast hl i
    calc
      w i * (k : ℝ) ≤ w i * (2 * (l i : ℝ) + (L i : ℝ)) :=
        mul_le_mul_of_nonneg_left hi (hw i)
      _ = 2 * (w i * (l i : ℝ)) + w i * (L i : ℝ) := by ring
  rw [hs] at hsum
  rw [Nat.cast_sub hk, Nat.cast_one]
  linarith only [hsum, hL]

private lemma centered_product_four_le {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hb₁ : b ≤ 1)
    (k : ℕ) (l : ι → ℕ) (w : ι → ℝ)
    (hs : (∑ i, w i) = 4)
    (hl : ((k - 1 : ℕ) : ℝ) ≤ (∑ i, w i * (l i : ℝ)) / 2) :
    (∏ i, (a ^ k * b ^ l i) ^ (w i / 8)) ^ (4 : ℕ) ≤
      a ^ (2 * k) * b ^ (k - 1) := by
  have hsplit (i : ι) :
      (a ^ k * b ^ l i) ^ (w i / 8) =
        (a ^ k) ^ (w i / 8) * (b ^ l i) ^ (w i / 8) :=
    Real.mul_rpow (pow_pos ha k).le (pow_pos hb (l i)).le
  have hk : (∑ i, w i * (k : ℝ)) / 2 = ((2 * k : ℕ) : ℝ) := by
    rw [← Finset.sum_mul, hs, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp only [hsplit, Finset.prod_mul_distrib]
  rw [mul_pow, weighted_product_four ha (fun _ : ι => k) w univ,
    weighted_product_four hb l w univ, hk, Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (pow_pos ha _).le
  rw [← Real.rpow_natCast b (k - 1)]
  exact Real.rpow_le_rpow_of_exponent_ge hb hb₁ hl

theorem centered_final_estimate {k n : ℕ} (hk : 1 ≤ k) (_hn : 2 * k ≤ n)
    (l L : ι → ℕ) (hl : ∀ i, k ≤ 2 * l i + L i)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = 4) (hL : (∑ i, w i * (L i : ℝ)) ≤ 4)
    (helem : (2 : ℝ) ^ (4 * (k - 1)) * (3 / 4 : ℝ) ^ (4 * (n - 1)) *
      (5 / 6 : ℝ) ^ (2 * k) * (13 / 15 : ℝ) ^ (k - 1) < 1) :
    (2 : ℝ) ^ (k - 1) * (3 / 4 : ℝ) ^ (n - 1) *
      (∏ i, ((5 / 6 : ℝ) ^ k * (13 / 15 : ℝ) ^ l i) ^ (w i / 8)) < 1 := by
  have hrank := centered_weighted_rank_bound hk l L hl w hw hs hL
  have hprod := centered_product_four_le
    (by norm_num : (0 : ℝ) < 5 / 6)
    (by norm_num : (0 : ℝ) < 13 / 15)
    (by norm_num) k l w hs hrank
  refine lt_of_pow_lt_pow_left₀ 4 zero_le_one ?_
  rw [one_pow, mul_pow, mul_pow, ← pow_mul' (2 : ℝ), ← pow_mul' (3 / 4 : ℝ)]
  rw [mul_assoc _ ((5 / 6 : ℝ) ^ (2 * k))] at helem
  refine lt_of_le_of_lt ?_ helem
  exact mul_le_mul_of_nonneg_left hprod (by positivity)

end Networks
