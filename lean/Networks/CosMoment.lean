-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false
open scoped Real

def pMoment (t : ℝ) : ℝ :=
  (∫ u : ℝ in -Real.pi..Real.pi, |Real.cos (u / ((2 : ℕ) : ℝ))| ^ t) / (((2 : ℕ) : ℝ) * Real.pi)

theorem pMoment_natCast (n : ℕ) :
    pMoment (n : ℝ) =
      (∫ x : ℝ in -(π / 2)..(π / 2), Real.cos x ^ n) / π := by
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  unfold pMoment; simp only [Nat.cast_ofNat]
  rw [intervalIntegral.integral_comp_div (fun x : ℝ => |Real.cos x| ^ (n : ℝ)) h2,
    smul_eq_mul, neg_div, mul_div_mul_left _ _ h2]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (neg_le_self Real.pi_div_two_pos.le)] at hx
  simp only [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hx), Real.rpow_natCast]

theorem pMoment_add_two (n : ℕ) :
    pMoment ((n + 2 : ℕ) : ℝ) =
      ((n : ℝ) + 1) / ((n : ℝ) + 2) * pMoment (n : ℝ) := by
  have hn : n + 1 ≠ 0 := Nat.succ_ne_zero n
  rw [pMoment_natCast (n + 2), pMoment_natCast n, integral_cos_pow n]
  simp only [Real.cos_neg, Real.cos_pi_div_two, zero_pow hn, zero_mul,
    sub_self, zero_div, zero_add, mul_div_assoc]

theorem pMoment_zero : pMoment 0 = 1 := by
  have h := pMoment_natCast 0
  rw [Nat.cast_zero] at h
  rw [h]
  simp only [pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
    sub_neg_eq_add, add_halves, div_self Real.pi_ne_zero]

theorem pMoment_one : pMoment 1 = 2 / π := by
  have h := pMoment_natCast 1
  rw [Nat.cast_one] at h
  rw [h]
  norm_num [integral_cos, Real.sin_neg, Real.sin_pi_div_two]

theorem pMoment_four : pMoment 4 = 3 / 8 := by
  have h := pMoment_add_two (0 + 2)
  rw [pMoment_add_two 0] at h
  norm_num [pMoment_zero] at h
  exact h

theorem pMoment_five : pMoment 5 = 16 / (15 * π) := by
  have h := pMoment_add_two (1 + 2)
  rw [pMoment_add_two 1] at h
  norm_num [pMoment_one] at h
  rw [h]
  field_simp [Real.pi_ne_zero] <;> ring

theorem pMoment_ten : pMoment 10 = 252 / 1024 := by
  have h := pMoment_add_two (4 + 2 + 2)
  rw [pMoment_add_two (4 + 2), pMoment_add_two 4] at h
  norm_num [pMoment_four] at h
  norm_num [h]

private theorem continuous_pMoment_integrand {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun u : ℝ => |Real.cos (u / 2)| ^ t) := by
  have hd : Continuous (fun u : ℝ => u / 2) :=
    continuous_id.div_const (2 : ℝ)
  exact (Real.continuous_cos.comp hd).abs.rpow_const (fun _ => Or.inr ht)

private theorem intervalIntegrable_pMoment {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ => |Real.cos (u / 2)| ^ t)
      MeasureTheory.volume (-π) π :=
  (continuous_pMoment_integrand ht).intervalIntegrable _ _

theorem pMoment_pos {t : ℝ} (ht : 0 ≤ t) : 0 < pMoment t := by
  unfold pMoment
  refine div_pos (intervalIntegral.integral_pos (neg_lt_self Real.pi_pos)
    (continuous_pMoment_integrand ht).continuousOn ?_ ?_) Real.two_pi_pos
  · exact fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
  · refine ⟨0, ⟨neg_nonpos_of_nonneg Real.pi_pos.le, Real.pi_pos.le⟩, ?_⟩
    simp

private theorem normalized_rpow_le {x s t a b v w : ℝ}
    (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : v + w = 1) :
    x ^ (s * v + t * w) / (a ^ v * b ^ w) ≤
      v * (x ^ s / a) + w * (x ^ t / b) := by
  rw [Real.rpow_add_of_nonneg hx (mul_nonneg hs hv) (mul_nonneg ht hw),
    Real.rpow_mul hx s v, Real.rpow_mul hx t w, ← div_mul_div_comm,
    ← Real.div_rpow (Real.rpow_nonneg hx s) ha v,
    ← Real.div_rpow (Real.rpow_nonneg hx t) hb w]
  exact Real.geom_mean_le_arith_mean2_weighted hv hw
    (div_nonneg (Real.rpow_nonneg hx s) ha)
    (div_nonneg (Real.rpow_nonneg hx t) hb) hsum

private theorem pMoment_div_le {r s t a b c v w : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : ∀ x : ℝ, 0 ≤ x →
      x ^ r / c ≤ v * (x ^ s / a) + w * (x ^ t / b)) :
    pMoment r / c ≤ v * (pMoment s / a) + w * (pMoment t / b) := by
  have hf := ((intervalIntegrable_pMoment hs).div_const a).const_mul v
  have hg := ((intervalIntegrable_pMoment ht).div_const b).const_mul w
  have hi := intervalIntegral.integral_mono (neg_le_self Real.pi_pos.le)
    ((intervalIntegrable_pMoment hr).div_const c) (hf.add hg)
    (fun u => h _ (abs_nonneg (Real.cos (u / 2))))
  rw [intervalIntegral.integral_add hf hg] at hi
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at hi
  unfold pMoment; simp only [Nat.cast_ofNat]
  rw [div_right_comm _ (2 * π) c, div_right_comm _ (2 * π) a,
    div_right_comm _ (2 * π) b, ← mul_div_assoc v, ← mul_div_assoc w, ← add_div]
  exact div_le_div_of_nonneg_right hi Real.two_pi_pos.le

theorem pMoment_interpolate {s t v w : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hsum : v + w = 1) :
    pMoment (s * v + t * w) ≤ pMoment s ^ v * pMoment t ^ w := by
  have h₁ := pMoment_pos hs
  have h₂ := pMoment_pos ht
  have hpos := mul_pos (Real.rpow_pos_of_pos h₁ v) (Real.rpow_pos_of_pos h₂ w)
  apply (div_le_one₀ hpos).mp
  calc
    _ ≤ v * (pMoment s / pMoment s) + w * (pMoment t / pMoment t) :=
      pMoment_div_le (add_nonneg (mul_nonneg hs hv) (mul_nonneg ht hw)) hs ht
        (fun _ hx => normalized_rpow_le hx hs ht h₁.le h₂.le hv hw hsum)
    _ = 1 := by
      rw [div_self h₁.ne', div_self h₂.ne', mul_one, mul_one, hsum]

theorem pMoment_twenty_two_fifths_pow_five :
    pMoment (22 / 5) ^ 5 ≤ pMoment 4 ^ 3 * pMoment 5 ^ 2 := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have h := pMoment_interpolate (v := 3 / 5) (w := 2 / 5) h4 h5
    (by norm_num) (by norm_num) (by norm_num)
  rw [show (4 : ℝ) * (3 / 5) + 5 * (2 / 5) = 22 / 5 by norm_num] at h
  have hp := pow_le_pow_left₀ (pMoment_pos (t := 22 / 5) (by norm_num)).le h 5
  rw [mul_pow, ← Real.rpow_mul_natCast (pMoment_pos h4).le,
    ← Real.rpow_mul_natCast (pMoment_pos h5).le] at hp
  norm_num [Real.rpow_ofNat] at hp
  exact hp

theorem pMoment_twenty_two_fifths_le :
    (2 * pMoment (22 / 5)) ^ 5 ≤ 48 / (25 * Real.pi ^ 2) := by
  rw [mul_pow]
  calc
    _ ≤ (2 : ℝ) ^ 5 * (pMoment 4 ^ 3 * pMoment 5 ^ 2) :=
      mul_le_mul_of_nonneg_left pMoment_twenty_two_fifths_pow_five (by norm_num)
    _ = 48 / (25 * Real.pi ^ 2) := by
      rw [pMoment_four, pMoment_five]
      field_simp [Real.pi_ne_zero] <;> ring

end Networks
