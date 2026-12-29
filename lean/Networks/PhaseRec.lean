-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Recurrence for the real cosine Fourier coefficients -/
@[expose] public section

noncomputable section
open Finset

set_option autoImplicit false

namespace Networks

/-- The unnormalized real cosine Fourier coefficient of the tree edge weight. -/
def coeff (t : ℝ) (j : ℕ) : ℝ :=
  ∫ x : ℝ in -Real.pi..Real.pi, |Real.cos (x / 2)| ^ t * Real.cos ((j : ℝ) * x)

private def coeffIntegrand (t : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  |Real.cos (x / 2)| ^ t * Real.cos ((j : ℝ) * x)

private theorem continuous_halfCos :
    Continuous (fun x : ℝ => Real.cos (x / 2)) :=
  Real.continuous_cos.comp (continuous_id.div_const (2 : ℝ))

private theorem coeffIntegrand_intervalIntegrable {t : ℝ} (ht : 0 < t) (j : ℕ) :
    IntervalIntegrable (coeffIntegrand t j) MeasureTheory.volume (-Real.pi) Real.pi := by
  have hw : Continuous (fun x : ℝ => |Real.cos (x / 2)| ^ t) :=
    (Real.continuous_rpow_const ht.le).comp (continuous_abs.comp continuous_halfCos)
  have hc : Continuous (coeffIntegrand t j) :=
    hw.mul (Real.continuous_cos.comp (continuous_const_mul (j : ℝ)))
  exact hc.intervalIntegrable _ _

/-- Scaling the primitive by `-4` gives the coefficient difference as its derivative. -/
private def coeffPrimitive (t : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  -4 * (Real.cos (x / 2) ^ (t + 1) * Real.sin (((j : ℝ) + 1 / 2) * x))

private theorem continuous_coeffPrimitive {t : ℝ} (ht : 0 < t) (j : ℕ) :
    Continuous (coeffPrimitive t j) := by
  have hp : Continuous (fun x : ℝ => Real.cos (x / 2) ^ (t + 1)) :=
    (Real.continuous_rpow_const (add_nonneg ht.le zero_le_one)).comp continuous_halfCos
  have hs : Continuous (fun x : ℝ => Real.sin (((j : ℝ) + 1 / 2) * x)) :=
    Real.continuous_sin.comp (continuous_const_mul ((j : ℝ) + 1 / 2))
  exact (hp.mul hs).const_mul (-4)

private theorem coeffPrimitive_boundary {t : ℝ} (ht : 0 < t) (j : ℕ) :
    coeffPrimitive t j Real.pi - coeffPrimitive t j (-Real.pi) = 0 := by
  have hp : t + 1 ≠ 0 := (add_pos ht zero_lt_one).ne'
  simp only [coeffPrimitive, neg_div, Real.cos_neg, Real.cos_pi_div_two,
    Real.zero_rpow hp, zero_mul, mul_zero, sub_zero]

private theorem halfCos_pos {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < Real.cos (x / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem hasDerivAt_coeffPrimitive (t : ℝ) (j : ℕ) (x : ℝ)
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) :
    HasDerivAt (coeffPrimitive t j)
      ((t - 2 * (j : ℝ)) * coeffIntegrand t j x -
        (t + 2 * (j : ℝ) + 2) * coeffIntegrand t (j + 1) x) x := by
  have hc := halfCos_pos hx
  have hp := ((hasDerivAt_id' x).div_const 2).cos.rpow_const
    (p := t + 1) (Or.inl hc.ne')
  have hs := ((hasDerivAt_id' x).const_mul ((j : ℝ) + 1 / 2)).sin
  have h₀ : (j : ℝ) * x = ((j : ℝ) + 1 / 2) * x - x / 2 := by ring
  have h₁ : ((j : ℝ) + 1) * x = ((j : ℝ) + 1 / 2) * x + x / 2 := by ring
  refine ((hp.mul hs).const_mul (-4)).congr_deriv ?_
  simp only [coeffIntegrand, Nat.cast_add, Nat.cast_one, abs_of_pos hc,
    add_sub_cancel_right, Real.rpow_add_one hc.ne' t]
  rw [h₀, h₁, Real.cos_sub, Real.cos_add]
  ring

/-- The recurrence obtained by integrating the derivative of the half-angle primitive. -/
theorem coeff_recurrence {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (t - 2 * (j : ℝ)) * coeff t j =
      (t + 2 * (j : ℝ) + 2) * coeff t (j + 1) := by
  have h₀ := (coeffIntegrand_intervalIntegrable ht j).const_mul (t - 2 * (j : ℝ))
  have h₁ := (coeffIntegrand_intervalIntegrable ht (j + 1)).const_mul
    (t + 2 * (j : ℝ) + 2)
  have hab : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (continuous_coeffPrimitive ht j).continuousOn
    (hasDerivAt_coeffPrimitive t j) (h₀.sub h₁)
  rw [coeffPrimitive_boundary ht j, intervalIntegral.integral_sub h₀ h₁,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  exact sub_eq_zero.mp h

end Networks
