-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! ## The circle and the integrands of Lemma 7.1 -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real

namespace Networks

scoped instance anglePeriodPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Angles in radians, modulo a full turn. -/
abbrev Phase := AddCircle (2 * π)

/-- Uniform probability on the circle. -/
abbrev uniformPhase : Measure Phase := AddCircle.haarAddCircle

/-- The joint law of independent uniform angles. -/
abbrev torus (V : Type) [Fintype V] : Measure (V → Phase) :=
  Measure.pi fun _ => uniformPhase

/-- Taking the norm makes the half-angle formula well defined on the circle. -/
def halfCos (x : Phase) : ℝ := ‖AddCircle.fourier 1 x + 1‖ / 2

@[fun_prop]
theorem continuous_halfCos : Continuous halfCos :=
  ((AddCircle.fourier 1).continuous.add continuous_const).norm.div_const _

theorem halfCos_nonneg (x : Phase) : 0 ≤ halfCos x := by
  unfold halfCos
  positivity

theorem halfCos_le_one (x : Phase) : halfCos x ≤ 1 := by
  unfold halfCos
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (norm_add_le _ _).trans
  rw [AddCircle.fourier_one, Circle.norm_coe, norm_one]
  norm_num

theorem halfCos_coe (x : ℝ) : halfCos (x : Phase) = |Real.cos (x / 2)| := by
  have hx : AddCircle.fourier 1 (x : Phase) = Complex.exp (x * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have he : Complex.exp (x * Complex.I) + 1 =
      Complex.exp ((x : ℂ) / 2 * Complex.I) * ((Real.cos (x / 2) : ℂ) * 2) := by
    rw [Complex.ofReal_cos, Complex.cos, Complex.ofReal_div, Complex.ofReal_ofNat,
      div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0), mul_add,
      ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    rw [Complex.exp_zero, add_comm]
  rw [halfCos, hx, he, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp]
  simp

@[simp] theorem halfCos_zero : halfCos 0 = 1 := by
  simpa using halfCos_coe 0

theorem norm_phase_add (x y : Phase) :
    ‖AddCircle.fourier 1 x + AddCircle.fourier 1 y‖ = 2 * halfCos (x - y) := by
  have h : AddCircle.fourier 1 x + AddCircle.fourier 1 y =
      (AddCircle.fourier 1 (x - y) + 1) * AddCircle.fourier 1 y := by
    rw [add_mul, one_mul, AddCircle.fourier_one, AddCircle.fourier_one,
      AddCircle.fourier_one, ← Circle.coe_mul, ← AddCircle.toCircle_add, sub_add_cancel]
  rw [h, norm_mul, halfCos, AddCircle.fourier_one (x := y), Circle.norm_coe]
  ring

/-- The constant denoted by p_t in §7. -/
def p (t : ℝ) : ℝ := ∫ x, halfCos x ^ t ∂uniformPhase

theorem p_eq_interval (t : ℝ) :
    p t = (∫ x in -π..π, |Real.cos (x / 2)| ^ t) / (2 * π) := by
  rw [p, AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-π),
    show -π + 2 * π = π by ring, smul_eq_mul, div_eq_inv_mul]
  simp_rw [halfCos_coe]

theorem p_pos {t : ℝ} (ht : 0 < t) : 0 < p t := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) (continuous_halfCos.rpow_const fun _ => Or.inr ht.le)
    (HasCompactSupport.of_compactSpace _) (fun x => Real.rpow_nonneg (halfCos_nonneg x) _) ?_
  simp

namespace Net

variable {V E : Type} (G : Net V E)

/-- Signed angle difference at each edge in the given edge list. -/
def differences (T : Finset E) : (V → Phase) →+ (T → Phase) where
  toFun x e := x (G.left e) - x (G.right e)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp only [Pi.add_apply]; abel

@[fun_prop]
theorem continuous_differences (T : Finset E) : Continuous (G.differences T) :=
  continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _)

/-- The product C_J of the edge factors. -/
def C (J : Finset E) (x : V → Phase) : ℝ :=
  ∏ e ∈ J, halfCos (x (G.left e) - x (G.right e))

@[fun_prop]
theorem continuous_C (J : Finset E) : Continuous (G.C J) := by
  unfold C
  fun_prop

theorem C_nonneg (J : Finset E) (x : V → Phase) : 0 ≤ G.C J x :=
  prod_nonneg fun _ _ => halfCos_nonneg _

theorem C_le_one (J : Finset E) (x : V → Phase) : G.C J x ≤ 1 :=
  prod_le_one₀ (fun _ _ => halfCos_nonneg _) (fun _ _ => halfCos_le_one _)

end Net

section Root

variable {V : Type} [DecidableEq V] (r : V)

/-- Set the root angle to zero and retain the other angles. -/
def pin (y : {v // v ≠ r} → Phase) (v : V) : Phase :=
  if h : v ≠ r then y ⟨v, h⟩ else 0

@[fun_prop]
theorem continuous_pin : Continuous (pin r) := by
  apply continuous_pi
  intro v
  by_cases h : v ≠ r
  · simp only [pin, dite_eq_left h]
    exact continuous_apply _
  · simp only [pin, dite_eq_right h]
    exact continuous_const

/-- Take the nonroot coordinates relative to the root. -/
def relativeAngles : (V → Phase) →+ ({v // v ≠ r} → Phase) where
  toFun x v := x v - x r
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp only [Pi.add_apply]; abel

theorem pin_relativeAngles (x : V → Phase) :
    pin r (relativeAngles r x) = fun v => x v - x r := by
  funext v
  by_cases hv : v = r <;> simp [pin, relativeAngles, hv]

variable [Fintype V]

/-- Subtraction of the root preserves the joint product-uniform law on nonroots. -/
theorem relativeAngles_preserving :
    MeasurePreserving (relativeAngles r) (torus V) (torus {v // v ≠ r}) := by
  apply AddMonoidHom.measurePreserving
  · exact continuous_pi fun _ => (continuous_apply _).sub (continuous_apply _)
  · intro y
    refine ⟨pin r y, ?_⟩
    ext v
    simp [relativeAngles, pin, v.property]
  · simp

/-- Equivalence with integrating over exactly n - 1 independent angles. -/
theorem integral_relativeAngles {f : (V → Phase) → ℝ} (hf : Measurable f) :
    (∫ x, f (fun v => x v - x r) ∂torus V) =
      ∫ y, f (pin r y) ∂torus {v // v ≠ r} := by
  rw [← (relativeAngles_preserving r).map_eq,
    integral_map (f := fun y => f (pin r y)) (relativeAngles_preserving r).measurable.aemeasurable
      (hf.comp (continuous_pin r).measurable).aestronglyMeasurable]
  simp only [pin_relativeAngles]

end Root

theorem Net.C_translate {V E : Type} (G : Net V E) (J : Finset E) (x : V → Phase)
    (a : Phase) : G.C J (fun v => x v - a) = G.C J x := by
  simp only [Net.C, sub_sub_sub_cancel_right]

theorem Net.integral_C_root {V E : Type} [Fintype V] [DecidableEq V]
    (G : Net V E) (J : Finset E) (r : V) :
    (∫ x, G.C J x ∂torus V) = ∫ y, G.C J (pin r y) ∂torus {v // v ≠ r} := by
  rw [← integral_relativeAngles r (G.continuous_C J).measurable]
  simp only [Net.C_translate]

end Networks
