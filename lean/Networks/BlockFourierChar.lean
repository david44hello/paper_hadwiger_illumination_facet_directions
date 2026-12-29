-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.IntegralLaw

/-! ## Integer characters under the tree law in Sections 7 and 8 -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real ComplexConjugate

namespace Networks

/-- The unnormalized cosine coefficients of the tree edge density. -/
def blockCosCoeff (t : ℝ) (j : ℕ) : ℝ :=
  ∫ x : ℝ in -π..π, |Real.cos (x / 2)| ^ t * Real.cos (j * x)

/-- The one-variable recurrence used in Theorem 7.2. -/
def BlockCosRecurrence (t : ℝ) : Prop :=
  ∀ j : ℕ, (t - 2 * j) * blockCosCoeff t j =
    (t + 2 * j + 2) * blockCosCoeff t (j + 1)

variable {t : ℝ}

private theorem fourier_neg_phase (j : ℤ) (a : Phase) :
    AddCircle.fourier j (-a) = conj (AddCircle.fourier j a) := by
  rw [AddCircle.fourier_apply, smul_neg, AddCircle.fourier_neg']

private theorem halfCos_neg_phase (a : Phase) : halfCos (-a) = halfCos a := by
  rw [halfCos, fourier_neg_phase, ← map_one (conj : ℂ →+* ℂ), ← map_add,
    RCLike.norm_conj, halfCos]

private theorem phaseLaw_fourier_real (ht : 0 < t) (j : ℤ) :
    conj (∫ a, AddCircle.fourier j a ∂phaseLaw t) =
      ∫ a, AddCircle.fourier j a ∂phaseLaw t := by
  rw [phaseLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_phaseDensity ht).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_conj]
  simp only [ENNReal.toReal_ofReal (phaseDensity_nonneg ht _), Complex.real_smul,
    map_mul, Complex.conj_ofReal]
  have h := integral_neg_eq_self
    (fun a : Phase => (phaseDensity t a : ℂ) * AddCircle.fourier j a) uniformPhase
  simpa only [phaseDensity, halfCos_neg_phase, fourier_neg_phase] using h

private theorem fourier_coe_re (j : ℕ) (x : ℝ) :
    (AddCircle.fourier (j : ℤ) (x : Phase)).re = Real.cos (j * x) := by
  have h : AddCircle.fourier (j : ℤ) (x : Phase) =
      Complex.exp (((j * x : ℝ) : ℂ) * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  rw [h, Complex.exp_ofReal_mul_I_re]

private theorem phaseLaw_fourier_re (ht : 0 < t) (j : ℕ) :
    (∫ a, AddCircle.fourier (j : ℤ) a ∂phaseLaw t).re =
      blockCosCoeff t j / (2 * π) / p t := by
  have := phaseLaw_probability ht
  have hi := (AddCircle.fourier (T := 2 * π) (j : ℤ)).continuous.integrable_of_hasCompactSupport
    (μ := phaseLaw t) (HasCompactSupport.of_compactSpace _)
  refine (integral_re hi).symm.trans ?_
  change (∫ a, (AddCircle.fourier (j : ℤ) a).re ∂phaseLaw t) = _
  rw [phaseLaw, integral_withDensity_eq_integral_toReal_smul
    (continuous_phaseDensity ht).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (phaseDensity_nonneg ht _), smul_eq_mul]
  simp only [phaseDensity, div_mul_eq_mul_div, integral_div]
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.intervalIntegral_preimage _ (-π),
    show -π + 2 * π = π by ring, smul_eq_mul, ← div_eq_inv_mul]
  simp only [halfCos_coe, fourier_coe_re, blockCosCoeff]

private theorem bound_cos_recurrence (ht : 0 < t) (c : ℕ → ℝ) (hc : c 0 = 1)
    (hr : ∀ j : ℕ, (t - 2 * j) * c j = (t + 2 * j + 2) * c (j + 1)) (n : ℕ) :
    |c (n + 1)| ≤ t / (t + 2) := by
  induction n with
  | zero =>
    have he : c 1 = t / (t + 2) := by
      apply (eq_div_iff (by positivity : t + 2 ≠ 0)).mpr
      simpa [hc, mul_comm] using (hr 0).symm
    rw [zero_add, he, abs_of_pos (by positivity)]
  | succ n ih =>
    let j := n + 1
    have hj : 0 ≤ (j : ℝ) := by positivity
    have hpos : 0 < t + 2 * j + 2 := by positivity
    have he := congrArg abs (hr j)
    rw [abs_mul, abs_mul, abs_of_pos hpos] at he
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [← he]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) ih (abs_nonneg _) hpos.le

private theorem phaseLaw_fourier_succ (ht : 0 < t) (hr : BlockCosRecurrence t) (n : ℕ) :
    ‖∫ a, AddCircle.fourier ((n + 1 : ℕ) : ℤ) a ∂phaseLaw t‖ ≤ t / (t + 2) := by
  have := phaseLaw_probability ht
  rw [← Complex.conj_eq_iff_re.mp (phaseLaw_fourier_real ht _), Complex.norm_real,
    Real.norm_eq_abs]
  apply bound_cos_recurrence ht
    (fun j => (∫ a, AddCircle.fourier (j : ℤ) a ∂phaseLaw t).re) _ _ n
  · simp only [Nat.cast_zero, AddCircle.fourier_zero, integral_const, probReal_univ,
      one_smul, Complex.one_re]
  · intro j
    simp only [phaseLaw_fourier_re ht, ← mul_div_assoc, hr j]

/-- Nonzero Fourier frequencies of a single normalized tree edge. -/
theorem norm_phaseLaw_fourier_le (ht : 0 < t) (hr : BlockCosRecurrence t)
    {j : ℤ} (hj : j ≠ 0) :
    ‖∫ a, AddCircle.fourier j a ∂phaseLaw t‖ ≤ t / (t + 2) := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => exact (hj rfl).elim
    | succ n => exact phaseLaw_fourier_succ ht hr n
  | negSucc n =>
    change ‖∫ a, AddCircle.fourier (-((n + 1 : ℕ) : ℤ)) a ∂phaseLaw t‖ ≤ _
    simp only [AddCircle.fourier_neg, integral_conj, RCLike.norm_conj]
    exact phaseLaw_fourier_succ ht hr n

private theorem fourier_sum_phase {α : Type} (s : Finset α) (w : α → ℤ) (a : Phase) :
    AddCircle.fourier (∑ e ∈ s, w e) a = ∏ e ∈ s, AddCircle.fourier (w e) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, prod_empty, AddCircle.fourier_zero]
  | @insert e s he ih => rw [sum_insert he, prod_insert he, AddCircle.fourier_add, ih]

private theorem fourier_sub_phase (j : ℤ) (a b : Phase) :
    AddCircle.fourier j (a - b) =
      AddCircle.fourier j a * conj (AddCircle.fourier j b) := by
  rw [sub_eq_add_neg, ← fourier_neg_phase, AddCircle.fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul]
  rfl

variable {V E : Type} [Fintype V] [DecidableEq V]

private theorem fourier_single_vertex (j : ℤ) (u : V) (x : V → Phase) :
    (∏ v, AddCircle.fourier (if u = v then j else 0) (x v)) = AddCircle.fourier j (x u) := by
  rw [prod_eq_single_of_mem u (mem_univ _)]
  · rw [ite_eq_left rfl]
  · intro v _ hv
    rw [ite_eq_right (Ne.symm hv), AddCircle.fourier_zero]

namespace Net

variable {G : Net V E} {T : Finset E}

/-- Move integer frequencies from vertices onto edges, given their divergence. -/
theorem prod_fourier_of_divergence (w : T → ℤ) (d : V → ℤ)
    (hw : ∀ v, (∑ e : T, ((if G.left e.val = v then w e else 0) -
      (if G.right e.val = v then w e else 0))) = d v) (x : V → Phase) :
    (∏ v, AddCircle.fourier (d v) (x v)) =
      ∏ e : T, AddCircle.fourier (w e) (G.differences T x e) := by
  simp_rw [← hw, fourier_sum_phase]
  rw [prod_comm]
  apply prod_congr rfl
  intro e _
  simp only [AddCircle.fourier_sub, prod_mul_distrib, ← map_prod, fourier_single_vertex]
  exact (fourier_sub_phase _ _ _).symm

/-- The §8 character bound. Each odd edge frequency supplies one factor ρ.
The integral is the complex version of the real-valued `treeExpectation`. -/
theorem Tree.norm_integral_fourier_le (hT : G.Tree T) (ht : 0 < t)
    (hr : BlockCosRecurrence t) (w : T → ℤ) (d : V → ℤ)
    (hw : ∀ v, (∑ e : T, ((if G.left e.val = v then w e else 0) -
      (if G.right e.val = v then w e else 0))) = d v) :
    ‖∫ x, ∏ v, AddCircle.fourier (d v) (x v) ∂G.treeLaw T t‖ ≤
      (t / (t + 2)) ^ (univ.filter fun e : T => Odd (w e)).card := by
  have := phaseLaw_probability ht
  let f : (T → Phase) → ℂ := fun y => ∏ e, AddCircle.fourier (w e) (y e)
  have hf : Continuous f := by unfold f; fun_prop
  have h := hT.differences_treeLaw ht
  have he : (∫ x, ∏ v, AddCircle.fourier (d v) (x v) ∂G.treeLaw T t) =
      ∏ e : T, ∫ a, AddCircle.fourier (w e) a ∂phaseLaw t := by
    calc
      _ = ∫ y, f y ∂(G.treeLaw T t).map (G.differences T) := by
        rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
        simp only [f, prod_fourier_of_divergence w d hw]
      _ = _ := by
        rw [h.map_eq]
        exact integral_fintype_prod_eq_prod (E := fun _ : T => Phase)
          (fun e a => AddCircle.fourier (w e) a)
  rw [he, norm_prod, ← prod_const, prod_filter]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro e _
  split_ifs with ho
  · apply norm_phaseLaw_fourier_le ht hr
    obtain ⟨k, hk⟩ := ho
    omega
  · apply (norm_integral_le_integral_norm _).trans
    simp [Circle.norm_coe]

end Net
end Networks
