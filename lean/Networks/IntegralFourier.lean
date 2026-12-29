-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.IntegralAngles

/-! ## Fourier extraction of orientation counts on the full torus -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real

namespace Networks

open scoped ComplexConjugate

variable {V E : Type} [Fintype V]

/-- The product character of a vector of natural frequencies. -/
def phaseChar (c : V → ℕ) (x : V → Phase) : ℂ :=
  ∏ v, AddCircle.fourier (c v) (x v)

@[fun_prop]
theorem continuous_phaseChar (c : V → ℕ) : Continuous (phaseChar c) := by
  unfold phaseChar
  fun_prop

theorem norm_phaseChar (c : V → ℕ) (x : V → Phase) : ‖phaseChar c x‖ = 1 := by
  simp [phaseChar, norm_prod, Circle.norm_coe]

theorem phaseChar_orthogonal [DecidableEq V] (a c : V → ℕ) :
    (∫ x, phaseChar a x * conj (phaseChar c x) ∂torus V) =
      if a = c then (1 : ℂ) else 0 := by
  simp only [phaseChar, map_prod, ← Finset.prod_mul_distrib, ← AddCircle.fourier_sub]
  rw [integral_fintype_prod_eq_prod (E := fun _ : V => Phase)
    (fun v y => AddCircle.fourier ((a v : ℤ) - c v) y)]
  by_cases h : a = c
  · subst a
    simp
  · rw [ite_eq_right h]
    obtain ⟨v, hv⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (mem_univ v)
    have hn : (a v : ℤ) - c v ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hv)
    exact integral_eq_zero_of_add_right_eq_neg (μ := uniformPhase)
      (AddCircle.fourier_add_half_inv_index hn Real.two_pi_pos)

private theorem fourier_nat (k : ℕ) (x : Phase) :
    AddCircle.fourier k x = AddCircle.fourier 1 x ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, AddCircle.fourier_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, AddCircle.fourier_add, ih, pow_succ]

namespace Net

variable [DecidableEq V] [Fintype E] (G : Net V E)

theorem phaseChar_indeg (o : E → Bool) (x : V → Phase) :
    phaseChar (G.indeg o) x = ∏ e, AddCircle.fourier 1 (x (G.head o e)) := by
  rw [← Finset.prod_fiberwise' univ (G.head o) (fun v => AddCircle.fourier 1 (x v))]
  simp only [phaseChar, indeg, prod_const, fourier_nat]

variable [DecidableEq E]

/-- Expanding each edge sum selects a head on every labelled edge. -/
theorem orientation_characteristic (x : V → Phase) :
    ∑ o : E → Bool, phaseChar (G.indeg o) x =
      ∏ e, (AddCircle.fourier 1 (x (G.left e)) + AddCircle.fourier 1 (x (G.right e))) := by
  let f : E → Bool → ℂ := fun e b => AddCircle.fourier 1 (x (if b then G.left e else G.right e))
  simp only [phaseChar_indeg, head]
  change (∑ o : E → Bool, ∏ e, f e (o e)) = _
  rw [← Fintype.prod_sum (κ := fun _ : E => Bool) f]
  simp [f]

/-- The exact Fourier coefficient, before taking absolute values. With all
angles integrated, no condition on the total of c is needed. -/
theorem count_eq_integral (c : V → ℕ) :
    (G.count c : ℂ) = ∫ x, (∏ e, (AddCircle.fourier 1 (x (G.left e)) +
      AddCircle.fourier 1 (x (G.right e)))) * conj (phaseChar c x) ∂torus V := by
  simp only [← G.orientation_characteristic, sum_mul]
  rw [integral_finsetSum]
  · simp only [phaseChar_orthogonal, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, count]
  · intro o _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

/-- First inequality of Lemma 7.1. -/
theorem count_div_pow_le_integral (c : V → ℕ) :
    (G.count c : ℝ) / 2 ^ Fintype.card E ≤ ∫ x, G.C univ x ∂torus V := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ Fintype.card E)).mpr
  rw [mul_comm, ← integral_const_mul, ← Complex.norm_natCast, G.count_eq_integral]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul, RCLike.norm_conj, norm_phaseChar, mul_one, norm_prod, norm_phase_add,
    prod_mul_distrib, prod_const, card_univ, C]
  exact le_rfl

end Net
end Networks
