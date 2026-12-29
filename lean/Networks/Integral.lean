-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.IntegralFourier
public import Networks.IntegralLaw
public import Networks.IntegralRoot
public import Networks.IntegralHolder

/-! ## Section 7, Lemma 7.1

The full-torus statement makes Fourier extraction independent of any
assumption on the total demand. The rooted statements integrate over
the nonroot coordinates, with the root set to zero as in the paper.
The weights in the weighted inequality are the witnesses of `Net.Packing`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real

namespace Networks

namespace Net

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {t : ℝ} {G : Net V E} {w : Finset E → ℝ}

omit [Fintype E] [DecidableEq E] in
/-- The tree factor inside Hölder's bound, with its common mass extracted. -/
theorem Tree.integral_C_rpow_mul {T : Finset E} (hT : G.Tree T) (ht : 0 < t)
    (Z : (V → Phase) → ℝ) :
    (∫ x, G.C T x ^ t * Z x ∂torus V) =
      p t ^ (Fintype.card V - 1) * G.treeExpectation T t Z := by
  rw [G.treeExpectation_eq T ht Z, ← hT.2, Nat.add_sub_cancel,
    mul_div_cancel₀ _ (pow_ne_zero _ (p_pos ht).ne')]

/-- Weighted inequality in Lemma 7.1. Integrability suffices in place of
the measurable boundedness hypothesis. -/
theorem integral_C_mul_le_of_integrable (ht : 0 < t)
    (hw : ∀ T, 0 ≤ w T) (hTree : ∀ T, w T ≠ 0 → G.Tree T)
    (hsum : ∑ T, w T = t)
    (hload : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1)
    {Z : (V → Phase) → ℝ} (hZ : ∀ x, 0 ≤ Z x) (hZi : Integrable Z (torus V)) :
    (∫ x, G.C univ x * Z x ∂torus V) ≤ p t ^ (Fintype.card V - 1) *
      ∏ T : Finset E with 0 < w T, G.treeExpectation T t Z ^ (w T / t) := by
  let s := univ.filter (fun T : Finset E => 0 < w T)
  have hpos (T : Finset E) (hT : T ∈ s) : 0 < w T := (mem_filter.mp hT).2
  have hs : ∑ T ∈ s, w T = t := by
    refine (sum_subset (subset_univ s) ?_).trans hsum
    intro T _ h
    exact (hw T).eq_or_lt.resolve_right (fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)) |>.symm
  have hq : ∑ T ∈ s, w T / t = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, hs, mul_inv_cancel₀ ht.ne']
  have hsload (e : E) : (∑ T ∈ s with e ∈ T, w T) ≤ 1 := by
    apply le_trans _ (hload e)
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (subset_univ s)) (fun T _ _ => hw T)
  apply (G.integral_C_mul_le_prod ht (fun T _ => hw T) hq hsload hZ hZi).trans_eq
  let A := p t ^ (Fintype.card V - 1)
  have hA : 0 ≤ A := pow_nonneg (p_pos ht).le _
  calc
    _ = ∏ T ∈ s, (A ^ (w T / t) * G.treeExpectation T t Z ^ (w T / t)) := by
      apply prod_congr rfl
      intro T hT
      have h := hTree T (hpos T hT).ne'
      have hn : 0 ≤ G.treeExpectation T t Z := integral_nonneg hZ
      rw [h.integral_C_rpow_mul ht Z, Real.mul_rpow hA hn]
    _ = _ := by
      rw [prod_mul_distrib, ← Real.rpow_sum_of_nonneg hA
        (fun T _ => div_nonneg (hw T) ht.le), hq, Real.rpow_one]

/-- Weighted version for nonnegative bounded measurable Z, as printed. -/
theorem integral_C_mul_le (ht : 0 < t)
    (hw : ∀ T, 0 ≤ w T) (hTree : ∀ T, w T ≠ 0 → G.Tree T)
    (hsum : ∑ T, w T = t)
    (hload : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1)
    {Z : (V → Phase) → ℝ} (hZ : ∀ x, 0 ≤ Z x) (hZb : ∃ M, ∀ x, Z x ≤ M)
    (hZm : Measurable Z) :
    (∫ x, G.C univ x * Z x ∂torus V) ≤ p t ^ (Fintype.card V - 1) *
      ∏ T : Finset E with 0 < w T, G.treeExpectation T t Z ^ (w T / t) := by
  obtain ⟨M, hM⟩ := hZb
  refine integral_C_mul_le_of_integrable ht hw hTree hsum hload hZ
    (Integrable.of_bound hZm.aestronglyMeasurable M ?_)
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hZ x)]
    exact hM x

variable [DecidableEq V]

/-- Specialize to the constant test function. -/
theorem integral_C_le (ht : 0 < t) (hp : G.Packing t) :
    (∫ x, G.C univ x ∂torus V) ≤ p t ^ (Fintype.card V - 1) := by
  obtain ⟨w, hw, hTree, hsum, hload⟩ := hp
  have h := integral_C_mul_le_of_integrable ht hw hTree hsum hload (Z := fun _ => 1)
    (fun _ => zero_le_one) (integrable_const _)
  have hone : (∏ T : Finset E with 0 < w T,
      G.treeExpectation T t (fun _ => 1) ^ (w T / t)) = 1 := by
    apply prod_eq_one
    intro T hT
    rw [(hTree T (mem_filter.mp hT).2.ne').treeExpectation_one ht, Real.one_rpow]
  simpa only [hone, mul_one] using h

/-- Lemma 7.1 on all angles. No validity hypothesis beyond the packing
itself is required, even for demands with the wrong total. -/
theorem count_integral_bounds (ht : 0 < t) (hp : G.Packing t) (c : V → ℕ) :
    (G.count c : ℝ) / 2 ^ Fintype.card E ≤ (∫ x, G.C univ x ∂torus V) ∧
      (∫ x, G.C univ x ∂torus V) ≤ p t ^ (Fintype.card V - 1) :=
  ⟨G.count_div_pow_le_integral c, integral_C_le ht hp⟩

theorem count_div_pow_le_of_packing (ht : 0 < t) (hp : G.Packing t) (c : V → ℕ) :
    (G.count c : ℝ) / 2 ^ Fintype.card E ≤ p t ^ (Fintype.card V - 1) :=
  (G.count_div_pow_le_integral c).trans (integral_C_le ht hp)

/-- Lemma 7.1 on the nonroot torus, with the root angle fixed at zero. -/
theorem count_integral_bounds_root (r : V) (ht : 0 < t) (hp : G.Packing t) (c : V → ℕ) :
    (G.count c : ℝ) / 2 ^ Fintype.card E ≤
      (∫ y, G.C univ (pin r y) ∂torus {v // v ≠ r}) ∧
    (∫ y, G.C univ (pin r y) ∂torus {v // v ≠ r}) ≤ p t ^ (Fintype.card V - 1) := by
  rw [← G.integral_C_root univ r]
  exact count_integral_bounds ht hp c

/-- Weighted Lemma 7.1 on the nonroot torus. The expectations on the right
are under the product difference law of `Tree.differences_rootedTreeLaw`. -/
theorem integral_C_mul_le_root (r : V) (ht : 0 < t)
    (hw : ∀ T, 0 ≤ w T) (hTree : ∀ T, w T ≠ 0 → G.Tree T)
    (hsum : ∑ T, w T = t)
    (hload : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1)
    {Z : ({v // v ≠ r} → Phase) → ℝ} (hZ : ∀ y, 0 ≤ Z y) (hZb : ∃ M, ∀ y, Z y ≤ M)
    (hZm : Measurable Z) :
    (∫ y, G.C univ (pin r y) * Z y ∂torus {v // v ≠ r}) ≤ p t ^ (Fintype.card V - 1) *
      ∏ T : Finset E with 0 < w T, (∫ y, Z y ∂G.rootedTreeLaw r T t) ^ (w T / t) := by
  obtain ⟨M, hM⟩ := hZb
  have h := integral_C_mul_le ht hw hTree hsum hload
    (Z := fun x => Z (relativeAngles r x)) (fun _ => hZ _) ⟨M, fun _ => hM _⟩
    (hZm.comp (relativeAngles_preserving r).measurable)
  rw [G.integral_C_mul_root r univ hZm]
  simpa only [treeExpectation_relativeAngles G r _ _ hZm] using h

end Net
end Networks
