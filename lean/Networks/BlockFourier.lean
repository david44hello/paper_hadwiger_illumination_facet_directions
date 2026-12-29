-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Integral
public import Networks.BlockFourierChar
public import Networks.BlockFourierPairs

/-! ## Section 7, Theorem 7.2, analytic estimate for disjoint terminal blocks

`Net.sum_count_rounded_le_of_packing` takes the one-dimensional cosine recurrence
and the existence of integral flows on trees as its two inputs. The character
bound for Section 8 is `Net.Tree.norm_integral_fourier_le`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped Real ComplexConjugate

namespace Networks

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {G : Net V E} {T : Finset E} {B : ι → Finset V} {t : ℝ}

namespace Net

/-- Fourier extraction for a whole family of demands. The characters are
summed before the triangle inequality is applied. -/
theorem sum_count_div_pow_le_integral [Fintype E] [DecidableEq E]
    {α : Type} [Fintype α] (G : Net V E) (c : α → V → ℕ) :
    (∑ a, (G.count (c a) : ℝ)) / 2 ^ Fintype.card E ≤
      ∫ x, G.C univ x * ‖∑ a, phaseChar (c a) x‖ ∂torus V := by
  let P := fun x : V → Phase => ∏ e, (AddCircle.fourier 1 (x (G.left e)) +
    AddCircle.fourier 1 (x (G.right e)))
  have hc : (∑ a, (G.count (c a) : ℂ)) =
      ∫ x, P x * conj (∑ a, phaseChar (c a) x) ∂torus V := by
    simp only [map_sum, Finset.mul_sum]
    rw [integral_finsetSum]
    · simp only [P, G.count_eq_integral]
    · intro a _
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      unfold P
      fun_prop
  have hn : (∑ a, (G.count (c a) : ℝ)) = ‖∑ a, (G.count (c a) : ℂ)‖ := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, Complex.norm_natCast]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ Fintype.card E)).mpr
  rw [mul_comm, ← integral_const_mul, hn, hc]
  apply (norm_integral_le_integral_norm _).trans
  simp only [P, norm_mul, RCLike.norm_conj, norm_prod, norm_phase_add,
    prod_mul_distrib, prod_const, card_univ, C, mul_assoc]
  exact le_rfl

end Net

namespace BlockFourier

/-- Sum of all phases of the rounded demands. -/
def Z (B : ι → Finset V) (b : V → ℝ) (x : V → Phase) : ℂ :=
  ∑ f : ∀ i, ↥(B i), phaseChar (rounded b (picked B f)) x

@[fun_prop]
theorem continuous_Z (B : ι → Finset V) (b : V → ℝ) : Continuous (Z B b) := by
  unfold Z
  fun_prop

omit [DecidableEq ι] in
theorem norm_integral_pair_le (hT : G.Tree T) (ht : 0 < t) (hr : BlockCosRecurrence t)
    (hflow : G.BlockTreeFlows) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (b : V → ℝ) (f g : ∀ i, ↥(B i)) :
    ‖∫ x, phaseChar (rounded b (picked B f)) x * conj (phaseChar (rounded b (picked B g)) x)
      ∂G.treeLaw T t‖ ≤ (t / (t + 2)) ^ (univ.filter fun i => f i ≠ g i).card := by
  obtain ⟨w, hw⟩ := hflow T hT (freq B f g b) (sum_freq f g hB b)
  have hcard := (twice_card_disagree_le f g hB b).trans (Net.card_odd_divergence_le w _ hw)
  have hle : (univ.filter fun i => f i ≠ g i).card ≤
      (univ.filter fun e : T => Odd (w e)).card := by omega
  simp only [phaseChar, map_prod, ← prod_mul_distrib, ← AddCircle.fourier_sub]
  exact (hT.norm_integral_fourier_le ht hr w _ hw).trans
    (pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith)) hle)

omit [DecidableEq V] in
private theorem integral_sq_expand {α : Type} [Fintype α] (c : α → V → ℕ)
    (μ : Measure (V → Phase)) [IsFiniteMeasure μ] :
    ((∫ x, ‖∑ a, phaseChar (c a) x‖ ^ 2 ∂μ : ℝ) : ℂ) =
      ∑ a, ∑ b, ∫ x, phaseChar (c a) x * conj (phaseChar (c b) x) ∂μ := by
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro a _
    rw [integral_finsetSum]
    intro b _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  · intro a _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop

/-- Bound the second moment by summing over ordered pairs of transversals. -/
theorem second_moment_le (hT : G.Tree T) (ht : 0 < t) (hr : BlockCosRecurrence t)
    (hflow : G.BlockTreeFlows) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (b : V → ℝ) :
    G.treeExpectation T t (fun x => ‖Z B b x‖ ^ 2) ≤
      ∏ i, ((B i).card + t / (t + 2) * (B i).card * ((B i).card - 1 : ℝ)) := by
  have := hT.treeLaw_probability ht
  have hn : 0 ≤ G.treeExpectation T t (fun x => ‖Z B b x‖ ^ 2) :=
    integral_nonneg fun _ => sq_nonneg _
  rw [← abs_of_nonneg hn, ← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [Net.treeExpectation, Z]
  rw [integral_sq_expand
      (fun f : ∀ i, ↥(B i) => rounded b (picked B f)), ← sum_pairs]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro f _
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun g _ => norm_integral_pair_le hT ht hr hflow hB b f g

omit [DecidableEq V] in
private theorem sq_integral_le (μ : Measure (V → Phase)) [IsProbabilityMeasure μ]
    {F : (V → Phase) → ℝ} (hF : Continuous F) :
    (∫ x, F x ∂μ) ^ 2 ≤ ∫ x, F x ^ 2 ∂μ := by
  let m := ∫ x, F x ∂μ
  have hi := hF.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun x => F x ^ 2) μ := (hF.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, 2 * m * F x - m ^ 2 ∂μ := by
      rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      change m ^ 2 = 2 * m * m - m ^ 2
      ring
    _ ≤ _ := integral_mono ((hi.const_mul _).sub (integrable_const _)) hi'
      (fun x => by nlinarith [sq_nonneg (F x - m)])

theorem first_moment_le (hT : G.Tree T) (ht : 0 < t) (hr : BlockCosRecurrence t)
    (hflow : G.BlockTreeFlows) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hne : ∀ i, (B i).Nonempty) (b : V → ℝ) :
    G.treeExpectation T t (fun x => ‖Z B b x‖) ≤
      ∏ i, Real.sqrt ((B i).card + t / (t + 2) * (B i).card * ((B i).card - 1 : ℝ)) := by
  have := hT.treeLaw_probability ht
  have hn (i : ι) (_ : i ∈ univ) :
      0 ≤ (B i).card + t / (t + 2) * (B i).card * ((B i).card - 1 : ℝ) := by
    have h : (1 : ℝ) ≤ (B i).card := by
      exact_mod_cast (show 1 ≤ (B i).card from card_pos.mpr (hne i))
    have : 0 ≤ ((B i).card - 1 : ℝ) := sub_nonneg.mpr h
    positivity
  rw [← Real.sqrt_prod univ hn]
  apply Real.le_sqrt_of_sq_le
  exact (sq_integral_le _ (continuous_Z B b).norm).trans (second_moment_le hT ht hr hflow hB b)

end BlockFourier

namespace Net

variable [Fintype E] [DecidableEq E]

omit [DecidableEq V] in
/-- Specialize the weighted bound of Lemma 7.1 to a uniform estimate on trees. -/
theorem integral_C_mul_le_of_tree_bound (ht : 0 < t) (hp : G.Packing t)
    {F : (V → Phase) → ℝ} (hF : ∀ x, 0 ≤ F x) (hFi : Integrable F (torus V))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ T, G.Tree T → G.treeExpectation T t F ≤ M) :
    (∫ x, G.C univ x * F x ∂torus V) ≤ p t ^ (Fintype.card V - 1) * M := by
  obtain ⟨w, hw, hTree, hsum, hload⟩ := hp
  apply (integral_C_mul_le_of_integrable ht hw hTree hsum hload hF hFi).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (p_pos ht).le _)
  let s := univ.filter fun T : Finset E => 0 < w T
  have hs : ∑ T ∈ s, w T = t := by
    refine (sum_subset (subset_univ s) ?_).trans hsum
    intro T _ h
    exact le_antisymm (le_of_not_gt fun h' => h (mem_filter.mpr ⟨mem_univ _, h'⟩)) (hw T)
  have hq : ∑ T ∈ s, w T / t = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul, hs, mul_inv_cancel₀ ht.ne']
  have hn (T : Finset E) : 0 ≤ G.treeExpectation T t F := integral_nonneg hF
  calc
    _ ≤ ∏ T ∈ s, M ^ (w T / t) := by
      apply prod_le_prod₀ (fun T _ => Real.rpow_nonneg (hn T) _)
      intro T hT
      exact Real.rpow_le_rpow (hn T) (hbound T (hTree T (mem_filter.mp hT).2.ne'))
        (div_nonneg (hw T) ht.le)
    _ = M := by
      rw [← Real.rpow_sum_of_nonneg hM (fun T _ => div_nonneg (hw T) ht.le),
        hq, Real.rpow_one]

open BlockFourier

/-- Theorem 7.2, analytic step. Sum over one choice from each disjoint block. -/
theorem sum_count_rounded_le_of_packing (ht : 0 < t) (hp : G.Packing t)
    (hr : BlockCosRecurrence t) (hflow : G.BlockTreeFlows)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hne : ∀ i, (B i).Nonempty)
    (b : V → ℝ) :
    (∑ f : ∀ i, ↥(B i), (G.count (rounded b (univ.image fun i => (f i).val)) : ℝ)) /
      2 ^ Fintype.card E ≤ p t ^ (Fintype.card V - 1) *
        ∏ i, Real.sqrt (((B i).card : ℝ) + t / (t + 2) * (B i).card *
          ((B i).card - 1 : ℝ)) := by
  apply (G.sum_count_div_pow_le_integral
    (fun f : ∀ i, ↥(B i) => rounded b (picked B f))).trans
  exact integral_C_mul_le_of_tree_bound ht hp (F := fun x => ‖Z B b x‖)
    (fun _ => norm_nonneg _)
    ((continuous_Z B b).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (prod_nonneg fun _ _ => Real.sqrt_nonneg _)
    (fun _ hT => first_moment_le hT ht hr hflow hB hne b)

end Net
end Networks
