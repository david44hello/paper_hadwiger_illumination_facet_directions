-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Integral
public import Networks.BlockFourierChar
public import Networks.PhaseRec
public import Networks.Load
public import Networks.ParityInject
public import Networks.CosMoment
public import Networks.HalfMatch
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! ## Section 8, inequalities (4) and (5) for a second network on the same vertices -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
open scoped ComplexConjugate

namespace Networks
namespace Net

variable {V E I : Type}

namespace MatchIntegral

/-- A selected edge contributes a frequency of either sign. -/
private def freq (s : ZMod 2) (b : Bool) : ℤ :=
  if s = 0 then 0 else if b then 1 else -1

private theorem freq_cast (s : ZMod 2) (b : Bool) : (freq s b : ZMod 2) = s := by
  have hs : s ∈ ({0, 1} : Finset (ZMod 2)) := mem_univ s
  rw [mem_insert, mem_singleton] at hs
  rcases hs with rfl | rfl <;> cases b <;> simp [freq, ZMod.neg_eq_self_mod_two]

private theorem sum_freq (a : Phase) :
    (∑ s : ZMod 2, ∑ b : Bool, AddCircle.fourier (freq s b) a) =
      (halfCos a : ℂ) ^ 2 * (2 * 2) := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl,
    sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1)]
  simp only [Fintype.sum_bool, freq, ite_true, one_ne_zero, ite_false, Bool.false_eq_true,
    AddCircle.fourier_zero, AddCircle.fourier_neg]
  have h : AddCircle.fourier 1 a * conj (AddCircle.fourier 1 a) = 1 := by
    rw [← AddCircle.fourier_sub, sub_self, AddCircle.fourier_zero]
  rw [halfCos, Complex.ofReal_div, Complex.ofReal_ofNat, div_pow, ← Complex.mul_conj',
    map_add, map_one, add_mul, mul_add, h]
  ring

variable [DecidableEq V] [Fintype I]

private def divergence (M : Net V I) (z : I → ℤ) (v : V) : ℤ :=
  ∑ i, ((if M.left i = v then z i else 0) - (if M.right i = v then z i else 0))

private theorem cast_divergence (M : Net V I) (z : I → ℤ) :
    M.incidence (fun i => (z i : ZMod 2)) = fun v => (divergence M z v : ZMod 2) := by
  funext v
  rw [incidence, Matrix.mulVecLin_apply, Matrix.mulVec_apply_eq_sum]
  simp only [divergence, incidenceMatrix, Matrix.of_apply, add_mul, ite_mul, one_mul, zero_mul,
    Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_zero]
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]

variable [Fintype V]

private theorem sum_divergence (M : Net V I) (z : I → ℤ) :
    ∑ v, divergence M z v = 0 := by
  unfold divergence
  rw [sum_comm]
  simp only [sum_sub_distrib, Fintype.sum_ite_eq, sub_self, sum_const_zero]

private theorem prod_divergence (M : Net V I) (z : I → ℤ) (x : V → Phase) :
    (∏ v, AddCircle.fourier (divergence M z v) (x v)) =
      ∏ i, AddCircle.fourier (z i) (x (M.left i) - x (M.right i)) := by
  let A : Finset I := univ
  have hz (v : V) : (∑ i : A, ((if M.left i.val = v then z i.val else 0) -
      (if M.right i.val = v then z i.val else 0))) = divergence M z v :=
    sum_coe_sort A (fun i => (if M.left i = v then z i else 0) -
      (if M.right i = v then z i else 0))
  rw [prod_fourier_of_divergence (G := M) (T := A) (fun i => z i.val) _ hz]
  exact prod_coe_sort A (fun i => AddCircle.fourier (z i) (x (M.left i) - x (M.right i)))

private def character (M : Net V I) (s : I → ZMod 2) (b : I → Bool) (x : V → Phase) : ℂ :=
  ∏ v, AddCircle.fourier (divergence M (fun i => freq (s i) (b i)) v) (x v)

variable [DecidableEq I]

/-- Expand the square using independent selections and signs, retaining the two
copies of the zero frequency when an edge is not selected. -/
private theorem sum_character (M : Net V I) (x : V → Phase) :
    (∑ s, ∑ b, character M s b x) =
      (M.C univ x : ℂ) ^ 2 * (2 ^ Fintype.card I * 2 ^ Fintype.card I) := by
  let K (i : I) (s : ZMod 2) (b : Bool) :=
    AddCircle.fourier (freq s b) (x (M.left i) - x (M.right i))
  have hrow (s : I → ZMod 2) : (∑ b : I → Bool, ∏ i, K i (s i) (b i)) =
      ∏ i, ∑ b, K i (s i) b :=
    (Fintype.prod_sum (κ := fun _ : I => Bool) (fun i b => K i (s i) b)).symm
  simp only [character, prod_divergence]
  change (∑ s : I → ZMod 2, ∑ b : I → Bool, ∏ i, K i (s i) (b i)) = _
  simp_rw [hrow]
  rw [← Fintype.prod_sum (κ := fun _ : I => ZMod 2) (fun i a => ∑ b, K i a b)]
  simp only [K, sum_freq, prod_mul_distrib, prod_const, card_univ, prod_pow,
    C, Complex.ofReal_prod]

private theorem integral_sq_expand (M : Net V I) (μ : Measure (V → Phase)) [IsFiniteMeasure μ] :
    (((∫ x, M.C univ x ^ 2 ∂μ) * (2 ^ Fintype.card I * 2 ^ Fintype.card I) : ℝ) : ℂ) =
      ∑ s, ∑ b, ∫ x, character M s b x ∂μ := by
  rw [Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_mul_const]
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat, ← sum_character]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro s _
    rw [integral_finsetSum]
    intro b _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold character
    fun_prop
  · intro s _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold character
    fun_prop

variable [Nonempty V] {G : Net V E} {T : Finset E}

/-- Restrict the edge labels to the chosen tree. -/
def restrict (G : Net V E) (T : Finset E) : Net V ↥T :=
  ⟨fun e => G.left e.val, fun e => G.right e.val⟩

theorem incidence_injective (hT : G.Tree T) : Function.Injective (restrict G T).incidence := by
  have hc : (restrict G T).Connected := by
    intro S hS
    obtain ⟨e, he, hx⟩ := hT.1 S hS
    exact ⟨⟨e, he⟩, mem_univ _, hx⟩
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero,
    finrank_ker_incidence _ hc, dim, Fintype.card_coe, hT.2, Nat.sub_self]

omit [DecidableEq I] in
private theorem norm_integral_character_le [Fintype E] [DecidableEq E]
    (hT : G.Tree T) (M : Net V I)
    (s : I → ZMod 2) (b : I → Bool) (d : ↥T → ZMod 2)
    (hd : (restrict G T).incidence d = M.incidence s) :
    ‖∫ x, character M s b x ∂G.treeLaw T 4‖ ≤
      (2 / 3 : ℝ) ^ (univ.filter fun e => d e ≠ 0).card := by
  let z : I → ℤ := fun i => freq (s i) (b i)
  obtain ⟨w, hw, _⟩ := hT.existsUnique_intFlow (divergence M z) (sum_divergence M z)
  -- Reducing the flow modulo two removes the signs and determines every tree bit.
  have hpar : (fun e => (w e : ZMod 2)) = d := by
    apply incidence_injective hT
    rw [hd, cast_divergence]
    have hz : (fun i => (z i : ZMod 2)) = s := funext fun i => freq_cast _ _
    rw [← hz, cast_divergence]
    exact funext fun v => congrArg (fun a : ℤ => (a : ZMod 2)) (hw v)
  have hsupp : (univ.filter fun e => Odd (w e)) = (univ.filter fun e => d e ≠ 0) := by
    rw [← hpar]
    ext e
    simp [ZMod.intCast_eq_zero_iff_even]
  have ht : (0 : ℝ) < 4 := by norm_num
  have hr : BlockCosRecurrence 4 := coeff_recurrence ht
  have h := hT.norm_integral_fourier_le ht hr w (divergence M z) hw
  rw [hsupp, show (4 : ℝ) / (4 + 2) = 2 / 3 by norm_num] at h
  exact h

end MatchIntegral

open MatchIntegral

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    {G : Net V E} {T : Finset E}

/-- Inequality (5). The only information needed about the tree paths is the
incidence identity for their mod-two sum, for each selection of edges of M. -/
theorem Tree.treeExpectation_C_sq_le [Nonempty V] (hT : G.Tree T) (M : Net V I)
    (D : (I → ZMod 2) → (↥T → ZMod 2))
    (hD : ∀ s, (restrict G T).incidence (D s) = M.incidence s) :
    G.treeExpectation T 4 (fun x => (M.C univ x) ^ 2) ≤
      (∑ s, (2 / 3 : ℝ) ^ (univ.filter fun e => D s e ≠ 0).card) /
        2 ^ Fintype.card I := by
  have := hT.treeLaw_probability (by norm_num : (0 : ℝ) < 4)
  have hp : (0 : ℝ) < 2 ^ Fintype.card I := by positivity
  have hn : 0 ≤ G.treeExpectation T 4 (fun x => M.C univ x ^ 2) :=
    integral_nonneg fun _ => sq_nonneg _
  -- Clear both averaging factors. The sum over signs cancels one of them.
  apply (le_div_iff₀ hp).mpr
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc, ← abs_of_nonneg (mul_nonneg hn (mul_nonneg hp.le hp.le)),
    ← Real.norm_eq_abs, ← Complex.norm_real, treeExpectation, integral_sq_expand, sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro s _
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _b : I → Bool, (2 / 3 : ℝ) ^ (univ.filter fun e => D s e ≠ 0).card :=
      sum_le_sum fun b _ => norm_integral_character_le hT M s b (D s) (hD s)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_comm]
      rw [Nat.cast_pow, Nat.cast_ofNat]

omit [DecidableEq V] [DecidableEq I] [DecidableEq E] [Fintype V] in
theorem HalfMatch.C_join (G : Net V E) (M : Net V I) (x : V → Phase) :
    (HalfMatch.join G M).C univ x = G.C univ x * M.C univ x := by
  rw [C, Fintype.prod_sum_type]
  rfl

omit [Fintype E] [DecidableEq E] [DecidableEq I] in
private theorem Tree.sq_treeExpectation_C_le (hT : G.Tree T) (M : Net V I) :
    G.treeExpectation T 4 (M.C univ) ^ 2 ≤
      G.treeExpectation T 4 (fun x => M.C univ x ^ 2) := by
  have := hT.treeLaw_probability (by norm_num : (0 : ℝ) < 4)
  have hc := M.continuous_C univ
  exact (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (μ := G.treeLaw T 4) (f := M.C univ)
    (continuous_id.pow 2).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x => M.C_nonneg univ x)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

variable {w : Finset E → ℝ}

omit [DecidableEq I] in
/-- The integral bound in (4), with the positive weights of a packing of mass four. -/
theorem integral_C_mul_C_le_of_packing (G : Net V E) (M : Net V I)
    (hw : ∀ T, 0 ≤ w T) (hTree : ∀ T, w T ≠ 0 → G.Tree T)
    (hsum : ∑ T, w T = 4)
    (hload : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1) :
    (∫ x, G.C univ x * M.C univ x ∂torus V) ≤ (3 / 8 : ℝ) ^ (Fintype.card V - 1) *
      ∏ T : Finset E with 0 < w T,
        G.treeExpectation T 4 (fun x => M.C univ x ^ 2) ^ (w T / 8) := by
  have hp : p 4 = 3 / 8 := by
    rw [p_eq_interval]
    exact pMoment_four
  apply (integral_C_mul_le (by norm_num : (0 : ℝ) < 4) hw hTree hsum hload
    (M.C_nonneg univ) ⟨1, M.C_le_one univ⟩ (M.continuous_C univ).measurable).trans
  rw [hp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn (T : Finset E) : 0 ≤ G.treeExpectation T 4 (M.C univ) :=
    integral_nonneg (M.C_nonneg univ)
  apply prod_le_prod₀ (fun T _ => Real.rpow_nonneg (hn T) _)
  intro T hT
  have ht := hTree T (mem_filter.mp hT).2.ne'
  rw [show w T / 4 = ((2 : ℕ) : ℝ) * (w T / 8) by push_cast; ring,
    Real.rpow_natCast_mul (hn T)]
  exact Real.rpow_le_rpow (sq_nonneg _) (ht.sq_treeExpectation_C_le M)
    (div_nonneg (hw T) (by norm_num))

/-- Inequality (4) applies to every fixed demand on the sum of the two edge lists. -/
theorem count_join_div_pow_le_of_packing (G : Net V E) (M : Net V I)
    (hw : ∀ T, 0 ≤ w T) (hTree : ∀ T, w T ≠ 0 → G.Tree T)
    (hsum : ∑ T, w T = 4)
    (hload : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1) (c : V → ℕ) :
    ((HalfMatch.join G M).count c : ℝ) / 2 ^ (Fintype.card E + Fintype.card I) ≤
      (3 / 8 : ℝ) ^ (Fintype.card V - 1) *
        ∏ T : Finset E with 0 < w T,
          G.treeExpectation T 4 (fun x => M.C univ x ^ 2) ^ (w T / 8) := by
  have h := (HalfMatch.join G M).count_div_pow_le_integral c
  simp only [Fintype.card_sum, HalfMatch.C_join] at h
  exact h.trans (G.integral_C_mul_C_le_of_packing M hw hTree hsum hload)

/-- Combine (4) and (5). The incidence identities need only hold for the trees
of positive weight. -/
theorem count_join_div_pow_le_of_parity [Nonempty V] (G : Net V E) (M : Net V I)
    (hw : ∀ T, 0 ≤ w T) (hTree : ∀ T, w T ≠ 0 → G.Tree T)
    (hsum : ∑ T, w T = 4)
    (hload : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1)
    (D : ∀ T : Finset E, (I → ZMod 2) → (↥T → ZMod 2))
    (hD : ∀ T, 0 < w T → ∀ s, (restrict G T).incidence (D T s) = M.incidence s)
    (c : V → ℕ) :
    ((HalfMatch.join G M).count c : ℝ) / 2 ^ (Fintype.card E + Fintype.card I) ≤
      (3 / 8 : ℝ) ^ (Fintype.card V - 1) *
        ∏ T : Finset E with 0 < w T,
          ((∑ s, (2 / 3 : ℝ) ^ (univ.filter fun e => D T s e ≠ 0).card) /
            2 ^ Fintype.card I) ^ (w T / 8) := by
  apply (G.count_join_div_pow_le_of_packing M hw hTree hsum hload c).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn (T : Finset E) : 0 ≤ G.treeExpectation T 4 (fun x => M.C univ x ^ 2) :=
    integral_nonneg fun _ => sq_nonneg _
  apply prod_le_prod₀ (fun T _ => Real.rpow_nonneg (hn T) _)
  intro T hT
  have ht := (mem_filter.mp hT).2
  exact Real.rpow_le_rpow (hn T)
    ((hTree T ht.ne').treeExpectation_C_sq_le M (D T) (hD T ht))
    (div_nonneg ht.le (by norm_num))

end Net
end Networks
