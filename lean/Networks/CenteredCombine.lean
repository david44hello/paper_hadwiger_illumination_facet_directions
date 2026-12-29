-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchDefs
public import Networks.MatchIntegral
public import Networks.BitMoment
public import Networks.BalancedBound
public import Networks.MatchChoice
public import Networks.Nine

/-! # Section 8. Strictness from a packing of weight four -/

@[expose] public section

noncomputable section
open Finset SlabsIllumination

namespace Networks

/-- The fourth power of the final bound decreases with the vertex count.
At the minimum of two vertices per pair, each further pair costs a factor below one. -/
theorem centered_elementary_estimate {k n : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (2 : ℝ) ^ (4 * (k - 1)) * (3 / 4 : ℝ) ^ (4 * (n - 1)) *
      (5 / 6 : ℝ) ^ (2 * k) * (13 / 15 : ℝ) ^ (k - 1) < 1 := by
  have hdec : (3 / 4 : ℝ) ^ (4 * (n - 1)) ≤ (3 / 4 : ℝ) ^ (8 * (k - 1) + 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  calc
    _ ≤ (2 : ℝ) ^ (4 * (k - 1)) * (3 / 4 : ℝ) ^ (8 * (k - 1) + 4) *
        (5 / 6 : ℝ) ^ (2 * k) * (13 / 15 : ℝ) ^ (k - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdec (by positivity)) (by positivity)) (by positivity)
    _ = (3 / 4 : ℝ) ^ 4 * (5 / 6 : ℝ) ^ 2 *
        ((2 : ℝ) ^ 4 * (3 / 4 : ℝ) ^ 8 * (5 / 6 : ℝ) ^ 2 * (13 / 15)) ^ (k - 1) := by
      rw [show 2 * k = 2 * (k - 1) + 2 by omega, pow_add, pow_add]
      simp only [pow_mul, mul_pow]
      ring
    _ ≤ (3 / 4 : ℝ) ^ 4 * (5 / 6 : ℝ) ^ 2 :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    _ < 1 := by norm_num

namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Net V E} {b : V → ℝ}

/-- Undo the Fourier normalization for a count on the original edges and
`k` extra edges. The multiplier `a` is one for a single demand and two for a matching. -/
private theorem four_count_lt (hv : G.Valid b) {k N a : ℕ} {z : ℝ}
    (hc : (N : ℝ) / 2 ^ (Fintype.card E + k) ≤ (3 / 8 : ℝ) ^ (Fintype.card V - 1) * z)
    (hz : (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (Fintype.card V - 1) * z < a) :
    N < a * 2 ^ G.dim := by
  have he : Fintype.card E = G.dim + (Fintype.card V - 1) := by
    have hd := hv.one_le_dim
    have hn := hv.1
    unfold dim at *
    omega
  have hlt : (N : ℝ) < (a : ℝ) * 2 ^ G.dim := by
    calc
      (N : ℝ) ≤ (3 / 8 : ℝ) ^ (Fintype.card V - 1) * z *
          2 ^ (Fintype.card E + k) := (div_le_iff₀ (by positivity)).mp hc
      _ = (2 : ℝ) ^ k * (3 / 4 : ℝ) ^ (Fintype.card V - 1) * z * 2 ^ G.dim := by
        rw [he, pow_add, pow_add, show (3 / 4 : ℝ) = 2 * (3 / 8) by norm_num, mul_pow]
        ring
      _ < _ := mul_lt_mul_of_pos_right hz (by positivity)
  exact_mod_cast hlt

/-- With no terminals the integer demand itself covers the section. -/
theorem Valid.centered_empty (hv : G.Valid b) (hp : G.Packing 4) (h : terminals b = ∅) :
    illuminationNumber (G.body b) < 2 ^ G.dim := by
  have hb (v : V) : b v = (floorVec b v : ℝ) := by
    apply sub_eq_zero.mp
    refine le_antisymm (not_lt.mp fun hpos => ?_) (G.frac_nonneg hv v)
    have ht : v ∈ terminals b := mem_filter.mpr ⟨mem_univ _, hpos⟩
    simp [h] at ht
  have hsum (S : Finset V) : ∑ v ∈ S, b v = ((∑ v ∈ S, floorVec b v : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact sum_congr rfl fun v _ => hb v
  have hm : ∑ v, floorVec b v = Fintype.card E := by
    exact_mod_cast (hsum univ).symm.trans (G.sum_demands hv)
  have hu : G.Usable (floorVec b) := by
    intro S hS
    have hcut := G.cut_lower hv S hS
    rw [hsum] at hcut
    exact_mod_cast (lt_of_lt_of_le (lt_add_one _) hcut)
  have hcov : ∀ x ∈ G.body b, G.Realizes (floorVec b) x := by
    intro x hx
    apply (G.hall _ x hm).mpr
    intro S
    exact_mod_cast (hsum S).symm.trans_le (G.allowed_lower hx S)
  apply lt_of_le_of_lt (G.lights_le_count hv hu hcov)
  have hc := count_div_pow_le_of_packing (by norm_num) hp (floorVec b)
  rw [p_four] at hc
  suffices G.count (floorVec b) < 1 * 2 ^ G.dim by simpa using this
  apply four_count_lt hv (k := 0) (z := 1)
  · simpa using hc
  simp only [pow_zero, one_mul, mul_one, Nat.cast_one]
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by have := hv.1; omega)

/-- Apply the two-list estimate to each parity average in (5).
Restoring zero-weight edge sets leaves the product unchanged. -/
private theorem count_join_le_of_twoLists [Nonempty V] {k : ℕ} (M : Net V (Fin k))
    {w : Finset E → ℝ} (hw : ∀ T, 0 ≤ w T) (ht : ∀ T, w T ≠ 0 → G.Tree T)
    (hs : (∑ T, w T) = 4) (hload : ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1)
    (D : ∀ T : Finset E, (Fin k → F₂) →ₗ[F₂] (↥T → F₂)) (l : Finset E → ℕ)
    (hD : ∀ T, 0 < w T → (G.onEdges T).PathBits M (D T) ∧ TwoLists (D T) (l T))
    (c : V → ℕ) :
    ((HalfMatch.join G M).count c : ℝ) / 2 ^ (Fintype.card E + k) ≤
      (3 / 8 : ℝ) ^ (Fintype.card V - 1) *
        ∏ T, ((5 / 6 : ℝ) ^ k * (13 / 15 : ℝ) ^ l T) ^ (w T / 8) := by
  have hc := G.count_join_div_pow_le_of_parity M hw ht hs hload
    (fun T => D T) (fun T hT => (hD T hT).1.1) c
  rw [Fintype.card_fin] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let f (T : Finset E) := ((5 / 6 : ℝ) ^ k * (13 / 15 : ℝ) ^ l T) ^ (w T / 8)
  have hprod : (∏ T : Finset E with 0 < w T, f T) = ∏ T, f T := by
    apply prod_subset (filter_subset _ _)
    intro T hT hn
    have hz : w T = 0 := le_antisymm
      (not_lt.mp fun hpos => hn (mem_filter.mpr ⟨hT, hpos⟩)) (hw T)
    simp [f, hz]
  refine le_trans ?_ hprod.le
  apply prod_le_prod₀ (fun T _ => by positivity)
  intro T hT
  have hpos := (mem_filter.mp hT).2
  refine Real.rpow_le_rpow (by positivity) ?_ (div_nonneg hpos.le (by norm_num))
  simpa only [Fintype.card_fin] using TwoLists.weight_bound (D T) (l T) (hD T hpos).2

/-- Section 8 for a nonempty matching, given the cover (3) and the two lists
of path bits on each spanning tree. -/
theorem Valid.centered_combine (hv : G.Valid b) (hp : G.Packing 4)
    (S : Finset V) (k : ℕ) (hk : 1 ≤ k) (hS : S.card = 2 * k)
    (hcover : ∀ M : Net V (Fin k), M.Matching S → ∃ c,
      2 * illuminationNumber (G.body b) ≤ (HalfMatch.join G M).count c)
    (hbits : ∀ M : Net V (Fin k), M.Matching S → ∀ T : Finset E, G.Tree T →
      ∃ (D : (Fin k → F₂) →ₗ[F₂] (↥T → F₂)) (l : ℕ),
        (G.onEdges T).PathBits M D ∧ TwoLists D l ∧ k ≤ 2 * l + G.loopCount M T) :
    illuminationNumber (G.body b) < 2 ^ G.dim := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by have := hv.1; omega)
  have hn : 2 * k ≤ Fintype.card V := hS.symm.trans_le S.card_le_univ
  obtain ⟨w, hw, ht, hs, hload⟩ := hp
  obtain ⟨M, hM, hL⟩ := G.exists_matching_loopCount_le hv.2.2.1 S k hk hS w hw ht hs
  obtain ⟨c, hc⟩ := hcover M hM
  -- The rank inequality is used over all edge sets. Outside the support
  -- we can take l = k, since the corresponding factor has exponent zero.
  have hdata (T : Finset E) :
      ∃ (D : (Fin k → F₂) →ₗ[F₂] (↥T → F₂)) (l : ℕ),
        (0 < w T → (G.onEdges T).PathBits M D ∧ TwoLists D l) ∧
        k ≤ 2 * l + G.loopCount M T := by
    by_cases hT : 0 < w T
    · obtain ⟨D, l, hd, hl, hr⟩ := hbits M hM T (ht T hT.ne')
      exact ⟨D, l, fun _ => ⟨hd, hl⟩, hr⟩
    · exact ⟨0, k, fun h => (hT h).elim, by omega⟩
  choose D l hD hl using hdata
  have hcount := count_join_le_of_twoLists M hw ht hs hload D l hD c
  have hstrict := centered_final_estimate hk hn l (G.loopCount M) hl w hw hs hL
    (centered_elementary_estimate hk hn)
  have hlt := four_count_lt hv (a := 2) hcount (by
    have hpow : (2 : ℝ) ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow, Nat.cast_ofNat]
    linarith only [hstrict])
  exact lt_of_mul_lt_mul_left' (hc.trans_lt hlt)

end Net
end Networks
