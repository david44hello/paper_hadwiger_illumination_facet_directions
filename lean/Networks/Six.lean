-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Thirds
public import Networks.Two
public import Networks.SixShape
public import Networks.FiveCount
public import Networks.JoinCount
public import Networks.LeafSplit
public import Networks.Oct

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

theorem Valid.five {G : Net V E} (hv : G.Valid b) (hn : Fintype.card V ≤ 5) :
    Hadwiger (G.body b) G.dim :=
  hv.few (Or.inl ((card_le_univ _).trans hn))

/-- The six-vertex case only needs the three equally spaced fractional
totals after the earlier alternatives are excluded. -/
theorem Valid.six {G : Net V E} (hv : G.Valid b) (hn : Fintype.card V ≤ 6) :
    Hadwiger (G.body b) G.dim := by
  classical
  by_cases h5 : Fintype.card V ≤ 5
  · exact hv.five h5
  have hv6 : Fintype.card V = 6 := by omega
  by_cases hf : Few b
  · exact hv.few hf
  have ht : terminals b = univ := by
    have hdt : ¬ (terminals b).card ≤ 5 := fun h => hf (Or.inl h)
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ]
    omega
  have heq : ∀ v w, frac b v = frac b w := by
    intro v w
    by_contra h
    exact hf (Or.inr ⟨by rw [ht,card_univ,hv6],v,by rw [ht]; simp,w,by rw [ht]; simp,h⟩)
  by_cases htr : G.TripleCut
  · obtain ⟨k,hk,_⟩ := G.exists_k hv
    have hs : ∀ v, 6 * frac b v = (k : ℝ) := by
      intro v
      calc
        _ = ∑ _i : V, frac b v := by rw [sum_const,card_univ,hv6,nsmul_eq_mul]; norm_num
        _ = ∑ i, frac b i := sum_congr rfl fun i _ => heq v i
        _ = _ := hk
    by_cases hsmall : k ≤ 1 ∨ (terminals b).card ≤ k + 1
    · exact hv.one_rounding hk hsmall
    have hdc : (terminals b).card = 6 := by rw [ht,card_univ,hv6]
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · apply G.six_thirds hv hv6 _ (G.extensions_result b 2) (hv.thirds_count hv6)
      intro v
      have := hs v
      norm_num at this
      linarith
    · refine hv.six_halves hv6 ht ?_ htr (G.extensions_result b 3)
        hv.triangle_join (hv.count_lt_quarter_of_hasFive htr) ?_
      · intro v
        have := hs v
        norm_num at this
        linarith
      · intro u v hne hleaf
        exact hadwiger_of_leaf hv (by omega) u v hne hleaf
          (fun _ _ hv' hlt => hv'.five (by omega))
    · have hv' := G.opposite_valid hv
      have hf' : ∀ v, frac (G.remainder b) v = 1 / 3 := by
        intro v
        have := hs v
        norm_num at this
        rw [G.frac_remainder hv v (by linarith)]
        linarith
      have h := G.opposite.six_thirds hv' hv6 hf'
        (G.opposite.extensions_result (G.remainder b) 2) (hv'.thirds_count hv6)
      rw [G.opposite_body] at h
      exact h
  exact hv.reduce_two_cut (by omega) htr fun _ _ hlt hv' => hv'.five (by omega)

end Net
end Networks
