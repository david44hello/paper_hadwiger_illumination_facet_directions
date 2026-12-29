-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Bits
public import Networks.Six
public import Networks.Minor

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

theorem centered_size (hv : G.Valid b) (hc : G.total (fun _ => 1/2) = b)
    {k : ℕ} (hk : (∑ v, frac b v) = (k : ℝ)) :
    (terminals b).card = 2 * k := by
  have hs : (terminals b).card * (1/2:ℝ) = (k:ℝ) := by
    rw [← hk, ← G.sum_frac_terminals hv]
    calc
      _ = ∑ _v ∈ terminals b, (1/2:ℝ) := by rw [sum_const,nsmul_eq_mul]
      _ = _ := sum_congr rfl fun v h => (centered_half_terminals hc v h).symm
  exact_mod_cast (show ((terminals b).card : ℝ) = 2 * (k:ℝ) by linarith)

theorem centered_lists (hv : G.Valid b) (k : ℕ) (M : Net V (Fin k))
    (hm : M.Matching (terminals b)) (T : Finset E) (hT : G.Tree T) :
    ∃ (D : (Fin k → F₂) →ₗ[F₂] (↥T → F₂)) (l : ℕ),
      (G.onEdges T).PathBits M D ∧ TwoLists D l ∧ k ≤ 2*l + G.loopCount M T := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by have := hv.1; omega)
  simpa only [Fintype.card_fin] using G.parity_lists hv.2.2.1 M hm T hT

theorem centered_slices (hv : G.Valid b) (hc : G.total (fun _ => 1/2) = b)
    (k : ℕ) (hk : 1 ≤ k) (M : Net V (Fin k)) (hm : M.Matching (terminals b)) :
    ∃ c, 2 * illuminationNumber (G.body b) ≤ (HalfMatch.join G M).count c := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  exact hv.centered_matching_bound hc M hm

theorem main_of_centered (hcenter : G.Valid b → G.total (fun _ => 1/2) = b →
    G.Packing 4 → illuminationNumber (G.body b) < 2^G.dim) :
    G.MainClaim b := by
  intro hv
  have hstrict : (G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
      illuminationNumber (G.body b) < 2^G.dim := by
    rintro (h9 | ⟨hc,h4⟩)
    · exact hv.nine h9
    exact hcenter hv hc h4
  refine ⟨hv.one_le_dim,hv.affineDim_body,?_,hstrict⟩
  rintro (hn | hf | ho | hp)
  · exact hv.six hn
  · exact hv.few hf
  · exact hv.no_crossing ho
  · exact hv.of_strict (hstrict hp)

end Net
end Networks
