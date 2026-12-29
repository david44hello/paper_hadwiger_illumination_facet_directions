-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.TU
public import Networks.Loops
public import Networks.Statements

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

/-- Corollary 1.2. Zero columns are loops in the incidence representation. -/
theorem minor_bound {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (a : Fin r → ℝ) :
    MinorClaim A a := by
  intro hm hr hli hminor K hfull
  have h := hadwiger_of_maximal_minors
    (fun H d hn h4 he hc hf => H.four_with_loops d hn he hc hf h4)
    A a hm hr hli hminor hfull
  suffices hd : 1 ≤ m-r ∧ affineDim K = m-r from ⟨hd.1,hd.2,h⟩
  by_cases hzero : r = 0
  · subst r
    have ha (x : Fin m → ℝ) : A.mulVec x = a := Subsingleton.elim _ _
    have heq : K = unitCube m := by
      ext x
      simp [K,unitCube,ha]
    exact ⟨hm,heq ▸ affineDim_unitCube m⟩
  have hpos := Nat.one_le_iff_ne_zero.mpr hzero
  obtain ⟨H,d,hcon,hbody⟩ := (TU.graphic hpos hr hli hminor).network hli a
  have heq : H.body d = K := hbody
  rw [← heq] at hfull ⊢
  have hn : 2 ≤ Fintype.card (Option (Fin r)) := by simp; omega
  have hd : H.dim = m - r := by simp [dim]
  rw [← hd]
  obtain ⟨h',_⟩ := H.reduce_loops d hn hcon hfull
  exact ⟨by rw [H.dim_split_loops h']; exact h'.one_le_dim.trans (Nat.le_add_right _ _),
    H.affineDim_body_with_loops hn hcon hfull⟩

end Net
end Networks
