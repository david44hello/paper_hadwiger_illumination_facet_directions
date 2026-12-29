-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.TUNet
public import SlabsIllumination.Basic

/-! # Corollary 1.2 for cube sections with equal nonzero maximal minor moduli -/

@[expose] public section

noncomputable section
namespace Networks

open SlabsIllumination

/-- Corollary 1.2, using Proposition 3.1 extended to allow loops. Zero
columns become loops, and the original edge coordinates are unchanged. -/
theorem hadwiger_of_maximal_minors
    (hfour : ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : Net V E) (b : V → ℝ),
      2 ≤ Fintype.card V → Fintype.card V ≤ 4 → 1 ≤ Fintype.card E →
      G.Connected → FullRange (G.body b) → Hadwiger (G.body b) G.dim)
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (a : Fin r → ℝ)
    (hm : 1 ≤ m) (hr : r ≤ 3) (hli : LinearIndependent ℝ (fun i => A i))
    (hminor : ∀ f g : Fin r → Fin m, (A.submatrix id f).det ≠ 0 →
      (A.submatrix id g).det ≠ 0 → |(A.submatrix id f).det| = |(A.submatrix id g).det|)
    (hfull : FullRange {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a}) :
    Hadwiger {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a} (m - r) := by
  by_cases hr₀ : r = 0
  · subst r
    have ha (x : Fin m → ℝ) : A.mulVec x = a := Subsingleton.elim _ _
    have heq : {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a} = unitCube m := by
      ext x
      simp [unitCube, ha]
    rw [heq, Nat.sub_zero]
    simp [Hadwiger, illuminationNumber_unitCube, isParallelotope_unitCube]
  have hr₁ : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr₀
  obtain ⟨G, b, hconn, hbody⟩ := (TU.graphic hr₁ hr hli hminor).network hli a
  rw [← hbody] at hfull ⊢
  have hdim : G.dim = m - r := by simp [Net.dim]
  rw [← hdim]
  exact hfour G b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_option, Fintype.card_fin]; omega)
    (by simpa using hm) hconn hfull

end Networks
