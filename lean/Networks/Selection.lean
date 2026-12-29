-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Hall
public import Networks.Common
public import Networks.Basis
public import Networks.BasisSize
public import Networks.RoundingMass
public import Networks.Strong

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

theorem mem_options {A B : Finset V} {k : ℕ} :
    B ∈ G.options b k A ↔ (B ⊆ A ∧ B.card = k) ∧ G.Usable (rounded b B) := by
  classical
  simp only [options, mem_filter, mem_powersetCard]

/-- Theorem 6.2. Any spanning subfamily keeps the original coverage. Choosing
a basis within a set of terminals whose omitted mass is less than one gives
full coverage, with the binomial bound for every such basis. -/
theorem basis_selection (b : V → ℝ) (k : ℕ) : G.BasisClaim b k := by
  intro hG hk hsum
  have span : ∀ F R : Finset (Finset V), F ⊆ G.options b k (terminals b) →
      R ⊆ F → SpansBoundaries k R F →
      ∀ x ∈ G.body b, (∃ B ∈ F, G.Realizes (rounded b B) x) →
        ∃ B ∈ R, G.Realizes (rounded b B) x := by
    intro F R hF hR hs x hx
    apply G.realizes_of_boundary_span hk hR
      (fun B hB => ((G.mem_options).mp (hF hB)).1)
      hs hx (G.allowed_lower hx) (G.allowed_submodular x)
    intro B _ hBk
    exact G.hall _ x (G.rounded_total hG (by rw [hBk,hsum]))
  refine ⟨span,?_⟩
  intro A hA hmass
  refine ⟨exists_boundaryBasis _ _,?_⟩
  intro R hR
  refine ⟨?_,hR.card_le_choose_options hk⟩
  intro x hx
  have hsub : G.options b k A ⊆ G.options b k (terminals b) := by
    intro B hB
    obtain ⟨⟨hBA,hk'⟩,hu⟩ := G.mem_options.mp hB
    exact G.mem_options.mpr ⟨⟨hBA.trans hA,hk'⟩,hu⟩
  apply span _ R hsub hR.1 hR.2.2 x hx
  obtain ⟨B,hBA,hBk,hu,hr⟩ := G.exists_usable_rounded_subset b k
    (G.demands_nonneg hG) (G.sum_demands hG) hsum hx (strong_rounding hG hx) hA hmass
  exact ⟨B,G.mem_options.mpr ⟨⟨hBA,hBk⟩,hu⟩,hr⟩

end Net
end Networks
