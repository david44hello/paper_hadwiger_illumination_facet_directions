-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchRank
public import Networks.BitRank
public import Networks.BitMoment
public import Networks.MatchIntegral
public import Networks.BalancedLight
public import Networks.MatchChoice

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem onEdges_tree {T : Finset E} (h : G.Tree T) : (G.onEdges T).Tree univ := by
  constructor
  · intro S hS
    obtain ⟨e,he,hc⟩ := h.1 S hS
    exact ⟨⟨e,he⟩,mem_univ _,hc⟩
  simpa using h.2

theorem onEdges_loopCount (T : Finset E) (M : Net V I) :
    (G.onEdges T).loopCount M univ = G.loopCount M T := by
  classical
  unfold loopCount
  refine card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨e.property,(mem_filter.mp he).2⟩
  · intro e _ f _ h
    exact Subtype.ext h
  · intro e he
    obtain ⟨he',hp⟩ := mem_filter.mp he
    exact ⟨⟨e,he'⟩,mem_filter.mpr ⟨mem_univ _,hp⟩,rfl⟩

/-- Lemma 8.1. The map from matching selections is a linear bijection onto
the even subgraphs of the folded tree. Projection onto the first list is
bijective, and projection onto the disjoint second list is surjective. -/
theorem parity_lists [Nonempty V] (hG : G.Loopless) (M : Net V I)
    {S : Finset V} (hm : M.Matching S) (T : Finset E) (hT : G.Tree T) :
    ∃ (D : (I → F₂) →ₗ[F₂] (↥T → F₂)) (l : ℕ),
      (G.onEdges T).PathBits M D ∧ TwoLists D l ∧
      Fintype.card I ≤ 2 * l + G.loopCount M T := by
  have ht := G.onEdges_tree hT
  obtain ⟨D,hD⟩ := ht.exists_pathBits hm
  have hloop : (G.onEdges T).Loopless := fun e => hG e.val
  obtain ⟨l,hlo,hlist⟩ := exists_twoLists D hD.2.1 _ (hD.rank_estimate hloop hm)
  rw [G.onEdges_loopCount] at hlo
  exact ⟨D,l,hD,hlist,hlo⟩

end Net
end Networks
