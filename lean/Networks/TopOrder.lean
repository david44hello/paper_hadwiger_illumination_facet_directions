-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Condensation
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

namespace Net

variable {V E : Type} [Fintype V] (G : Net V E)

/-- Break ties between ranks by a distinct index, then enumerate in increasing order. -/
theorem exists_topological_order
    (h : ∃ f : V → ℕ, ∀ e, f (G.left e) < f (G.right e)) :
    ∃ f : V ≃ Fin (Fintype.card V), ∀ e, f (G.left e) < f (G.right e) := by
  obtain ⟨r, hr⟩ := h
  let i := Fintype.equivFin V
  let key : V → ℕ ×ₗ Fin (Fintype.card V) := fun v => toLex (r v, i v)
  have hinj : Function.Injective key := by
    intro v w hvw
    apply i.injective
    exact congrArg (fun p : ℕ ×ₗ Fin (Fintype.card V) => (ofLex p).2) hvw
  letI : LinearOrder V := LinearOrder.lift' key hinj
  let f : V ≃o Fin (Fintype.card V) := (Fintype.orderIsoFinOfCardEq V rfl).symm
  refine ⟨f.toEquiv, ?_⟩
  intro e
  change f (G.left e) < f (G.right e)
  apply f.strictMono
  change key (G.left e) < key (G.right e)
  exact Prod.Lex.lt_iff.mpr (Or.inl (hr e))

variable [DecidableEq V] {a z : V}

/-- A proper set with no departing edge contains the sink and misses the source. -/
theorem ends_of_closed
    (h : ∃ f : V → ℕ, ∀ e, f (G.left e) < f (G.right e))
    (hend : G.Ends a z) (S : Finset V) (hS : Proper S)
    (hclosed : ∀ e, G.left e ∈ S → G.right e ∈ S) :
    z ∈ S ∧ a ∉ S := by
  obtain ⟨f, hf⟩ := h
  constructor
  · by_contra hz
    obtain ⟨v, hv, hmax⟩ := S.exists_max_image f hS.1
    obtain ⟨e, rfl⟩ := hend.next v (ne_of_mem_of_not_mem hv hz)
    exact (hf e).not_ge (hmax _ (hclosed e hv))
  · intro ha
    have hc : (Sᶜ).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt (Finset.compl_eq_empty_iff S).mp hS.2)
    obtain ⟨v, hv, hmin⟩ := (Sᶜ).exists_min_image f hc
    have hv' : v ∉ S := mem_compl.mp hv
    obtain ⟨e, rfl⟩ := hend.prev v (ne_of_mem_of_not_mem ha hv').symm
    have hl : G.left e ∈ Sᶜ := mem_compl.mpr (mt (hclosed e) hv')
    exact (hf e).not_ge (hmin _ hl)

variable [Fintype E]

/-- Every edge crossing the singleton source cut leaves the source. -/
theorem three_le_source_outdegree (hend : G.Ends a z) (ht : G.TripleCut) :
    3 ≤ (univ.filter fun e => G.left e = a).card := by
  have hne : ({a} : Finset V) ≠ univ := by
    intro heq
    have hz : z ∈ ({a} : Finset V) := by
      rw [heq]
      exact mem_univ z
    exact hend.ne (mem_singleton.mp hz).symm
  refine le_trans (ht {a} ⟨singleton_nonempty a, hne⟩) (card_le_card ?_)
  intro e he
  simpa [hend.source e] using he

/-- Distinct source edges have the same left endpoint. -/
theorem exists_two_source_edges (hend : G.Ends a z) (ht : G.TripleCut) :
    ∃ e d : E, e ≠ d ∧ G.left e = a ∧ G.left d = a := by
  have h3 := G.three_le_source_outdegree hend ht
  obtain ⟨e, he, d, hd, hne⟩ :=
    Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3) h3)
  exact ⟨e, d, hne, (mem_filter.mp he).2, (mem_filter.mp hd).2⟩

/-- The left endpoints cover every vertex except the sink, with a repetition at the source. -/
theorem card_vertices_le_edges (hend : G.Ends a z) (ht : G.TripleCut) :
    Fintype.card V ≤ Fintype.card E := by
  obtain ⟨e, d, hne, he, hd⟩ := G.exists_two_source_edges hend ht
  have hlt : (univ.image G.left).card < (univ : Finset E).card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro heq
    exact hne ((Finset.card_image_iff.mp heq) (mem_univ e) (mem_univ d)
      (he.trans hd.symm))
  have hsub : univ.erase z ⊆ univ.image G.left := by
    intro v hv
    obtain ⟨i, hi⟩ := hend.next v (mem_erase.mp hv).1
    exact mem_image.mpr ⟨i, mem_univ i, hi⟩
  calc
    Fintype.card V = (univ.erase z).card + 1 :=
      (card_erase_add_one (mem_univ z)).symm
    _ ≤ Fintype.card E :=
      Nat.succ_le_of_lt (lt_of_le_of_lt (card_le_card hsub) hlt)

end Net
end Networks
