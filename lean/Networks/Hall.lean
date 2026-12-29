-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Cuts
public import Networks.Light
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

/-- Match a copy of each unit of demand to an edge that may take it as head. -/
theorem hall (c : V → ℕ) (x : E → ℝ) (hc : ∑ v, c v = Fintype.card E) :
    G.Realizes c x ↔ ∀ S : Finset V, (∑ v ∈ S, c v) ≤ G.allowed x S := by
  constructor
  · rintro ⟨o, rfl, ho⟩ S
    rw [sum_indeg_on]
    refine card_le_card (fun e he => ?_)
    have he' : G.head o e ∈ S := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    cases h : o e
    · exact Or.inr ⟨by simpa [head,h] using he', fun h1 => Bool.false_ne_true (h.symm.trans ((ho e).2 h1))⟩
    · exact Or.inl ⟨by simpa [head,h] using he', fun h0 => Bool.false_ne_true (((ho e).1 h0).symm.trans h)⟩
  intro h
  let I := Σ v, Fin (c v)
  let N : I → Finset E := fun i => univ.filter fun e =>
    (G.left e = i.1 ∧ x e ≠ 0) ∨ (G.right e = i.1 ∧ x e ≠ 1)
  have hHall : ∀ A : Finset I, A.card ≤ (A.biUnion N).card := by
    intro A
    let S := A.image (fun i => i.1)
    have ha : A ⊆ S.sigma (fun v => (univ : Finset (Fin (c v)))) :=
      fun i hi => mem_sigma.mpr ⟨mem_image_of_mem _ hi, mem_univ _⟩
    have hb : A.card ≤ ∑ v ∈ S, c v := by
      exact (card_le_card ha).trans (by rw [Finset.card_sigma]; simp)
    refine hb.trans ((h S).trans (card_le_card ?_))
    intro e he
    simp only [mem_filter, mem_univ, true_and, S, mem_image] at he
    rcases he with ⟨⟨i, hi, hleft⟩, hne⟩ | ⟨⟨i, hi, hright⟩, hne⟩
    · exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hleft.symm,hne⟩⟩⟩
    · exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hright.symm,hne⟩⟩⟩
  obtain ⟨f,hf,hN⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  have hcard : Fintype.card I = Fintype.card E := by simpa [I] using hc
  let a : I ≃ E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,hcard⟩)
  have hallows (e : E) : (G.left e = (a.symm e).1 ∧ x e ≠ 0) ∨
      (G.right e = (a.symm e).1 ∧ x e ≠ 1) := by
    have hh : a (a.symm e) ∈ N (a.symm e) := hN _
    rw [a.apply_symm_apply] at hh
    exact (mem_filter.mp hh).2
  let o : E → Bool := fun e => decide (G.left e = (a.symm e).1 ∧ x e ≠ 0)
  have hh (e : E) : G.head o e = (a.symm e).1 := by
    simp only [head, o, decide_eq_true_eq]
    split
    · exact ‹_ ∧ _›.1
    · exact ((hallows e).resolve_left ‹_›).1
  refine ⟨o,?_,?_⟩
  · funext v
    have hem : (univ.filter fun e => G.head o e = v) =
        (univ : Finset (Fin (c v))).image (fun i => a ⟨v,i⟩) := by
      ext e
      simp only [mem_filter, mem_univ, true_and, hh, mem_image]
      constructor
      · intro hhead
        have hex : ∃ i : Fin (c v), (⟨v,i⟩ : I) = a.symm e := by
          subst v
          exact ⟨(a.symm e).2, rfl⟩
        obtain ⟨i,hi⟩ := hex
        exact ⟨i,by rw [hi, a.apply_symm_apply]⟩
      · rintro ⟨i,rfl⟩
        rw [a.symm_apply_apply]
    unfold indeg
    rw [hem, card_image_of_injective, card_univ, Fintype.card_fin]
    intro i j hij
    exact Sigma.mk.inj_iff.mp (a.injective hij) |>.2 |> eq_of_heq
  · intro e
    constructor
    · intro he
      simp [o, he]
    · intro he
      have hleft := (hallows e).resolve_right fun h' => h'.2 he
      simp [o,hleft]

/-- Lemma 2.1, including the common nonzero direction. -/
theorem common_light (hv : G.Valid b) (o : E → Bool) (hu : G.Usable (G.indeg o)) :
    ∃ d : E → ℝ, d ≠ 0 ∧ ∀ x ∈ G.body b, Respects o x →
      SlabsIllumination.IlluminatesBy (G.body b) d x :=
  exists_nonzero_illuminatesBy_of_usable G.hall hv hu

/-- The whole list of orientations of a single usable demand suffices. -/
theorem lights_le_count (hv : G.Valid b) {c : V → ℕ} (hu : G.Usable c)
    (hc : ∀ p ∈ G.body b, G.Realizes c p) :
    SlabsIllumination.illuminationNumber (G.body b) ≤ G.count c := by
  let L := univ.filter fun o => G.indeg o = c
  have cover : ∀ p ∈ G.body b, ∃ o ∈ L, Respects o p := by
    intro x hx
    obtain ⟨o, ho, hr⟩ := hc x hx
    exact ⟨o,mem_filter.mpr ⟨mem_univ _,ho⟩,hr⟩
  obtain ⟨x,hx⟩ := G.valid_nonempty hv
  obtain ⟨o,ho,_⟩ := cover x hx
  exact illuminationNumber_le_of_usable_cover G.hall hv ⟨o,ho⟩
    (fun _ h => (mem_filter.mp h).2.symm ▸ hu) cover

end Net
end Networks
