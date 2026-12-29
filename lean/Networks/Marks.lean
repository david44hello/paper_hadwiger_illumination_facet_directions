-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.HalfMatch
public import Networks.Common
public import Networks.MarksCuts
public import Networks.MarksMatching

/-! # Lemma 5.2 for six terminals and the four usable roundings -/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open Finset
open scoped Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : Net V E} {b : V → ℝ}

namespace Marks

/-- With no marks, fix a pair in any one failing triple. Each transversal
and its complement meet that triple, so one meets it in two terminals and
cannot fail. -/
lemma Six.unmarked (h : Six G b) (hm : ¬ ∃ P, Mark G b P)
    {A : Finset V} (ha : A ⊆ terminals b) (ha3 : A.card = 3)
    (hn : ¬ G.Usable (rounded b A)) :
    ∃ σ : V ≃ V, PerfectMatching (terminals b) σ ∧
      ∀ B, Transversal (terminals b) σ B →
        G.Usable (rounded b B) ∨ G.Usable (rounded b (terminals b \ B)) := by
  have hs (B : Finset V) : Splits G b B := fun P hp => (hm ⟨P, hp⟩).elim
  have hl := h.bad_low ha ha3 (hs A) hn
  obtain ⟨P, hp, h2⟩ := exists_subset_card_eq (show 2 ≤ A.card by omega)
  have hP : P ⊆ terminals b := Subset.trans hp ha
  obtain ⟨σ, hσ, hmatch⟩ := extend_pairs (D := terminals b) (fun Q => Q = P)
    (fun Q he => he.symm ▸ h2) (fun _ _ hq hr hne => (hne (hq.trans hr.symm)).elim) 3 h.card
  refine ⟨σ, hσ, fun B ht => ?_⟩
  have hmeet (C : Finset V) (hc : Transversal (terminals b) σ C) : 1 ≤ (A ∩ C).card := by
    have he := twice_inter hσ hc hP (hmatch P hP rfl)
    rw [inter_comm C P] at he
    have hle : (P ∩ C).card ≤ (A ∩ C).card :=
      card_le_card (fun v hv => mem_inter.mpr ⟨hp (mem_inter.mp hv).1, (mem_inter.mp hv).2⟩)
    omega
  have hworks (C : Finset V) (hc : Transversal (terminals b) σ C)
      (hi : (A ∩ C).card = 2) : G.Usable (rounded b C) := by
    have hc3 := triple hσ hc h.card
    by_contra hfail
    exact hm (h.mark_of_cross ha hc.1 ha3 hc3 hi hl (h.bad_low hc.1 hc3 (hs C) hfail))
  have ht' := transversal_compl hσ ht
  have h₁ := hmeet _ ht
  have h₂ := hmeet _ ht'
  have h₃ := card_inter_diff ha B
  by_cases hi : (A ∩ B).card = 2
  · exact Or.inl (hworks _ ht hi)
  · exact Or.inr (hworks _ ht' (by omega))

end Marks

open Marks

/-- Lemma 5.2, second part. Only the terminal set has size six. -/
theorem Valid.half_match_six (hv : G.Valid b) (hd : (terminals b).card = 6)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2) :
    ∃ σ : V ≃ V, PerfectMatching (terminals b) σ ∧
      ∀ B, Transversal (terminals b) σ B →
        G.Usable (rounded b B) ∨ G.Usable (rounded b (terminals b \ B)) := by
  have h : Six G b := ⟨hv, hd, hh⟩
  obtain ⟨σ, hσ, hmatch⟩ := extend_pairs (D := terminals b) (Mark G b)
    (fun _ hp => hp.2.1) (fun _ _ hp hq => h.mark_disjoint hp hq) 3 hd
  by_cases hm : ∃ P, Mark G b P
  · obtain ⟨P, hp⟩ := hm
    refine ⟨σ, hσ, fun B ht => Or.inl (h.usable_of_mark hp ht.1 (triple hσ ht hd) ?_)⟩
    intro Q hq
    have hi := twice_inter hσ ht hq.1 (hmatch Q hq.1 hq)
    rw [hq.2.1] at hi
    omega
  · by_cases hn : ∃ A, A ⊆ terminals b ∧ A.card = 3 ∧ ¬ G.Usable (rounded b A)
    · obtain ⟨A, ha, ha3, hn⟩ := hn
      exact h.unmarked hm ha ha3 hn
    · refine ⟨σ, hσ, fun B ht => Or.inl ?_⟩
      by_contra hfail
      exact hn ⟨B, ht.1, triple hσ ht hd, hfail⟩

/-- Choose one usable demand per complementary pair. The four choices
cover every point of the body, with all its frozen heads respected. -/
theorem Valid.four_usable_six (hv : G.Valid b) (hd : (terminals b).card = 6)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2) :
    ∃ R : Finset (Finset V), R.card ≤ 4 ∧ (∀ B ∈ R, G.Usable (rounded b B)) ∧
      ∀ p ∈ G.body b, ∃ B ∈ R, G.Realizes (rounded b B) p := by
  obtain ⟨σ, hσ, hu⟩ := hv.half_match_six hd hh
  obtain ⟨q, hq⟩ := G.valid_nonempty hv
  obtain ⟨A, ha, -⟩ := half_match_of_mem hq hh hσ
  obtain ⟨t, ht⟩ := card_pos.mp (show 0 < A.card by rw [triple hσ ha hd]; decide)
  let X := (terminals b).powerset.filter fun B => Transversal (terminals b) σ B ∧ t ∈ B
  have hx (B : Finset V) (hB : B ∈ X) : Transversal (terminals b) σ B ∧ t ∈ B :=
    (mem_filter.mp hB).2
  let f := fun B : Finset V => if G.Usable (rounded b B) then B else terminals b \ B
  refine ⟨X.image f, card_image_le.trans (at_most_four hσ ha hd ht X hx), ?_, ?_⟩
  · intro B hb
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hb
    dsimp only [f]
    split
    · assumption
    · exact (hu C (hx C hc).1).resolve_left (by assumption)
  · intro p hp
    have cover (B : Finset V) (hB : Transversal (terminals b) σ B) (htB : t ∈ B)
        (hr : G.Realizes (rounded b B) p)
        (hr' : G.Realizes (rounded b (terminals b \ B)) p) :
        ∃ C ∈ X.image f, G.Realizes (rounded b C) p := by
      have hmem : B ∈ X := mem_filter.mpr ⟨mem_powerset.mpr hB.1, hB, htB⟩
      refine ⟨f B, mem_image_of_mem f hmem, ?_⟩
      dsimp only [f]
      split <;> assumption
    obtain ⟨B, hB, hB', hr, hr'⟩ := half_match_of_mem hp hh hσ
    by_cases htB : t ∈ B
    · exact cover _ hB htB hr hr'
    · exact cover _ hB' (mem_sdiff.mpr ⟨ha.1 ht, htB⟩) hr'
        (by rwa [Finset.sdiff_sdiff_eq_self hB.1])

end Net
end Networks
