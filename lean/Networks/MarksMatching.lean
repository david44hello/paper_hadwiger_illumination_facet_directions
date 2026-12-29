-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.HalfMatch
public import Networks.Common

/-! # Extending disjoint pairs and counting complementary transversals -/
@[expose] public section

noncomputable section
namespace Networks
namespace Net.Marks

open Finset

variable {V : Type} [DecidableEq V] {D P B : Finset V} {σ : V ≃ V}

/-- Extend the involution by one pair, leaving every other value unchanged. -/
lemma add_pair (hp : P ⊆ D) (h2 : P.card = 2) (hσ : PerfectMatching (D \ P) σ) :
    ∃ τ : V ≃ V, PerfectMatching D τ ∧ (∀ v ∈ P, τ v ∈ P) ∧
      ∀ v ∉ P, τ v = σ v := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp h2
  let τ := (Equiv.swap x y).trans σ
  have hfix (v) (hv : v ∈ ({x, y} : Finset V)) : σ v = v := by
    by_contra hn
    exact (mem_sdiff.mp ((hσ.2 v).mp hn)).2 hv
  have hx := hfix x (by simp)
  have hy := hfix y (by simp)
  have tx : τ x = y := by simp [τ, hy]
  have ty : τ y = x := by simp [τ, hx]
  have ht (v) (hv : v ∉ ({x, y} : Finset V)) : τ v = σ v := by
    simp only [mem_insert, mem_singleton, not_or] at hv
    exact congrArg σ (Equiv.swap_apply_of_ne_of_ne hv.1 hv.2)
  refine ⟨τ, ⟨?_, ?_⟩, ?_, ht⟩
  · intro v
    by_cases hv : v ∈ ({x, y} : Finset V)
    · simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp only [tx, ty]
    · have hn : σ v ∉ ({x, y} : Finset V) := by
        intro h
        have he : σ v = v := (hfix _ h).symm.trans (hσ.1 v)
        exact hv (he ▸ h)
      rw [ht v hv, ht _ hn, hσ.1 v]
  · intro v
    by_cases hv : v ∈ ({x, y} : Finset V)
    · refine iff_of_true ?_ (hp hv)
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact tx ▸ hxy.symm
      · exact ty ▸ hxy
    · rw [ht v hv, hσ.2, mem_sdiff]
      simp [hv]
  · intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [tx, ty]

/-- On a set of even size, any disjoint family of prescribed pairs extends
to a matching. Only prescribed pairs contained in the current set matter. -/
lemma extend_pairs (F : Finset V → Prop) (hsize : ∀ P, F P → P.card = 2)
    (hdisj : ∀ P Q, F P → F Q → P ≠ Q → Disjoint P Q)
    (n : ℕ) (hd : D.card = 2 * n) :
    ∃ σ : V ≃ V, PerfectMatching D σ ∧ ∀ P, P ⊆ D → F P → ∀ v ∈ P, σ v ∈ P := by
  induction n generalizing D with
  | zero =>
    have he : D = ∅ := card_eq_zero.mp (by omega)
    subst D
    exact ⟨Equiv.refl V, ⟨fun _ => rfl, by simp⟩, fun _ _ _ _ h => h⟩
  | succ n ih =>
    have pick : ∃ P, P ⊆ D ∧ P.card = 2 ∧
        ∀ Q, Q ⊆ D → F Q → Q = P ∨ Disjoint Q P := by
      by_cases h : ∃ P, P ⊆ D ∧ F P
      · obtain ⟨P, hp, hf⟩ := h
        refine ⟨P, hp, hsize P hf, fun Q _ hq => or_iff_not_imp_left.mpr ?_⟩
        exact hdisj Q P hq hf
      · obtain ⟨P, hp, h2⟩ := exists_subset_card_eq (show 2 ≤ D.card by omega)
        exact ⟨P, hp, h2, fun Q hq hf => (h ⟨Q, hq, hf⟩).elim⟩
    obtain ⟨P, hp, h2, hP⟩ := pick
    obtain ⟨σ, hσ, hmatch⟩ := ih (D := D \ P) (by rw [card_sdiff_of_subset hp]; omega)
    obtain ⟨τ, hτ, hpτ, hout⟩ := add_pair hp h2 hσ
    refine ⟨τ, hτ, ?_⟩
    intro Q hq hf v hv
    rcases hP Q hq hf with rfl | h
    · exact hpτ v hv
    · have sub : Q ⊆ D \ P := fun w hw =>
        mem_sdiff.mpr ⟨hq hw, disjoint_left.mp h hw⟩
      rw [hout v (disjoint_left.mp h hv)]
      exact hmatch Q sub hf v hv

/-- The involution exchanges the selected and unselected elements of any
invariant subset of the matching. -/
lemma twice_inter (hσ : PerfectMatching D σ) (ht : Transversal D σ B)
    (hp : P ⊆ D) (hinv : ∀ v ∈ P, σ v ∈ P) :
    2 * (B ∩ P).card = P.card := by
  have he : (P ∩ B).image σ = P \ B := by
    ext v
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨hwP, hwB⟩ := mem_inter.mp hw
      exact mem_sdiff.mpr ⟨hinv _ hwP, (ht.2 w (hp hwP)).mp hwB⟩
    · intro hv
      obtain ⟨hvP, hvB⟩ := mem_sdiff.mp hv
      refine mem_image.mpr ⟨σ v, mem_inter.mpr ⟨hinv _ hvP, ?_⟩, hσ.1 v⟩
      apply (ht.2 (σ v) (hp (hinv v hvP))).mpr
      rwa [hσ.1 v]
  have hc := card_sdiff_add_card_inter P B
  rw [← he, card_image_of_injective _ σ.injective, inter_comm P B] at hc
  omega

lemma triple (hσ : PerfectMatching D σ) (ht : Transversal D σ B)
    (hd : D.card = 6) : B.card = 3 := by
  have h := twice_inter hσ ht (Subset.refl D) (fun v => (HalfMatch.mem_partner hσ v).mpr)
  rw [inter_eq_left.mpr ht.1] at h
  omega

lemma transversal_compl (hσ : PerfectMatching D σ) (ht : Transversal D σ B) :
    Transversal D σ (D \ B) := by
  refine ⟨sdiff_subset, fun v hv => ?_⟩
  simp only [mem_sdiff, HalfMatch.mem_partner hσ v, hv, true_and, ht.2 v hv]

/-- It suffices to record the choices on any one transversal. -/
lemma transversal_ext {A C : Finset V} (hσ : PerfectMatching D σ)
    (ht : Transversal D σ B) (ha : Transversal D σ A) (hc : Transversal D σ C)
    (he : ∀ v ∈ B, v ∈ A ↔ v ∈ C) : A = C := by
  ext v
  by_cases hv : v ∈ D
  · by_cases hb : v ∈ B
    · exact he v hb
    · have hs : σ v ∈ B := by
        apply (ht.2 (σ v) ((HalfMatch.mem_partner hσ v).mpr hv)).mpr
        rwa [hσ.1 v]
      rw [ha.2 v hv, hc.2 v hv, he _ hs]
  · exact iff_of_false (fun h => hv (ha.1 h)) (fun h => hv (hc.1 h))

/-- Fix a terminal in a reference triple. The transversals containing this
terminal inject into the powerset of the other two members of the triple. -/
lemma at_most_four (hσ : PerfectMatching D σ) (ht : Transversal D σ B)
    (hd : D.card = 6) {t : V} (htB : t ∈ B) (X : Finset (Finset V))
    (hx : ∀ A ∈ X, Transversal D σ A ∧ t ∈ A) : X.card ≤ 4 := by
  let f := fun A : Finset V => A ∩ B.erase t
  have hinj : Set.InjOn f ↑X := by
    intro A hA C hC he
    obtain ⟨ha, hta⟩ := hx A hA
    obtain ⟨hc, htc⟩ := hx C hC
    apply transversal_ext hσ ht ha hc
    intro v hv
    by_cases hvt : v = t
    · subst v
      exact iff_of_true hta htc
    · have hm : v ∈ f A ↔ v ∈ f C := by rw [he]
      simpa [f, hv, hvt] using hm
  have hsub : X.image f ⊆ (B.erase t).powerset := by
    intro A hA
    obtain ⟨C, -, rfl⟩ := mem_image.mp hA
    exact mem_powerset.mpr inter_subset_right
  have hle := card_le_card hsub
  rw [card_image_iff.mpr hinj, card_powerset, card_erase_of_mem htB, triple hσ ht hd] at hle
  exact hle

end Net.Marks
end Networks
