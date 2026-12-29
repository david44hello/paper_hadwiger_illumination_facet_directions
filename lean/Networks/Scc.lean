-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Cuts
public import Networks.Condensation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Range

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net

set_option autoImplicit false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable (G : Net V E) {o u : E → Bool} {c : V → ℕ}

/-- A shore is closed precisely when no arc leaves it. -/
theorem closedShore_iff (ho : G.indeg o = c) (S : Finset V) :
    G.ClosedShore c S ↔ ∀ e, G.tail o e ∈ S → G.head o e ∈ S := by
  classical
  let A : Finset E := univ.filter fun e => G.head o e ∈ S
  let B : Finset E := univ.filter fun e => G.left e ∈ S ∨ G.right e ∈ S
  have hA (e : E) : e ∈ A ↔ G.head o e ∈ S := by
    simp [A]
  have hB (e : E) : e ∈ B ↔ G.head o e ∈ S ∨ G.tail o e ∈ S := by
    cases h : o e <;> simp [B, head, tail, h, or_comm]
  have hsub : A ⊆ B := by
    intro e he
    exact (hB e).mpr (Or.inl ((hA e).mp he))
  unfold ClosedShore
  rw [← ho, G.sum_indeg_on]
  change A.card = B.card ↔ _
  constructor
  · intro h e ht
    apply (hA e).mp
    rw [Finset.eq_of_subset_of_card_le hsub h.ge]
    exact (hB e).mpr (Or.inr ht)
  · intro h
    apply congrArg Finset.card
    refine Finset.Subset.antisymm hsub ?_
    intro e he
    exact (hA e).mpr (((hB e).mp he).elim id (h e))

/-- The label of a vertex records all closed shores containing it. -/
def shoreLabel (c : V → ℕ) (v : V) : Finset (Finset V) := by
  classical
  exact univ.filter fun S => G.ClosedShore c S ∧ v ∈ S

theorem mem_shoreLabel (c : V → ℕ) (v : V) (S : Finset V) :
    S ∈ G.shoreLabel c v ↔ G.ClosedShore c S ∧ v ∈ S := by
  classical
  simp [shoreLabel]

theorem shoreLabel_eq_iff (c : V → ℕ) (v w : V) :
    G.shoreLabel c v = G.shoreLabel c w ↔
      ∀ S, G.ClosedShore c S → (v ∈ S ↔ w ∈ S) := by
  simp only [Finset.ext_iff, mem_shoreLabel, and_congr_right_iff]

/-- Labels increase by inclusion along every realizing orientation. -/
theorem shoreLabel_subset (ho : G.indeg o = c) (e : E) :
    G.shoreLabel c (G.tail o e) ⊆ G.shoreLabel c (G.head o e) := by
  intro S hS
  rw [mem_shoreLabel] at hS ⊢
  exact ⟨hS.1, (G.closedShore_iff ho S).mp hS.1 e hS.2⟩

private theorem shoreLabel_eq_of_reverse (ho : G.indeg o = c) (e : E)
    (h : G.shoreLabel c (G.head o e) ⊆ G.shoreLabel c (G.tail o e)) :
    G.shoreLabel c (G.left e) = G.shoreLabel c (G.right e) := by
  have he := Finset.Subset.antisymm (G.shoreLabel_subset ho e) h
  cases hb : o e <;> simp [head, tail, hb] at he
  · exact he
  · exact he.symm

theorem shoreLabel_card_lt (ho : G.indeg o = c) (e : E)
    (he : G.shoreLabel c (G.left e) ≠ G.shoreLabel c (G.right e)) :
    (G.shoreLabel c (G.tail o e)).card <
      (G.shoreLabel c (G.head o e)).card := by
  apply Finset.card_lt_card
  exact ⟨G.shoreLabel_subset ho e, fun h => he (G.shoreLabel_eq_of_reverse ho e h)⟩

/-- An edge joining different labels has the same direction in every realization. -/
theorem shoreLabel_fixed (ho : G.indeg o = c) (hu : G.indeg u = c) (e : E)
    (he : G.shoreLabel c (G.left e) ≠ G.shoreLabel c (G.right e)) :
    u e = o e := by
  by_contra hne
  have hswap : G.tail u e = G.head o e ∧ G.head u e = G.tail o e := by
    cases h₁ : u e <;> cases h₂ : o e <;>
      simp [head, tail, h₁, h₂] at hne ⊢
  apply he
  apply G.shoreLabel_eq_of_reverse ho e
  rw [← hswap.1, ← hswap.2]
  exact G.shoreLabel_subset hu e

/-- If no internal arc leaves a set, adjoining all strict supersets of a
given label makes its part of the set into a closed shore. -/
private theorem closedShore_label_extension (ho : G.indeg o = c)
    (S : Finset V) (v : V)
    (hno : ¬ ∃ e, G.shoreLabel c (G.left e) = G.shoreLabel c (G.right e) ∧
      G.tail o e ∈ S ∧ G.head o e ∉ S) :
    G.ClosedShore c (univ.filter fun x =>
      G.shoreLabel c v ⊆ G.shoreLabel c x ∧
      (G.shoreLabel c x ⊆ G.shoreLabel c v → x ∈ S)) := by
  apply (G.closedShore_iff ho _).mpr
  intro e ht
  simp only [mem_filter, mem_univ, true_and] at ht ⊢
  have hs := G.shoreLabel_subset ho e
  refine ⟨Finset.Subset.trans ht.1 hs, ?_⟩
  intro hback
  have he := G.shoreLabel_eq_of_reverse ho e (Finset.Subset.trans hback ht.1)
  by_contra hh
  exact hno ⟨e, he, ht.2 (Finset.Subset.trans hs hback), hh⟩

/-- Every set splitting a label has an outgoing arc internal to a label. -/
theorem shoreLabel_inside (ho : G.indeg o = c) (S : Finset V)
    {v w : V} (hv : v ∈ S) (hw : w ∉ S)
    (hvw : G.shoreLabel c v = G.shoreLabel c w) :
    ∃ e, G.shoreLabel c (G.left e) = G.shoreLabel c (G.right e) ∧
      G.tail o e ∈ S ∧ G.head o e ∉ S := by
  by_contra hno
  let T : Finset V := univ.filter fun x =>
    G.shoreLabel c v ⊆ G.shoreLabel c x ∧
    (G.shoreLabel c x ⊆ G.shoreLabel c v → x ∈ S)
  have hT : G.ClosedShore c T := G.closedShore_label_extension ho S v hno
  have hvT : v ∈ T :=
    mem_filter.mpr ⟨mem_univ _, Finset.Subset.refl _, fun _ => hv⟩
  have hwT : w ∈ T := ((G.shoreLabel_eq_iff c v w).mp hvw T hT).mp hvT
  simp only [T, mem_filter, mem_univ, true_and] at hwT
  exact hw (hwT.2 (Finset.subset_of_eq hvw.symm))

/-- The strong components of a realizing orientation are determined by
the closed shores of its indegree vector. -/
theorem exists_components (ho : G.indeg o = c) :
    ∃ C : Type, Nonempty (Fintype C) ∧ ∃ q : V → C, G.Components q c o := by
  let q := Set.rangeFactorization (G.shoreLabel c)
  have hq (v w : V) :
      q v = q w ↔ G.shoreLabel c v = G.shoreLabel c w :=
    Set.rangeFactorization_eq_rangeFactorization_iff v w
  refine ⟨Set.range (G.shoreLabel c), ⟨inferInstance⟩, q, ?_⟩
  refine ⟨Set.rangeFactorization_surjective, ho, ?_, ?_, ?_, ?_⟩
  · intro v w
    exact (hq v w).trans (G.shoreLabel_eq_iff c v w)
  · intro u hu e he
    exact G.shoreLabel_fixed ho hu e (fun h => he ((hq _ _).mpr h))
  · intro S hS
    obtain ⟨v, hv, w, hw, hvw⟩ := hS
    obtain ⟨e, he, ht, hh⟩ :=
      G.shoreLabel_inside ho S hv hw ((hq v w).mp hvw)
    exact ⟨e, (hq _ _).mpr he, ht, hh⟩
  · refine ⟨fun a => a.val.card, ?_⟩
    intro e he
    exact G.shoreLabel_card_lt ho e (fun h => he ((hq _ _).mpr h))

end Net
end Networks
