-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Statements
public import Networks.Common
public import Networks.Marks
public import Networks.Blocks
public import Networks.Condensation
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Option
public import Mathlib.Logic.Equiv.Sum

/-! # Six vertices with six half-integral totals (§5) -/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open Finset

variable {V E : Type} {G : Net V E}

namespace SixShape

/-- Two missing edges with four distinct endpoints. -/
def TwoMissing (G : Net V E) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ ¬ G.Adj a b ∧ c ≠ d ∧ ¬ G.Adj c d ∧
    c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b

/-- If the missing edges intersect pairwise, they either share one vertex
or form a triangle. In the second case every vertex outside it is universal. -/
lemma classify [DecidableEq V] (v : V) (hm : ¬ TwoMissing G) :
    (∃ u, ∀ x y, x ≠ u → y ≠ u → x ≠ y → G.Adj x y) ∨
    ∃ T : Finset V, T.card = 3 ∧ ∀ x y, x ∉ T → x ≠ y → G.Adj x y := by
  by_cases hstar : ∃ u, ∀ x y, x ≠ u → y ≠ u → x ≠ y → G.Adj x y
  · exact Or.inl hstar
  right
  push Not at hstar
  -- A missing edge avoiding a must meet the missing edge ab at b.
  have other (a b : V) (hab : a ≠ b) (nab : ¬ G.Adj a b) :
      ∃ c, c ≠ a ∧ c ≠ b ∧ ¬ G.Adj b c := by
    obtain ⟨x, y, hxa, hya, hxy, nxy⟩ := hstar a
    by_cases hxb : x = b
    · subst x
      exact ⟨y, hya, hxy.symm, nxy⟩
    by_cases hyb : y = b
    · subst y
      exact ⟨x, hxa, hxb, fun h => nxy h.symm⟩
    exact (hm ⟨a, b, x, y, hab, nab, hxy, nxy, hxa, hxb, hya, hyb⟩).elim
  obtain ⟨a, b, _, _, hab, nab⟩ := hstar v
  obtain ⟨c, hca, hcb, nbc⟩ := other a b hab nab
  obtain ⟨d, hdb, hda, nad⟩ := other b a hab.symm (fun h => nab h.symm)
  have hdc : d = c := by
    by_contra hne
    exact hm ⟨b, c, a, d, hcb.symm, nbc, hda.symm, nad, hab, hca.symm, hdb, hne⟩
  subst d
  refine ⟨{a, b, c}, card_eq_three.mpr ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩, ?_⟩
  intro x y hx hxy
  simp only [mem_insert, mem_singleton, not_or] at hx
  obtain ⟨hxa, hxb, hxc⟩ := hx
  by_contra nxy
  by_cases hya : y = a
  · subst y
    exact hm ⟨b, c, x, a, hcb.symm, nbc, hxy, nxy, hxb, hxc, hab, hca.symm⟩
  by_cases hyb : y = b
  · subst y
    exact hm ⟨a, c, x, b, hca.symm, nad, hxy, nxy, hxa, hxc, hab.symm, hcb.symm⟩
  exact hm ⟨a, b, x, y, hab, nab, hxy, nxy, hxa, hxb, hya, hyb⟩

variable [Fintype V] [DecidableEq V]

/-- The three universal vertices label the left summand. -/
lemma label_triangle (hn : Fintype.card V = 6) {T : Finset V} (ht : T.card = 3)
    (hu : ∀ x y, x ∉ T → x ≠ y → G.Adj x y) :
    ∃ f : (Fin 3 ⊕ Fin 3) ≃ V,
      (∀ i j, i ≠ j → G.Adj (f (.inl i)) (f (.inl j))) ∧
      (∀ i j, G.Adj (f (.inl i)) (f (.inr j))) := by
  have hright : Fintype.card {v : V // v ∈ T} = 3 := (Fintype.card_coe _).trans ht
  have hleft : Fintype.card {v : V // v ∉ T} = 3 := by
    rw [Fintype.card_subtype_compl (fun v => v ∈ T), hright, hn]
  let l := (Fintype.equivFinOfCardEq hleft).symm
  let r := (Fintype.equivFinOfCardEq hright).symm
  let f := (l.sumCongr r).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨f, fun i j hij => hu _ _ (l i).property ?_, fun i j => hu _ _ (l i).property ?_⟩
  · exact f.injective.ne (fun h => hij (Sum.inl.inj h))
  · exact f.injective.ne (by simp)

/-- Label the center of the missing star by `none`. This includes the case
where the graph is complete. -/
lemma label_five (hn : Fintype.card V = 6) {u : V}
    (hc : ∀ x y, x ≠ u → y ≠ u → x ≠ y → G.Adj x y) :
    ∃ f : Option (Fin 5) ≃ V, ∀ i j, i ≠ j → G.Adj (f (some i)) (f (some j)) := by
  have hcard : Fintype.card {v : V // v ≠ u} = 5 := by
    rw [Fintype.card_subtype_compl (· = u), Fintype.card_subtype_eq, hn]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let f := e.optionCongr.trans (Equiv.optionSubtypeNe u)
  refine ⟨f, fun i j hij => hc _ _ (e i).property (e j).property ?_⟩
  exact f.injective.ne (fun h => hij (Option.some.inj h))

/-- The cut at the sixth vertex supplies an edge. Its neighbor is either
unique or can be paired with a second, distinct neighbor in the five. -/
lemma neighbors [Fintype E] (hl : G.Loopless) (htr : G.TripleCut) (f : Option (Fin 5) ≃ V) :
    (∃ i j, i ≠ j ∧ G.Adj (f none) (f (some i)) ∧ G.Adj (f none) (f (some j))) ∨
    ∃ v, f none ≠ v ∧ ∀ w, G.Adj (f none) w → w = v := by
  have hp : Proper {f none} := by
    refine ⟨singleton_nonempty _, fun h => ?_⟩
    have hmem : f (some 0) ∈ ({f none} : Finset V) := by rw [h]; exact mem_univ _
    simpa using f.injective (mem_singleton.mp hmem)
  obtain ⟨e, he⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (htr _ hp))
  have hcross := (mem_filter.mp he).2
  simp only [mem_singleton] at hcross
  have hn : ∃ v, G.Adj (f none) v := by
    by_cases h : G.left e = f none
    · exact ⟨G.right e, e, Or.inl ⟨h, rfl⟩⟩
    have hr : G.right e = f none := by by_contra h'; exact hcross (iff_of_false h h')
    exact ⟨G.left e, e, Or.inr ⟨rfl, hr⟩⟩
  have index {v} (hv : G.Adj (f none) v) : ∃ i, f (some i) = v := by
    obtain ⟨_ | i, rfl⟩ := f.surjective v
    · obtain ⟨a, ha | ha⟩ := hv <;> exact (hl a (ha.1.trans ha.2.symm)).elim
    · exact ⟨i, rfl⟩
  obtain ⟨v, hv⟩ := hn
  obtain ⟨i, rfl⟩ := index hv
  by_cases hu : ∀ w, G.Adj (f none) w → w = f (some i)
  · exact Or.inr ⟨_, f.injective.ne (by simp), hu⟩
  push Not at hu
  obtain ⟨w, hw, hne⟩ := hu
  obtain ⟨j, rfl⟩ := index hw
  exact Or.inl ⟨j, i, fun h => hne (congrArg (fun k => f (some k)) h), hw, hv⟩

/-- A missing edge separates its endpoints after deleting the other terminals. -/
lemma disconnected {u v : V} (hne : u ≠ v) (hmiss : ¬ G.Adj u v) :
    G.TerminalDisconnected univ {u, v} := by
  refine ⟨subset_univ _, {u}, ⟨u, by simp⟩, ⟨v, by simp [hne.symm]⟩, ?_⟩
  intro e he
  by_contra h
  apply hmiss
  refine ⟨e, ?_⟩
  simp only [Crosses, mem_singleton] at he
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at h
  grind

variable [Fintype E] {b : V → ℝ}

/-- The two edges leave precisely two vertices for the alternative extensions. -/
lemma of_two_missing (hv : G.Valid b) (hn : Fintype.card V = 6)
    (ht : terminals b = univ) (hh : ∀ v, frac b v = 1 / 2)
    (hext : ∀ A B x y, G.ExtensionsClaim b 3 A B x y) (hm : TwoMissing G) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨u, v, w, z, huv, hm₁, hwz, hm₂, hwu, hwv, hzu, hzv⟩ := hm
  let A : Finset V := {u, v}
  let B : Finset V := {w, z}
  have ha : A.card = 2 := card_pair_eq_two_iff.mpr huv
  have hb : B.card = 2 := card_pair_eq_two_iff.mpr hwz
  have hd : Disjoint A B := by
    rw [disjoint_comm]
    simp [A, B, disjoint_left, hwu, hwv, hzu, hzv]
  have hc : (A ∪ B)ᶜ.card = 2 := by
    rw [card_compl, card_union_of_disjoint hd, ha, hb, hn]
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.mp hc
  have hx : x ∉ A ∪ B := mem_compl.mp (by rw [he]; simp)
  have hy : y ∉ A ∪ B := mem_compl.mp (by rw [he]; simp)
  have hpart : terminals b = insert x (insert y (A ∪ B)) := by
    rw [ht, ← singleton_union y, ← insert_union, ← he, union_comm, union_compl]
  refine hext A B x y hv ?_ hpart hd hx hy hxy (by omega) ?_ ?_ ?_ ?_
  · norm_num [hh, hn]
  · norm_num [hh, ha]
  · norm_num [hh, hb]
  · intro _
    rw [ht]
    exact disconnected huv hm₁
  · intro _
    rw [ht]
    exact disconnected hwz hm₂

/-- With the four usable demands, strict quarter bounds give a strict cover. -/
lemma of_quarter [DecidableEq E] (hv : G.Valid b) (hd : (terminals b).card = 6)
    (hh : ∀ v, frac b v = 1 / 2) (hq : ∀ c, 4 * G.count c < 2 ^ G.dim) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨R, hr, hu, hs⟩ := hv.four_usable_six hd (fun v _ => hh v)
  let c : ↥R → V → ℕ := fun i => rounded b i.val
  have hcov : ∀ p ∈ G.body b, ∃ i, G.Realizes (c i) p := by
    intro p hp
    obtain ⟨B, hB, h⟩ := hs p hp
    exact ⟨⟨B, hB⟩, h⟩
  obtain ⟨p, hp⟩ := G.valid_nonempty hv
  obtain ⟨i, _⟩ := hcov p hp
  apply hv.of_strict
  refine lt_of_le_of_lt (G.cover_bound hv c (fun j => hu _ j.property) hcov) ?_
  have hsum : 4 * (∑ j, G.count (c j)) < 4 * 2 ^ G.dim := calc
    _ = ∑ j, 4 * G.count (c j) := mul_sum _ _ _
    _ < ∑ _j : ↥R, 2 ^ G.dim :=
      sum_lt_sum_of_nonempty ⟨i, mem_univ _⟩ (fun j _ => hq (c j))
    _ = R.card * 2 ^ G.dim := by simp
    _ ≤ 4 * 2 ^ G.dim := Nat.mul_le_mul_right _ hr
  omega

end SixShape

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {b : V → ℝ}

/-- Section 5, six halves. The extension theorem, the two strict counting
bounds and the single-neighbor reduction suffice under the triple-cut hypothesis. -/
theorem Valid.six_halves (hv : G.Valid b) (hn : Fintype.card V = 6)
    (ht : terminals b = univ) (hh : ∀ v, frac b v = 1 / 2) (htr : G.TripleCut)
    (hext : ∀ A B x y, G.ExtensionsClaim b 3 A B x y)
    (hjoin : ∀ f : (Fin 3 ⊕ Fin 3) ≃ V,
      (∀ i j, i ≠ j → G.Adj (f (.inl i)) (f (.inl j))) →
      (∀ i j, G.Adj (f (.inl i)) (f (.inr j))) →
      ∀ c, 4 * G.count c < 2 ^ G.dim)
    (hfive : ∀ f : Option (Fin 5) ≃ V,
      (∀ i j, i ≠ j → G.Adj (f (some i)) (f (some j))) →
      (∃ i j, i ≠ j ∧ G.Adj (f none) (f (some i)) ∧ G.Adj (f none) (f (some j))) →
      ∀ c, 4 * G.count c < 2 ^ G.dim)
    (hleaf : ∀ u v : V, u ≠ v → (∀ w, G.Adj u w → w = v) → Hadwiger (G.body b) G.dim) :
    Hadwiger (G.body b) G.dim := by
  by_cases hm : SixShape.TwoMissing G
  · exact SixShape.of_two_missing hv hn ht hh hext hm
  have hd : (terminals b).card = 6 := by rw [ht, card_univ, hn]
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  rcases SixShape.classify v hm with ⟨u, hc⟩ | ⟨T, hT, hu⟩
  · obtain ⟨f, hf⟩ := SixShape.label_five hn hc
    rcases SixShape.neighbors hv.2.2.1 htr f with htwo | ⟨w, hne, hw⟩
    · exact SixShape.of_quarter hv hd hh (hfive f hf htwo)
    · exact hleaf _ w hne hw
  · obtain ⟨f, hf, hcross⟩ := SixShape.label_triangle hn hT hu
    exact SixShape.of_quarter hv hd hh (hjoin f hf hcross)

end Net
end Networks
