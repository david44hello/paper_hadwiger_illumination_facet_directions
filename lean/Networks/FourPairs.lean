-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Hall
public import Networks.FourCount

/-! # The exceptional cut for a rounded pair -/
@[expose] public section
noncomputable section
open Finset

namespace Networks
namespace Net.Four

variable {V E : Type} [Fintype V] [DecidableEq V]
variable {b : V → ℝ} {a x y z : V} {S P : Finset V}

/-- Four terminals with total fractional part two. -/
structure Data (b : V → ℝ) : Prop where
  size : Fintype.card V = 4
  pos : ∀ v, 0 < frac b v
  mass : ∑ v, frac b v = 2

omit [DecidableEq V] in
lemma proper_of_card (d : Data b) (h : 0 < S.card) (h' : S.card < 4) : Proper S := by
  refine ⟨card_pos.mp h, ?_⟩
  rintro rfl
  simp [d.size] at h'

lemma frac_triple (d : Data b) (h : S.card = 3) : 1 < ∑ v ∈ S, frac b v := by
  have hc : Sᶜ.card = 1 := by rw [card_compl, h, d.size]
  obtain ⟨v,hv⟩ := card_eq_one.mp hc
  have hm := sum_add_sum_compl S (frac b)
  rw [hv, sum_singleton, d.mass] at hm
  have hu : frac b v < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (b v))
  linarith

omit [Fintype V] [DecidableEq V] in
lemma sum_decomp (b : V → ℝ) (S : Finset V) :
    (∑ v ∈ S, b v) = (↑(∑ v ∈ S, floorVec b v) : ℝ) + ∑ v ∈ S, frac b v := by
  simp [frac, sum_sub_distrib]

omit [Fintype V] in
lemma sum_rounded (b : V → ℝ) (P S : Finset V) :
    (∑ v ∈ S, rounded b P v) = (∑ v ∈ S, floorVec b v) + (S ∩ P).card := by
  simp [rounded, sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
lemma above {δ n k : ℕ} (h : (∑ v ∈ S, b v) + δ ≤ (n : ℝ))
    (hf : (k : ℝ) < ∑ v ∈ S, frac b v) :
    (∑ v ∈ S, floorVec b v) + k + 1 + δ ≤ n := by
  rw [sum_decomp] at h
  have hl : ((↑(∑ v ∈ S, floorVec b v) : ℝ) + k) + δ < n := by linarith
  have hl' : (∑ v ∈ S, floorVec b v) + k + δ < n := by exact_mod_cast hl
  omega

omit [DecidableEq V] in
lemma above_one (d : Data b) (hS : Proper S) {δ n : ℕ}
    (h : (∑ v ∈ S, b v) + δ ≤ (n : ℝ)) :
    (∑ v ∈ S, floorVec b v) + 1 + δ ≤ n := by
  have hp : 0 < ∑ v ∈ S, frac b v := sum_pos (fun v _ => d.pos v) hS.1
  simpa using above (k := 0) h (by simpa using hp)

lemma above_two (d : Data b) (hS : S.card = 3) {δ n : ℕ}
    (h : (∑ v ∈ S, b v) + δ ≤ (n : ℝ)) :
    (∑ v ∈ S, floorVec b v) + 2 + δ ≤ n := by
  simpa [Nat.add_assoc] using above (k := 1) h (by simpa using frac_triple d hS)

/-- On proper cuts other than P, rounding up at P costs no extra slack. -/
lemma other_cut (d : Data b) (hP : P.card = 2) (hS : Proper S) (hne : S ≠ P)
    {δ n : ℕ} (h : (∑ v ∈ S, b v) + δ ≤ (n : ℝ)) :
    (∑ v ∈ S, rounded b P v) + δ ≤ n := by
  rw [sum_rounded]
  have hle := card_le_card (inter_subset_right (s₁ := S) (s₂ := P))
  by_cases hsmall : (S ∩ P).card < 2
  · have := above_one d hS h
    omega
  have heq : S ∩ P = P := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hps : P ⊆ S := by rw [← heq]; exact inter_subset_left
  have hlo := card_lt_card (show P ⊂ S from ⟨hps, fun hsp => hne (Subset.antisymm hsp hps)⟩)
  have hhi := card_lt_card (show S ⊂ univ from
    ⟨subset_univ _, fun hs => hS.2 (Subset.antisymm (subset_univ _) hs)⟩)
  rw [card_univ, d.size] at hhi
  have := above_two d (show S.card = 3 by omega) h
  omega

def Need (b : V → ℝ) (F : Finset V → ℕ) (δ : ℕ) (P : Finset V) : Prop :=
  (∑ v ∈ P, rounded b P v) + δ ≤ F P

omit [Fintype V] in
lemma need_pair (b : V → ℝ) (F : Finset V → ℕ) (δ : ℕ) (hP : P.card = 2) :
    Need b F δ P ↔ (∑ v ∈ P, floorVec b v) + 2 + δ ≤ F P := by
  simp [Need, sum_rounded, hP]

omit [Fintype V] in
lemma pair_card (h : a ≠ x) : ({a,x} : Finset V).card = 2 := by simp [h]

/-- Either of two distinct pairs through a given vertex passes its exceptional
cut. The same argument applies to the capacity and to the allowed count. -/
lemma either_need (d : Data b) (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y)
    (F : Finset V → ℕ) (δ : ℕ)
    (lower : ∀ S, Proper S → (∑ v ∈ S, b v) + δ ≤ (F S : ℝ))
    (submod : ∀ S T, F (S ∪ T) + F (S ∩ T) ≤ F S + F T) :
    Need b F δ {a,x} ∨ Need b F δ {a,y} := by
  let P : Finset V := {a,x}
  let Q : Finset V := {a,y}
  have hu : (P ∪ Q).card = 3 := by simp [P,Q,hax,hay,hxy]
  have hi : (P ∩ Q).card = 1 := by
    have := card_union_add_card_inter P Q
    have hP : P.card = 2 := pair_card hax
    have hQ : Q.card = 2 := pair_card hay
    omega
  have h₁ := above_one d (proper_of_card d (S := P ∩ Q) (by omega) (by omega))
    (lower _ (proper_of_card d (by omega) (by omega)))
  have h₂ := above_two d hu (lower _ (proper_of_card d (by omega) (by omega)))
  have h₃ : (∑ v ∈ P ∪ Q, floorVec b v) + (∑ v ∈ P ∩ Q, floorVec b v) =
      (∑ v ∈ P, floorVec b v) + ∑ v ∈ Q, floorVec b v := sum_union_inter
  have h₄ := submod P Q
  rw [need_pair b F δ (pair_card hax), need_pair b F δ (pair_card hay)]
  change (∑ v ∈ P, floorVec b v) + 2 + δ ≤ F P ∨
    (∑ v ∈ Q, floorVec b v) + 2 + δ ≤ F Q
  omega

variable [Fintype E] [DecidableEq E] {G : Net V E} {p : E → ℝ}

lemma total_pair (hv : G.Valid b) (d : Data b) (hP : P.card = 2) :
    (∑ v, rounded b P v) = Fintype.card E := by
  have h := sum_decomp b univ
  rw [d.mass, G.sum_demands hv] at h
  rw [sum_rounded, univ_inter, hP]
  exact_mod_cast h.symm

lemma usable_pair (hv : G.Valid b) (d : Data b) (hP : P.card = 2)
    (h : Need b G.capacity 1 P) : G.Usable (rounded b P) := by
  intro S hs
  by_cases he : S = P
  · subst S
    exact h
  exact other_cut d hP hs he (δ := 1) (by simpa using G.cut_lower hv S hs)

lemma realizes_pair (hv : G.Valid b) (d : Data b) (hP : P.card = 2)
    (hp : p ∈ G.body b) (h : Need b (G.allowed p) 0 P) : G.Realizes (rounded b P) p := by
  have ht := total_pair hv d hP
  apply (G.hall _ _ ht).mpr
  intro S
  by_cases he : S = P
  · subst S
    exact h
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  by_cases hu : S = univ
  · subst S
    rw [ht]
    have hh := G.allowed_lower hp univ
    rw [G.sum_demands hv] at hh
    exact_mod_cast hh
  exact other_cut d hP ⟨hs,hu⟩ he (δ := 0) (by simpa using G.allowed_lower hp S)

lemma either_usable (hv : G.Valid b) (d : Data b) (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) :
    G.Usable (rounded b {a,x}) ∨ G.Usable (rounded b {a,y}) :=
  (either_need d hax hay hxy G.capacity 1 (by simpa using G.cut_lower hv)
    G.capacity_submodular).imp (usable_pair hv d (pair_card hax)) (usable_pair hv d (pair_card hay))

lemma either_realizes (hv : G.Valid b) (d : Data b) (hax : a ≠ x) (hay : a ≠ y)
    (hxy : x ≠ y) (hp : p ∈ G.body b) :
    G.Realizes (rounded b {a,x}) p ∨ G.Realizes (rounded b {a,y}) p :=
  (either_need d hax hay hxy (G.allowed p) 0
    (fun S _ => by simpa using G.allowed_lower hp S) (G.allowed_submodular p)).imp
      (realizes_pair hv d (pair_card hax) hp) (realizes_pair hv d (pair_card hay) hp)

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma add_cards {A B C : Finset E} (ha : A ⊆ C) (hb : B ⊆ C)
    (hd : ∀ e ∈ A, e ∈ B → False) : A.card + B.card ≤ C.card := by
  have hd' : Disjoint A B := disjoint_left.mpr (fun {e} he => hd e he)
  rw [← card_union_of_disjoint hd']
  exact card_le_card (union_subset ha hb)

lemma singleton_capacity (hv : G.Valid b) (d : Data b) (v : V) :
    floorVec b v + 1 + 1 ≤ G.capacity {v} := by
  have hs : Proper ({v} : Finset V) := proper_of_card d (by simp) (by simp)
  simpa using above_one d hs (δ := 1) (n := G.capacity {v}) (by simpa using G.cut_lower hv _ hs)

lemma singleton_allowed (d : Data b) (hp : p ∈ G.body b) (v : V) :
    floorVec b v + 1 ≤ G.allowed p {v} := by
  have hs : Proper ({v} : Finset V) := proper_of_card d (by simp) (by simp)
  simpa using above_one d hs (δ := 0) (n := G.allowed p {v}) (by simpa using G.allowed_lower hp {v})

lemma nonadjacent (hv : G.Valid b) (d : Data b) (hax : a ≠ x) (hn : ¬ ∃ e, Link G a x e) :
    G.Usable (rounded b {a,x}) ∧ ∀ p ∈ G.body b, G.Realizes (rounded b {a,x}) p := by
  have hab : G.capacity {a} + G.capacity {x} ≤ G.capacity {a,x} := by
    unfold capacity
    apply add_cards
    · intro e he
      simp at he ⊢
      grind
    · intro e he
      simp at he ⊢
      grind
    · intro e h₁ h₂
      simp at h₁ h₂
      exact hn ⟨e, by grind [Link]⟩
  constructor
  · apply usable_pair hv d (pair_card hax)
    rw [need_pair _ _ _ (pair_card hax)]
    simp only [sum_insert (show a ∉ ({x} : Finset V) by simp [hax]), sum_singleton]
    have := singleton_capacity hv d a
    have := singleton_capacity hv d x
    omega
  intro p hp
  have hac : G.allowed p {a} + G.allowed p {x} ≤ G.allowed p {a,x} := by
    unfold allowed
    apply add_cards
    · intro e he
      simp at he ⊢
      grind
    · intro e he
      simp at he ⊢
      grind
    · intro e h₁ h₂
      simp at h₁ h₂
      exact hn ⟨e, by grind [Link]⟩
  apply realizes_pair hv d (pair_card hax) hp
  rw [need_pair _ _ _ (pair_card hax)]
  simp only [sum_insert (show a ∉ ({x} : Finset V) by simp [hax]), sum_singleton]
  have := singleton_allowed d hp a
  have := singleton_allowed d hp x
  omega

/-- If P = {a,x} fails, every respecting orientation for Q = {a,y} has
an ax edge directed to a. Otherwise its heads at a and the allowed edges
at x are disjoint, and together they already satisfy the cut for P. -/
lemma must_point_to_a (hv : G.Valid b) (d : Data b) (hax : a ≠ x)
    (hp : p ∈ G.body b) (hfail : ¬ G.Realizes (rounded b {a,x}) p)
    {o : E → Bool} (ho : G.indeg o = rounded b {a,y}) (hr : Respects o p) :
    ∃ e, Link G a x e ∧ G.head o e = a := by
  by_contra hn
  have hdis : G.indeg o a + G.allowed p {x} ≤ G.allowed p {a,x} := by
    unfold indeg allowed
    apply add_cards
    · intro e he
      have h := hr e
      cases hbit : o e <;> simp [head,hbit] at he h ⊢ <;> grind
    · intro e he
      simp at he ⊢
      grind
    · intro e he hx
      have hh := (mem_filter.mp he).2
      apply hn
      refine ⟨e,?_,hh⟩
      cases hbit : o e <;> simp [head,hbit] at hh hx <;> grind [Link]
  have ha : G.indeg o a = floorVec b a + 1 := by rw [ho]; simp [rounded]
  have hx := singleton_allowed d hp x
  apply hfail
  apply realizes_pair hv d (pair_card hax) hp
  rw [need_pair _ _ _ (pair_card hax)]
  simp only [sum_insert (show a ∉ ({x} : Finset V) by simp [hax]), sum_singleton]
  omega

lemma two_usable (hv : G.Valid b) (d : Data b) :
    ∃ a x y z : V, a ≠ x ∧ a ≠ y ∧ x ≠ y ∧ a ≠ z ∧ x ≠ z ∧ y ≠ z ∧
      G.Usable (rounded b {a,x}) ∧ G.Usable (rounded b {a,y}) := by
  let f := Fintype.equivFinOfCardEq d.size
  let a := f.symm 0
  let x := f.symm 1
  let y := f.symm 2
  let z := f.symm 3
  have hax : a ≠ x := f.symm.injective.ne (by decide)
  have hay : a ≠ y := f.symm.injective.ne (by decide)
  have hxy : x ≠ y := f.symm.injective.ne (by decide)
  have haz : a ≠ z := f.symm.injective.ne (by decide)
  have hxz : x ≠ z := f.symm.injective.ne (by decide)
  have hyz : y ≠ z := f.symm.injective.ne (by decide)
  by_cases hu : G.Usable (rounded b {a,x})
  · rcases either_usable hv d hay haz hyz with hy | hz
    · exact ⟨a,x,y,z,hax,hay,hxy,haz,hxz,hyz,hu,hy⟩
    · exact ⟨a,x,z,y,hax,haz,hxz,hay,hxy,hyz.symm,hu,hz⟩
  exact ⟨a,y,z,x,hay,haz,hyz,hax,hxy.symm,hxz.symm,
    (either_usable hv d hax hay hxy).resolve_left hu,
    (either_usable hv d hax haz hxz).resolve_left hu⟩

end Net.Four
end Networks
