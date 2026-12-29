-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Circular
public import Networks.FourCount
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-! # A triangle joined to three further vertices (§5)

Fix the three spokes between triangle vertex A and the outside vertices.
Each of these four vertices now has a prescribed number of heads on its
two edges to B and C. Only pairs needing one head have a choice. Those
choices and the edge BC are bits with fixed sum at B.

For n available bits, the middle binomial coefficient bounds the count.
Adding these bounds over the eight spoke patterns gives at most 30
completions on the selected twelve edges, improving the bound of 31.
-/

@[expose] public section
noncomputable section
open Finset
namespace Networks
namespace Net.JoinCount

open Four
set_option autoImplicit false

private def peak (n : ℕ) := n.choose (n / 2)

/-- The bits off S are fixed, so the ones in S form a fixed-size subset. -/
private lemma fixed_sum {α ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Finset α) (S : Finset ι) (p : α → ι → Bool) (m : ℕ)
    (hinj : Set.InjOn p ↑L)
    (hsum : ∀ o ∈ L, (∑ i, bit (p o i)) = m)
    (hoff : ∀ o ∈ L, ∀ q ∈ L, ∀ i ∉ S, p o i = p q i) :
    L.card ≤ peak S.card := by
  obtain h | ⟨r, hr⟩ := L.eq_empty_or_nonempty
  · simp [h]
  let ones (o : α) := S.filter fun i => p o i
  let k := ∑ i ∈ S, bit (p r i)
  have hk (o) (ho : o ∈ L) : (ones o).card = k := by
    have he : (∑ i ∈ Sᶜ, bit (p o i)) = ∑ i ∈ Sᶜ, bit (p r i) :=
      sum_congr rfl fun i hi => congrArg bit (hoff o ho r hr i (mem_compl.mp hi))
    have hs := (hsum o ho).trans (hsum r hr).symm
    rw [← sum_add_sum_compl S, ← sum_add_sum_compl S (fun i => bit (p r i)), he] at hs
    simpa only [ones, card_filter, bit, k] using Nat.add_right_cancel hs
  refine le_trans (b := (S.powersetCard k).card) ?_ ?_
  · apply card_le_card_of_injOn ones
    · exact fun o ho => mem_powersetCard.mpr ⟨filter_subset _ _, hk o ho⟩
    · intro o ho q hq he
      apply hinj ho hq
      funext i
      by_cases hi : i ∈ S
      · have hiff : i ∈ ones o ↔ i ∈ ones q := he ▸ Iff.rfl
        simpa [ones, hi] using hiff
      · exact hoff o ho q hq i hi
  · rw [card_powersetCard]
    exact Nat.choose_le_middle _ _

private abbrev PairIdx := Option (Fin 3)
private abbrev Slot := Option PairIdx

private def pack (x : Fin 3 → Bool) : Tri := (x 0, x 1, x 2)
private def coord (x : Tri) : Fin 3 → Bool := ![x.1, x.2.1, x.2.2]

private lemma coord_pack (x : Fin 3 → Bool) (i : Fin 3) :
    coord (pack x) i = x i := by
  fin_cases i <;> rfl

private def weight (x : Tri) := bit x.1 + bit x.2.1 + bit x.2.2

private lemma weight_le (x : Tri) : weight x ≤ 3 := by
  obtain ⟨i,j,k⟩ := x
  cases i <;> cases j <;> cases k <;> decide

/-- Slot none is BC. The next slot is the pair at A. The other three
are the outside pairs. If an outside demand is 1, its pair can split
only when the corresponding spoke points to A. For any other demand,
a split requires the opposite spoke direction. -/
private def enabled (a : ℕ) (t x : Tri) : Slot → Bool
  | none => true
  | some none => decide (a = weight x + 1)
  | some (some i) => coord x i == coord t i

private def free (a : ℕ) (t x : Tri) : Finset Slot :=
  univ.filter fun i => enabled a t x i

/-- A pattern contributes nothing if A cannot reach its required indegree.
Otherwise count the BC bit and all pairs that could split. -/
private def budget (a : ℕ) (t x : Tri) :=
  if weight x ≤ a ∧ a ≤ weight x + 2 then peak (free a t x).card else 0

private lemma free_card (a : ℕ) (t x : Tri) :
    (free a t x).card = 1 + (bit (decide (a = weight x + 1)) +
      (bit (x.1 == t.1) + bit (x.2.1 == t.2.1) + bit (x.2.2 == t.2.2))) := by
  rw [free, Finset.card_filter, Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_three]
  rfl

/-- Six possible demands at A and eight masks of outside demands.
Each sum has just eight terms, one per spoke pattern. -/
private lemma budget_sum (a : ℕ) (ha : a ≤ 5) (t : Tri) :
    (∑ x, budget a t x) ≤ 30 := by
  simp only [Tri, Fintype.sum_prod_type, Fintype.sum_bool, budget, free_card]
  obtain ⟨i,j,k⟩ := t
  interval_cases a <;> cases i <;> cases j <;> cases k <;> decide

/-- Heads coming from the three fixed spokes. -/
private def supply (x : Tri) : PairIdx → ℕ
  | none => weight x
  | some i => bit (!coord x i)

private def mask (d : PairIdx → ℕ) : Tri := pack fun i => decide (d (some i) = 1)

private lemma split_mem (d : PairIdx → ℕ) (x : Tri) (j : PairIdx)
    (h : d j = supply x j + 1) :
    some j ∈ free (d none) (mask d) x := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  cases j with
  | none => exact decide_eq_true h
  | some i =>
    simp only [enabled, mask, coord_pack]
    cases hx : coord x i <;> simp [supply, hx, bit] at h <;> simp [h]

private lemma forced_pair {s n : ℕ} {u v u' v' : Bool}
    (h : n = s + bit (!u) + bit (!v))
    (h' : n = s + bit (!u') + bit (!v')) (hne : n ≠ s + 1) :
    u = u' := by
  cases u <;> cases u' <;> cases v <;> cases v' <;> simp [bit] at * <;> omega

private lemma range_A {x : Tri} {a : ℕ} {u v : Bool}
    (h : a = weight x + bit (!u) + bit (!v)) :
    weight x ≤ a ∧ a ≤ weight x + 2 := by
  cases u <;> cases v <;> simp [bit] at h <;> omega

/-- The orientation is recorded by x (spokes), y (edges incident to B)
and z (the four remaining edges to C). The pair totals determine z from
x and y. They also force all the y bits outside the indicated free set. -/
private lemma core_bound {α : Type} (L : Finset α)
    (x : α → Tri) (y : α → Slot → Bool) (z : α → PairIdx → Bool)
    (d : PairIdx → ℕ) (b : ℕ)
    (hinj : ∀ o ∈ L, ∀ q ∈ L, x o = x q → y o = y q → z o = z q → o = q)
    (hp : ∀ o ∈ L, ∀ j, d j = supply (x o) j + bit (!y o (some j)) + bit (!z o j))
    (hb : ∀ o ∈ L, (∑ i, bit (y o i)) = b) : L.card ≤ 30 := by
  obtain he | ⟨r,hr⟩ := L.eq_empty_or_nonempty
  · simp [he]
  have ha : d none ≤ 5 := by
    have := (range_A (x := x r) (hp r hr none)).2
    have := weight_le (x r)
    omega
  let fiber (w : Tri) := L.filter fun o => x o = w
  have total : L.card = ∑ w, (fiber w).card :=
    card_eq_sum_card_fiberwise (f := x) (fun _ _ => mem_univ _)
  rw [total]
  refine le_trans ?_ (budget_sum _ ha (mask d))
  apply sum_le_sum
  intro w _
  obtain hw | ⟨u,hu⟩ := (fiber w).eq_empty_or_nonempty
  · simp [hw]
  have pair (o) (ho : o ∈ fiber w) (j) :
      d j = supply w j + bit (!y o (some j)) + bit (!z o j) := by
    obtain ⟨ho,hx⟩ := mem_filter.mp ho
    rw [← hx]
    exact hp o ho j
  rw [budget, ite_eq_left (range_A (x := w) (pair u hu none))]
  apply fixed_sum _ _ y b
  · intro o ho q hq hy
    obtain ⟨hol,ho'⟩ := mem_filter.mp ho
    obtain ⟨hql,hq'⟩ := mem_filter.mp hq
    apply hinj o hol q hql (ho'.trans hq'.symm) hy
    funext j
    have he := (pair o ho j).symm.trans (pair q hq j)
    rw [hy] at he
    have hz := Nat.add_left_cancel he
    have hin : ∀ i j : Bool, bit (!i) = bit (!j) → i = j := by decide
    exact hin _ _ hz
  · exact fun o ho => hb o (mem_filter.mp ho).1
  · intro o ho q hq i hi
    cases i with
    | none => exact (hi (mem_filter.mpr ⟨mem_univ _, rfl⟩)).elim
    | some j =>
      exact forced_pair (pair o ho j) (pair q hq j)
        (fun h => hi (split_mem d w j h))

/- The first summand indexes the three spokes, the second the five
edges at B, and the last the other four edges at C. -/
private abbrev Idx := Fin 3 ⊕ Slot ⊕ PairIdx
private abbrev Label := Fin 3 ⊕ Fin 3

private def vertex : PairIdx → Label
  | none => .inl 0
  | some i => .inr i

private def first : Idx → Label
  | .inl _ => .inl 0
  | .inr (.inl _) => .inl 1
  | .inr (.inr _) => .inl 2

private def second : Idx → Label
  | .inl i => .inr i
  | .inr (.inl none) => .inl 2
  | .inr (.inl (some j)) => vertex j
  | .inr (.inr j) => vertex j

private lemma endpoints_ne : ∀ i, first i ≠ second i := by decide

private lemma endpoints_inj : ∀ i k,
    ((first i = first k ∧ second i = second k) ∨
     (first i = second k ∧ second i = first k)) → i = k := by decide

private def score (p : Idx → Bool) (v : Label) : ℕ :=
  ∑ i, if first i = v then bit (p i)
    else if second i = v then bit (!p i) else 0

private def spokes (p : Idx → Bool) := pack fun i => p (.inl i)
private def rowB (p : Idx → Bool) (i : Slot) := p (.inr (.inl i))
private def rowC (p : Idx → Bool) (j : PairIdx) := p (.inr (.inr j))

private lemma score_pair (p : Idx → Bool) (j : PairIdx) :
    score p (vertex j) =
      supply (spokes p) j + bit (!rowB p (some j)) + bit (!rowC p j) := by
  cases j with
  | none =>
    simp [score, Fintype.sum_sum_type, Fintype.sum_option, first, second, vertex,
      supply, spokes, weight, pack, Fin.sum_univ_three, rowB, rowC, Nat.add_assoc]
  | some i =>
    simp [score, Fintype.sum_sum_type, Fintype.sum_option, first, second, vertex,
      supply, spokes, coord_pack, rowB, rowC, Nat.add_assoc]

private lemma score_B (p : Idx → Bool) :
    score p (.inl 1) = ∑ i, bit (rowB p i) := by
  simp [score, Fintype.sum_sum_type, Fintype.sum_option, first, second, vertex, rowB]

private lemma code_inj {p q : Idx → Bool} (hx : spokes p = spokes q)
    (hy : rowB p = rowB q) (hz : rowC p = rowC q) : p = q := by
  funext i
  rcases i with i | i | i
  · simpa only [spokes, coord_pack] using congrFun (congrArg coord hx) i
  · exact congrFun hy i
  · exact congrFun hz i

variable {V E : Type} {G : Net V E} {f : (Fin 3 ⊕ Fin 3) ≃ V}

private lemma select (f : Label ≃ V)
    (ht : ∀ i j, i ≠ j → G.Adj (f (.inl i)) (f (.inl j)))
    (hj : ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) :
    ∃ e : Idx → E, ∀ i, Link G (f (first i)) (f (second i)) (e i) := by
  have adj (i : Idx) : G.Adj (f (first i)) (f (second i)) := by
    rcases i with i | (_ | (_ | i)) | (_ | i)
    · exact hj 0 i
    · exact ht 1 2 (by decide)
    · exact ht 1 0 (by decide)
    · exact hj 1 i
    · exact ht 2 0 (by decide)
    · exact hj 2 i
  exact Classical.axiomOfChoice adj

private lemma edge_inj {e : Idx → E}
    (he : ∀ i, Link G (f (first i)) (f (second i)) (e i)) : Function.Injective e := by
  intro i k hik
  have hi := he i
  rw [hik] at hi
  apply endpoints_inj i k
  rcases hi with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases he k with ⟨g₁,g₂⟩ | ⟨g₁,g₂⟩
  · exact Or.inl ⟨f.injective (h₁.symm.trans g₁), f.injective (h₂.symm.trans g₂)⟩
  · exact Or.inr ⟨f.injective (h₁.symm.trans g₁), f.injective (h₂.symm.trans g₂)⟩
  · exact Or.inr ⟨f.injective (h₂.symm.trans g₂), f.injective (h₁.symm.trans g₁)⟩
  · exact Or.inl ⟨f.injective (h₂.symm.trans g₂), f.injective (h₁.symm.trans g₁)⟩

variable [DecidableEq V] [DecidableEq E]

private def bits (G : Net V E) (f : Label ≃ V) (e : Idx → E) (o : E → Bool) (i : Idx) :=
  towards G (f (first i)) o (e i)

private def chosen (e : Idx → E) := univ.image e

private lemma score_eq {e : Idx → E}
    (he : ∀ i, Link G (f (first i)) (f (second i)) (e i)) (o : E → Bool) (v : Label) :
    (∑ a ∈ chosen e, if G.head o a = f v then 1 else 0 : ℕ) = score (bits G f e o) v := by
  rw [chosen, sum_image (edge_inj he).injOn]
  apply sum_congr rfl
  intro i _
  rw [(he i).contribution (f.injective.ne (endpoints_ne i))]
  simp only [Equiv.apply_eq_iff_eq, bits]

variable [Fintype E]

private lemma same_score {e : Idx → E}
    (he : ∀ i, Link G (f (first i)) (f (second i)) (e i)) {o q : E → Bool}
    (hd : G.indeg o = G.indeg q) (hr : ∀ a ∉ chosen e, o a = q a) (v : Label) :
    score (bits G f e o) v = score (bits G f e q) v := by
  have h := congrFun hd (f v)
  have rest :
      (∑ a ∈ (chosen e)ᶜ, if G.head o a = f v then 1 else 0 : ℕ) =
      ∑ a ∈ (chosen e)ᶜ, if G.head q a = f v then 1 else 0 := by
    apply sum_congr rfl
    intro a ha
    unfold head
    rw [hr a (mem_compl.mp ha)]
  simp only [indeg, card_filter] at h
  rw [← sum_add_sum_compl (chosen e),
    ← sum_add_sum_compl (chosen e) (fun a => if G.head q a = f v then 1 else 0),
    rest, score_eq he, score_eq he] at h
  exact Nat.add_right_cancel h

private lemma fiber_bound {e : Idx → E}
    (he : ∀ i, Link G (f (first i)) (f (second i)) (e i)) (L : Finset (E → Bool))
    (hd : ∀ o ∈ L, ∀ q ∈ L, G.indeg o = G.indeg q)
    (hr : ∀ o ∈ L, ∀ q ∈ L, ∀ a ∉ chosen e, o a = q a) : L.card ≤ 30 := by
  obtain hem | ⟨r,hrL⟩ := L.eq_empty_or_nonempty
  · simp [hem]
  let p := bits G f e
  let d := score (p r)
  have hs (o) (ho : o ∈ L) (v) : d v = score (p o) v :=
    same_score he (hd r hrL o ho) (hr r hrL o ho) v
  refine core_bound L (fun o => spokes (p o)) (fun o => rowB (p o))
    (fun o => rowC (p o)) (fun j => d (vertex j)) (d (.inl 1)) ?_ ?_ ?_
  · intro o ho q hq hx hy hz
    have heq : p o = p q := code_inj hx hy hz
    funext a
    by_cases ha : a ∈ chosen e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact (he i).towards_inj (f.injective.ne (endpoints_ne i)) (congrFun heq i)
    · exact hr o ho q hq a ha
  · intro o ho j
    exact (hs o ho (vertex j)).trans (score_pair _ _)
  · intro o ho
    exact ((hs o ho (.inl 1)).trans (score_B _)).symm

omit [DecidableEq V] [Fintype E] in
private lemma chosen_card {e : Idx → E}
    (he : ∀ i, Link G (f (first i)) (f (second i)) (e i)) :
    (chosen e).card = 12 := by
  rw [chosen, card_image_of_injective _ (edge_inj he), card_univ]
  simp [Idx, Slot, PairIdx]

/-- For each choice of the other edges, there are at most 30 completions. -/
private lemma selected_bound [Fintype V] {e : Idx → E}
    (he : ∀ i, Link G (f (first i)) (f (second i)) (e i)) (c : V → ℕ) :
    G.count c ≤ 30 * 2 ^ (Fintype.card E - 12) := by
  let L := univ.filter fun o : E → Bool => G.indeg o = c
  let rest (o : E → Bool) : ↥((chosen e)ᶜ) → Bool := fun a => o a
  let fiber (w : ↥((chosen e)ᶜ) → Bool) := L.filter fun o => rest o = w
  have total : G.count c = ∑ w, (fiber w).card :=
    card_eq_sum_card_fiberwise (s := L) (f := rest) (fun _ _ => mem_univ _)
  calc
    _ = ∑ w, (fiber w).card := total
    _ ≤ ∑ _w : ↥((chosen e)ᶜ) → Bool, 30 := by
      apply sum_le_sum
      intro w _
      apply fiber_bound he
      · intro o ho q hq
        have h₁ := (mem_filter.mp (mem_filter.mp ho).1).2
        have h₂ := (mem_filter.mp (mem_filter.mp hq).1).2
        exact h₁.trans h₂.symm
      · intro o ho q hq a ha
        have hr : rest o = rest q := (mem_filter.mp ho).2.trans (mem_filter.mp hq).2.symm
        exact congrFun hr ⟨a, mem_compl.mpr ha⟩
    _ = _ := by
      simp [chosen_card he, Nat.mul_comm]

end Net.JoinCount

namespace Net
open JoinCount

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Net V E}

/-- A twelve-edge triangle join suffices, even if additional parallel
edges or edges among the outside vertices are present. -/
theorem count_le_triangle_join (f : (Fin 3 ⊕ Fin 3) ≃ V)
    (ht : ∀ i j, i ≠ j → G.Adj (f (.inl i)) (f (.inl j)))
    (hj : ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) :
    ∀ c, G.count c ≤ 30 * 2 ^ (Fintype.card E - 12) := by
  obtain ⟨e, he⟩ := select f ht hj
  exact selected_bound he

/-- The strict quarter bound for the triangle join of §5. -/
theorem Valid.triangle_join {b : V → ℝ} (_hv : G.Valid b) (f : (Fin 3 ⊕ Fin 3) ≃ V)
    (ht : ∀ i j, i ≠ j → G.Adj (f (.inl i)) (f (.inl j)))
    (hj : ∀ i j, G.Adj (f (.inl i)) (f (.inr j))) :
    ∀ c, 4 * G.count c < 2 ^ G.dim := by
  have hv : Fintype.card V = 6 := by
    rw [← Fintype.card_congr f]
    simp
  obtain ⟨e, he⟩ := select f ht hj
  have hn := card_le_univ (chosen e)
  rw [chosen_card he] at hn
  have hdim : G.dim = 7 + (Fintype.card E - 12) := by
    unfold dim
    omega
  intro c
  rw [hdim, pow_add]
  calc
    _ ≤ 4 * (30 * 2 ^ (Fintype.card E - 12)) :=
      Nat.mul_le_mul_left 4 (selected_bound he c)
    _ = (4 * 30) * 2 ^ (Fintype.card E - 12) := (Nat.mul_assoc _ _ _).symm
    _ < 2 ^ 7 * 2 ^ (Fintype.card E - 12) :=
      Nat.mul_lt_mul_of_pos_right (show 4 * 30 < 2 ^ 7 by decide) (by positivity)

end Net
end Networks
