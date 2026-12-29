-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.PackingStar
public import Networks.Cuts
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
open Finset

set_option autoImplicit false

namespace Networks
namespace Net

variable {V E : Type} [DecidableEq V] [Fintype E]

/-- Direct a new edge to its nonroot endpoint exactly when it needs a unit. -/
def extendStar (G : Net V E) (b : V → ℝ) (r : V) (o : E → Bool) :
    E ⊕ {v : V // v ≠ r} → Bool :=
  Sum.elim o (fun v => decide (G.indeg o v.val < ⌈b v.val⌉₊))

lemma extendStar_injective (G : Net V E) (b : V → ℝ) (r : V) :
    Function.Injective (G.extendStar b r) := by
  intro o o' h
  funext e
  exact congrFun h (Sum.inl e)

variable [Fintype V]

/-- At a nonroot vertex, only its own new edge can increase the indegree. -/
lemma indeg_addStar_of_ne (G : Net V E) (r : V) (o : E → Bool)
    (s : {w : V // w ≠ r} → Bool) {v : V} (hv : v ≠ r) :
    (G.addStar r).indeg (Sum.elim o s) v =
      G.indeg o v + if s ⟨v, hv⟩ then 1 else 0 := by
  simp only [indeg, Finset.card_filter, Fintype.sum_sum_type]
  refine congrArg₂ (fun a b : ℕ => a + b) rfl ?_
  change (∑ w : {w : V // w ≠ r},
    if (if s w then w.val else r) = v then (1 : ℕ) else 0) = _
  rw [Finset.sum_eq_single_of_mem (⟨v, hv⟩ : {w : V // w ≠ r}) (mem_univ _)]
  · cases s ⟨v, hv⟩ <;> simp [Ne.symm hv]
  · intro w _ hw
    have hne : w.val ≠ v := fun h => hw (Subtype.ext h)
    cases s w <;> simp [hne, Ne.symm hv]

lemma indeg_extendStar_of_ne (G : Net V E) (b : V → ℝ) (r : V)
    (o : E → Bool) {v : V} (hv : v ≠ r)
    (ho : G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊) :
    (G.addStar r).indeg (G.extendStar b r o) v = ⌈b v⌉₊ := by
  rw [extendStar, G.indeg_addStar_of_ne r o _ hv]
  simp only [decide_eq_true_eq]
  unfold floorVec at ho
  have h₁ := Nat.floor_le_ceil (b v)
  have h₂ := Nat.ceil_le_floor_add_one (b v)
  split <;> omega

/-- Fill the root coordinate from the total and the nonroot coordinates. -/
def indegWithRoot (m : ℕ) (r : V) (f : V → ℕ) (v : V) : ℕ :=
  if v = r then m - (∑ w ∈ univ.erase r, f w) else f v

variable [DecidableEq E]

lemma indeg_eq_indegWithRoot (G : Net V E) (o : E → Bool) (r : V)
    (f : V → ℕ) (h : ∀ v, v ≠ r → G.indeg o v = f v) :
    G.indeg o = indegWithRoot (Fintype.card E) r f := by
  funext v
  by_cases hv : v = r
  · subst v
    have hs : (∑ w ∈ univ.erase r, G.indeg o w) =
        ∑ w ∈ univ.erase r, f w :=
      Finset.sum_congr rfl fun w hw => h w (ne_of_mem_erase hw)
    rw [indegWithRoot, if_pos rfl, ← G.sum_indeg o,
      ← Finset.add_sum_erase univ (G.indeg o) (mem_univ r), hs,
      Nat.add_sub_cancel]
  · rw [indegWithRoot, if_neg hv]
    exact h v hv

/-- All extended rounding orientations have the same indegree vector. -/
lemma indeg_extendStar (G : Net V E) (b : V → ℝ) (r : V) (o : E → Bool)
    (ho : ∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊) :
    (G.addStar r).indeg (G.extendStar b r o) =
      indegWithRoot (Fintype.card (E ⊕ {v : V // v ≠ r})) r
        (fun v => ⌈b v⌉₊) := by
  apply (G.addStar r).indeg_eq_indegWithRoot (G.extendStar b r o) r
  intro v hv
  exact G.indeg_extendStar_of_ne b r o hv (ho v)

/-- Appending a star injects all rounding orientations into a single
indegree class of the enlarged network. -/
theorem count_roundings_le_count_addStar (G : Net V E) (b : V → ℝ) (r : V) :
    ∃ c : V → ℕ,
      (univ.filter fun o : E → Bool =>
        ∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊).card ≤
          (G.addStar r).count c := by
  refine ⟨indegWithRoot (Fintype.card (E ⊕ {v : V // v ≠ r})) r
    (fun v => ⌈b v⌉₊), ?_⟩
  unfold Net.count
  refine Finset.card_le_card_of_injOn (G.extendStar b r) ?_
    (G.extendStar_injective b r).injOn
  intro o ho
  exact mem_filter.mpr ⟨mem_univ _, G.indeg_extendStar b r o (mem_filter.mp ho).2⟩

end Net
end Networks

end
