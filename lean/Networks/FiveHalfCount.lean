-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.FourCount
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-! # The nine selected edges of a K₂,₃ minor

Each leaf has one edge to hub b and two to the opposite hub.
At fixed leaf indegree its possible contributions to hub false differ by one.
Their multiplicities are bounded, in some order, by 1 and 2.
-/
@[expose] public section
noncomputable section
open Finset
namespace Networks
namespace Net.Five
open Four

abbrev Branch := Bool ⊕ Fin 3

/-- All three bits indicate edges pointing to the leaf. The single edge is first. -/
def leaf (t : Tri) : ℕ := bit t.1 + bit t.2.1 + bit t.2.2

def hub (b : Bool) (t : Tri) : ℕ :=
  if b then bit (!t.2.1) + bit (!t.2.2) else bit (!t.1)

/-- After a shift determined by the leaf indegree, this is the hub contribution. -/
def level (b : Bool) (a : Bool) : Bool := if b then a else !a

lemma shift (b : Bool) (t : Tri) :
    hub b t + (if b then leaf t else 0) = bit (level b t.1) + (if b then 2 else 0) := by
  rcases t with ⟨x,y,z⟩
  cases b <;> cases x <;> cases y <;> cases z <;> decide

/-- Record which parallel edge points to the leaf if exactly one does. -/
def extra (t : Tri) : Bool := t.2.1 && !t.2.2

lemma recover (b : Bool) (s t : Tri) (hd : leaf s = leaf t)
    (hx : level b s.1 = level b t.1) (hy : extra s = extra t) : s = t := by
  have h : s.1 = t.1 := by
    cases b <;> simpa [level] using hx
  rcases s with ⟨a,i,j⟩
  rcases t with ⟨d,k,l⟩
  change a = d at h
  subst d
  simp only [leaf, add_assoc, Nat.add_left_cancel_iff] at hd
  cases i <;> cases j <;> cases k <;> cases l <;> simp_all [bit, extra]

def options (p x : Bool) : Finset Bool := if x = p then univ else {false}

lemma extra_mem (b : Bool) (t : Tri) :
    extra t ∈ options (level b (decide (leaf t = 2))) (level b t.1) := by
  rcases t with ⟨x,y,z⟩
  cases b <;> cases x <;> cases y <;> cases z <;> decide

def box (p x : Tri) : Finset Tri :=
  options p.1 x.1 ×ˢ (options p.2.1 x.2.1 ×ˢ options p.2.2 x.2.2)

def weight (p x : Bool) : ℕ := if x = p then 2 else 1

lemma box_card (p x : Tri) :
    (box p x).card = weight p.1 x.1 * (weight p.2.1 x.2.1 * weight p.2.2 x.2.2) := by
  have hw (a b : Bool) : (options a b).card = weight a b := by
    cases a <;> cases b <;> decide
  simp only [box, card_product, hw]

/-- Coefficients of a product of three factors, each 1+2x or 2+x. -/
lemma layer_bound (p : Tri) (k : ℕ) (hk : k ≤ 3) :
    (∑ x : Tri with leaf x = k, (box p x).card) ≤ 12 := by
  rw [sum_filter]
  simp only [Tri, Fintype.sum_prod_type, Fintype.sum_bool, box_card]
  rcases p with ⟨a,b,c⟩
  interval_cases k <;> cases a <;> cases b <;> cases c <;> decide

abbrev Index := Fin 3 × Fin 3

/-- Index 0 goes to the single hub, indices 1 and 2 to the other one. -/
def side (b : Bool) (i : Fin 3) : Bool := if i = 0 then b else !b

variable {F : Type} (J : Net Branch F) (e : Index ≃ F) (b : Fin 3 → Bool)

def Rows : Prop :=
  ∀ j i, Link J (.inr j) (.inl (side (b j) i)) (e (j,i))

def row (o : F → Bool) (j : Fin 3) : Tri :=
  (towards J (.inr j) o (e (j,0)), towards J (.inr j) o (e (j,1)),
    towards J (.inr j) o (e (j,2)))

variable {J e b}

lemma Rows.row_inj (H : Rows J e b) {o r : F → Bool}
    (ht : ∀ j, row J e o j = row J e r j) : o = r := by
  funext a
  obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective a
  apply (H j i).towards_inj (by simp)
  specialize ht j
  simp only [row, Prod.mk.injEq] at ht
  fin_cases i
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2

variable [Fintype F]

lemma Rows.indeg (H : Rows J e b) (o : F → Bool) (v : Branch) :
    J.indeg o v =
    ∑ j : Fin 3, ∑ i : Fin 3,
      (if Sum.inr j = v then bit (towards J (.inr j) o (e (j,i)))
       else if Sum.inl (side (b j) i) = v then bit (!towards J (.inr j) o (e (j,i)))
       else 0) := by
  unfold Net.indeg
  rw [← Nat.cast_id (card _), ← sum_boole, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
    (H j i).contribution (by simp) o v

lemma Rows.indeg_leaf (H : Rows J e b) (o : F → Bool) (j : Fin 3) :
    J.indeg o (.inr j) = leaf (row J e o j) := by
  rw [H.indeg]
  fin_cases j <;> simp [leaf, row, Fin.sum_univ_three]

lemma Rows.indeg_hub (H : Rows J e b) (o : F → Bool) :
    J.indeg o (.inl false) = ∑ j, hub (b j) (row J e o j) := by
  rw [H.indeg]
  refine sum_congr rfl fun j _ => ?_
  cases h : b j <;> simp [Fin.sum_univ_three, side, hub, row]

def triple (f : Fin 3 → Bool) : Tri := (f 0, f 1, f 2)

lemma triple_eq {f g : Fin 3 → Bool} (h : triple f = triple g) (j : Fin 3) :
    f j = g j := by
  simp only [triple, Prod.mk.injEq] at h
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2

variable (J e b)

def pattern (o : F → Bool) : Tri := triple fun j => level (b j) (row J e o j).1
def recordBits (o : F → Bool) : Tri := triple fun j => extra (row J e o j)
def preferred (c : Branch → ℕ) : Tri := triple fun j => level (b j) (decide (c (.inr j) = 2))

variable {J e b}

lemma Rows.total (H : Rows J e b) (o : F → Bool) :
    J.indeg o (.inl false) + (∑ j, if b j then J.indeg o (.inr j) else 0) =
      leaf (pattern J e b o) + (∑ j, if b j then 2 else 0) := by
  have hs : leaf (pattern J e b o) =
      ∑ j, bit (level (b j) (row J e o j).1) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [H.indeg_hub, hs, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [H.indeg_leaf]
  exact shift _ _

lemma Rows.mem_box (H : Rows J e b) (o : F → Bool) :
    recordBits J e o ∈ box (preferred b (J.indeg o)) (pattern J e b o) := by
  simp only [recordBits, preferred, pattern, box, triple, H.indeg_leaf, mem_product]
  exact ⟨extra_mem _ _, extra_mem _ _, extra_mem _ _⟩

lemma Rows.injective (H : Rows J e b) {o r : F → Bool}
    (hd : J.indeg o = J.indeg r) (hp : pattern J e b o = pattern J e b r)
    (hr : recordBits J e o = recordBits J e r) : o = r := by
  apply H.row_inj
  intro j
  apply recover (b j)
  · rw [← H.indeg_leaf, ← H.indeg_leaf, hd]
  · exact triple_eq hp j
  · exact triple_eq hr j

/-- At most twelve orientations on the selected multigraph give any one demand. -/
theorem Rows.count_le [DecidableEq F] (H : Rows J e b) (c : Branch → ℕ) :
    J.count c ≤ 12 := by
  let L := univ.filter fun o => J.indeg o = c
  change L.card ≤ 12
  rcases L.eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simp [h]
  let k := leaf (pattern J e b r)
  have hk : k ≤ 3 := by
    have aux (t : Tri) : leaf t ≤ 3 := by
      rcases t with ⟨a,u,v⟩
      cases a <;> cases u <;> cases v <;> decide
    exact aux _
  have hd (o) (ho : o ∈ L) : J.indeg o = c := (mem_filter.mp ho).2
  have hm (o) (ho : o ∈ L) : pattern J e b o ∈ univ.filter (fun x => leaf x = k) := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have ht := H.total o
    rw [hd o ho, ← hd r hr, H.total r] at ht
    exact (Nat.add_right_cancel ht).symm
  rw [card_eq_sum_card_fiberwise hm]
  refine le_trans (sum_le_sum ?_) (layer_bound (preferred b c) k hk)
  intro x _
  apply card_le_card_of_injOn (recordBits J e)
  · intro o ho
    obtain ⟨ho,hx⟩ := mem_filter.mp ho
    rw [← hx, ← hd o ho]
    exact H.mem_box o
  · intro o ho r hr h
    obtain ⟨ho,hx⟩ := mem_filter.mp ho
    obtain ⟨hr,hy⟩ := mem_filter.mp hr
    exact H.injective ((hd o ho).trans (hd r hr).symm) (hx.trans hy.symm) h

end Net.Five
end Networks
