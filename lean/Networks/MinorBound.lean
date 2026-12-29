-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Condensation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

namespace Net

variable {V E C : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C]

variable (G : Net V E)

private theorem heads_partition (o : E → Bool) (A : Finset E) (S : Finset V) :
    (A.filter fun e => G.head o e ∈ S).card +
      ((Aᶜ).filter fun e => G.head o e ∈ S).card =
        ∑ v ∈ S, G.indeg o v := by
  have hd : Disjoint (A.filter fun e => G.head o e ∈ S)
      ((Aᶜ).filter fun e => G.head o e ∈ S) :=
    disjoint_filter_filter disjoint_compl_right
  rw [← card_union_of_disjoint hd, ← filter_union, union_compl, G.sum_indeg_on]

private theorem crossing_bit {S : Finset V} {e : E} {u o : E → Bool}
    (he : G.Crosses S e) (hi : G.indeg u = G.indeg o)
    (ha : ∀ f, f ≠ e → (G.head u f ∈ S ↔ G.head o f ∈ S)) :
    u e = o e := by
  have hc : ((({e} : Finset E)ᶜ).filter fun f => G.head u f ∈ S) =
      ((({e} : Finset E)ᶜ).filter fun f => G.head o f ∈ S) := by
    refine filter_congr fun f hf => ha f ?_
    simpa using hf
  have hsum := G.heads_partition u {e} S
  rw [hi, ← G.heads_partition o {e} S, hc] at hsum
  have hs := Nat.add_right_cancel hsum
  have hm : G.head u e ∈ S ↔ G.head o e ∈ S := by
    by_cases hu : G.head u e ∈ S <;> by_cases ho : G.head o e ∈ S <;>
      simp [filter_singleton, hu, ho] at hs ⊢
  cases hu : u e <;> cases ho : o e
  · rfl
  · exact (he (by simpa [head, hu, ho] using hm.symm)).elim
  · exact (he (by simpa [head, hu, ho] using hm)).elim
  · rfl

/-- Internal edges whose bits are uniquely determined by the indegrees
and all remaining bits. -/
structure BranchForest (q : V → C) (T : Finset E) : Prop where
  inside : ∀ e ∈ T, q (G.left e) = q (G.right e)
  determines : ∀ u o : E → Bool, G.indeg u = G.indeg o →
    (∀ e, e ∉ T → u e = o e) → u = o

section

variable {G} {q : V → C} {T D : Finset E}

theorem BranchForest.disjoint (hT : G.BranchForest q T)
    (hD : ∀ e ∈ D, q (G.left e) ≠ q (G.right e)) :
    Disjoint D T :=
  disjoint_left.mpr fun e he ht => hD e he (hT.inside e ht)

theorem BranchForest.insert (hT : G.BranchForest q T)
    {S : Finset V} {e : E}
    (hends : ∀ f ∈ T, G.left f ∈ S ∧ G.right f ∈ S)
    (he : q (G.left e) = q (G.right e)) (hx : G.Crosses S e) :
    G.BranchForest q (insert e T) := by
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf'
    · exact he
    · exact hT.inside f hf'
  · intro u o hi ha
    apply hT.determines u o hi
    intro f hf
    by_cases hfe : f = e
    · subst f
      apply G.crossing_bit hx hi
      intro i hne
      by_cases hit : i ∈ T
      · have hm (b : E → Bool) : G.head b i ∈ S := by
          unfold head
          split
          · exact (hends i hit).1
          · exact (hends i hit).2
        exact iff_of_true (hm u) (hm o)
      · have hb := ha i (by simp [hne, hit])
        unfold head
        rw [hb]
    · exact ha f (by simp [hfe, hf])

end

private theorem crossing_vertex {S : Finset V} {e : E} (hx : G.Crosses S e) :
    ∃ z ∉ S, G.left e ∈ insert z S ∧ G.right e ∈ insert z S := by
  by_cases hl : G.left e ∈ S
  · have hr : G.right e ∉ S := fun hr => hx (iff_of_true hl hr)
    exact ⟨G.right e, hr, mem_insert_of_mem hl, mem_insert_self _ _⟩
  · have hr : G.right e ∈ S := by
      by_contra hr
      exact hx (iff_of_false hl hr)
    exact ⟨G.left e, hl, mem_insert_self _ _, mem_insert_of_mem hr⟩

section Spanning

variable (q : V → C) (hq : Function.Surjective q)
  (h : ∀ S : Finset V, (∃ v ∈ S, ∃ w ∉ S, q v = q w) →
    ∃ e, q (G.left e) = q (G.right e) ∧ G.Crosses S e)

include hq h

private theorem branch_stage (k : ℕ) (hk : k + Fintype.card C ≤ Fintype.card V) :
    ∃ (S : Finset V) (T : Finset E),
      S.card = k + Fintype.card C ∧ T.card = k ∧
      (∀ a : C, ∃ v ∈ S, q v = a) ∧
      (∀ e ∈ T, G.left e ∈ S ∧ G.right e ∈ S) ∧
      G.BranchForest q T := by
  induction k with
  | zero =>
    refine ⟨univ.image (Function.surjInv hq), ∅, ?_, card_empty, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ (Function.injective_surjInv hq),
        card_univ, Nat.zero_add]
    · intro a
      exact ⟨Function.surjInv hq a, mem_image_of_mem _ (mem_univ a),
        Function.surjInv_eq hq a⟩
    · simp
    · refine ⟨by simp, ?_⟩
      intro u o _ ha
      exact funext fun e => ha e (by simp)
  | succ k ih =>
    obtain ⟨S, T, hS, hT, hrep, hends, hF⟩ := ih (by omega)
    have hs : S.card < (univ : Finset V).card := by
      rw [card_univ]
      omega
    obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hs
    obtain ⟨v, hv, hvw⟩ := hrep (q w)
    obtain ⟨e, he, hx⟩ := h S ⟨v, hv, w, hw, hvw⟩
    obtain ⟨z, hz, hl, hr⟩ := G.crossing_vertex hx
    have heT : e ∉ T :=
      fun ht => hx (iff_of_true (hends e ht).1 (hends e ht).2)
    refine ⟨insert z S, insert e T, ?_, ?_, ?_, ?_, hF.insert hends he hx⟩
    · rw [card_insert_of_notMem hz]
      omega
    · rw [card_insert_of_notMem heT, hT]
    · intro a
      obtain ⟨x, hx', hxq⟩ := hrep a
      exact ⟨x, mem_insert_of_mem hx', hxq⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf'
      · exact ⟨hl, hr⟩
      · exact ⟨mem_insert_of_mem (hends f hf').1,
          mem_insert_of_mem (hends f hf').2⟩

/-- Start at one representative of each branch and attach one new vertex
at each step. -/
theorem exists_branchForest :
    ∃ T : Finset E, G.BranchForest q T ∧
      T.card + Fintype.card C = Fintype.card V := by
  have hc := Fintype.card_le_of_surjective q hq
  obtain ⟨_, T, _, ht, _, _, hT⟩ :=
    G.branch_stage q hq h (Fintype.card V - Fintype.card C) (by omega)
  exact ⟨T, hT, by omega⟩

end Spanning

/-- The selected multigraph on branch labels. -/
def branchNet (q : V → C) (D : Finset E) : Net C (↥D) where
  left e := q (G.left e.val)
  right e := q (G.right e.val)

def branchEdgeBits (A : Finset E) (o : E → Bool) : ↥A → Bool :=
  fun e => o e.val

theorem branchNet_indeg (q : V → C) (D : Finset E) (o : E → Bool) (a : C) :
    (G.branchNet q D).indeg (branchEdgeBits D o) a =
      (D.filter fun e => G.head o e ∈ shore q {a}).card := by
  have hm (e : ↥D) :
      (G.branchNet q D).head (branchEdgeBits D o) e = a ↔
        G.head o e.val ∈ shore q {a} := by
    cases hb : o e.val <;> simp [branchNet, head, branchEdgeBits, shore, hb]
  unfold indeg
  refine card_bij (fun (e : ↥D) _ => e.val) ?_ ?_ ?_
  · intro e he
    exact mem_filter.mpr ⟨e.property, (hm e).mp (mem_filter.mp he).2⟩
  · intro e _ f _ hef
    exact Subtype.ext hef
  · intro e he
    obtain ⟨heD, hs⟩ := mem_filter.mp he
    exact ⟨⟨e, heD⟩, mem_filter.mpr ⟨mem_univ _, (hm ⟨e, heD⟩).mpr hs⟩, rfl⟩

/-- The residual demand on selected edges after fixing the free bits.
Each forest edge contributes one head to its own branch. -/
def branchDemand (q : V → C) (D T : Finset E) (c : V → ℕ)
    (b : ↥((D ∪ T)ᶜ) → Bool) (a : C) : ℕ :=
  (∑ v ∈ shore q {a}, c v) -
    (G.branchNet q (D ∪ T)ᶜ).indeg b a -
    (T.filter fun e => q (G.left e) = a).card

section

variable {G} {q : V → C} {D T : Finset E}

theorem BranchForest.balance (hT : G.BranchForest q T)
    (hD : ∀ e ∈ D, q (G.left e) ≠ q (G.right e))
    (o : E → Bool) (a : C) :
    (G.branchNet q D).indeg (branchEdgeBits D o) a +
      (T.filter fun e => q (G.left e) = a).card +
      (G.branchNet q (D ∪ T)ᶜ).indeg (branchEdgeBits (D ∪ T)ᶜ o) a =
        ∑ v ∈ shore q {a}, G.indeg o v := by
  have ht : (T.filter fun e => G.head o e ∈ shore q {a}) =
      T.filter fun e => q (G.left e) = a := by
    refine filter_congr fun e he => ?_
    cases hb : o e <;> simp [head, hb, shore, hT.inside e he]
  have hd : Disjoint (D.filter fun e => G.head o e ∈ shore q {a})
      (T.filter fun e => G.head o e ∈ shore q {a}) :=
    disjoint_filter_filter (hT.disjoint hD)
  have hp := G.heads_partition o (D ∪ T) (shore q {a})
  rw [filter_union, card_union_of_disjoint hd, ht] at hp
  rw [G.branchNet_indeg q D o a, G.branchNet_indeg q (D ∪ T)ᶜ o a]
  exact hp

theorem BranchForest.residual (hT : G.BranchForest q T)
    (hD : ∀ e ∈ D, q (G.left e) ≠ q (G.right e))
    {c : V → ℕ} {o : E → Bool} (ho : G.indeg o = c) :
    (G.branchNet q D).indeg (branchEdgeBits D o) =
      G.branchDemand q D T c (branchEdgeBits (D ∪ T)ᶜ o) := by
  funext a
  unfold branchDemand
  rw [← ho, ← hT.balance hD o a, Nat.add_sub_cancel, Nat.add_sub_cancel]

end

abbrev WithIndeg (c : V → ℕ) := {o : E → Bool // G.indeg o = c}

theorem card_withIndeg (c : V → ℕ) :
    Fintype.card (G.WithIndeg c) = G.count c := by
  unfold WithIndeg count
  exact Fintype.card_subtype (fun o : E → Bool => G.indeg o = c)

/-- A code specifies the free bits and an orientation of the selected
multigraph with the corresponding residual demand. -/
abbrev BranchCodes (q : V → C) (D T : Finset E) (c : V → ℕ) :=
  Σ b : ↥((D ∪ T)ᶜ) → Bool,
    (G.branchNet q D).WithIndeg (G.branchDemand q D T c b)

section

variable {G} {q : V → C} {D T : Finset E}

/-- Forgetting the forest bits gives an injective encoding. -/
def BranchForest.encoding (hT : G.BranchForest q T)
    (hD : ∀ e ∈ D, q (G.left e) ≠ q (G.right e)) (c : V → ℕ) :
    G.WithIndeg c ↪ G.BranchCodes q D T c where
  toFun o :=
    ⟨branchEdgeBits (D ∪ T)ᶜ o.val, ⟨branchEdgeBits D o.val, hT.residual hD o.property⟩⟩
  inj' := by
    intro u o he
    have hf : branchEdgeBits (D ∪ T)ᶜ u.val = branchEdgeBits (D ∪ T)ᶜ o.val :=
      congrArg (fun x : G.BranchCodes q D T c => x.1) he
    have hd : branchEdgeBits D u.val = branchEdgeBits D o.val :=
      congrArg (fun x : G.BranchCodes q D T c => x.2.val) he
    apply Subtype.ext
    apply hT.determines u.val o.val (u.property.trans o.property.symm)
    intro e heT
    by_cases heD : e ∈ D
    · exact congrFun hd ⟨e, heD⟩
    · have hem : e ∈ (D ∪ T)ᶜ := by simp [heD, heT]
      exact congrFun hf ⟨e, hem⟩

end

theorem card_branchCodes (q : V → C) (D T : Finset E) (c : V → ℕ) :
    Fintype.card (G.BranchCodes q D T c) =
      ∑ b : ↥((D ∪ T)ᶜ) → Bool,
        (G.branchNet q D).count (G.branchDemand q D T c b) := by
  unfold BranchCodes
  rw [Fintype.card_sigma]
  refine sum_congr rfl fun b _ => ?_
  exact (G.branchNet q D).card_withIndeg _

section

variable {G} {q : V → C} {D T : Finset E}

theorem BranchForest.count_le_sum (hT : G.BranchForest q T)
    (hD : ∀ e ∈ D, q (G.left e) ≠ q (G.right e)) (c : V → ℕ) :
    G.count c ≤ ∑ b : ↥((D ∪ T)ᶜ) → Bool,
      (G.branchNet q D).count (G.branchDemand q D T c b) := by
  rw [← G.card_withIndeg c, ← G.card_branchCodes q D T c]
  exact Fintype.card_le_of_embedding (hT.encoding hD c)

end

theorem card_branchCodes_le (q : V → C) (D T : Finset E) (c : V → ℕ)
    {M : ℕ} (hM : ∀ d : C → ℕ, (G.branchNet q D).count d ≤ M) :
    Fintype.card (G.BranchCodes q D T c) ≤ M * 2 ^ ((D ∪ T)ᶜ).card := by
  rw [G.card_branchCodes]
  calc
    _ ≤ ∑ _b : ↥((D ∪ T)ᶜ) → Bool, M :=
      sum_le_sum fun b _ => hM (G.branchDemand q D T c b)
    _ = M * 2 ^ ((D ∪ T)ᶜ).card := by
      rw [sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_coe, Nat.mul_comm]

section BranchCounting

variable (q : V → C) (hq : Function.Surjective q)
  (h : ∀ S : Finset V, (∃ v ∈ S, ∃ w ∉ S, q v = q w) →
    ∃ e, q (G.left e) = q (G.right e) ∧ G.Crosses S e)
  (D : Finset E) (hD : ∀ e ∈ D, q (G.left e) ≠ q (G.right e))

include hq h hD

/-- A single choice of internal forest works simultaneously for all demands. -/
theorem exists_branch_encoding :
    ∃ T : Finset E, G.BranchForest q T ∧ Disjoint D T ∧
      T.card + Fintype.card C = Fintype.card V ∧
      Fintype.card V + D.card + ((D ∪ T)ᶜ).card =
        Fintype.card E + Fintype.card C ∧
      ∀ c : V → ℕ, Nonempty (G.WithIndeg c ↪ G.BranchCodes q D T c) := by
  obtain ⟨T, hT, ht⟩ := G.exists_branchForest q hq h
  have hd := hT.disjoint hD
  have hc := card_add_card_compl (D ∪ T)
  rw [card_union_of_disjoint hd] at hc
  exact ⟨T, hT, hd, ht, by omega, fun c => ⟨hT.encoding hD c⟩⟩

theorem branch_card_le :
    Fintype.card V + D.card ≤ Fintype.card E + Fintype.card C := by
  obtain ⟨_, _, _, _, hs, _⟩ := G.exists_branch_encoding q hq h D hD
  omega

/-- The branch counting bound of §4. -/
theorem count_le_of_branches {M : ℕ}
    (hM : ∀ d : C → ℕ, (G.branchNet q D).count d ≤ M) :
    ∀ c : V → ℕ, G.count c ≤
      M * 2 ^ (Fintype.card E + Fintype.card C - Fintype.card V - D.card) := by
  obtain ⟨T, _, _, _, hs, henc⟩ := G.exists_branch_encoding q hq h D hD
  have hf : ((D ∪ T)ᶜ).card =
      Fintype.card E + Fintype.card C - Fintype.card V - D.card := by
    omega
  intro c
  obtain ⟨f⟩ := henc c
  rw [← hf, ← G.card_withIndeg c]
  exact (Fintype.card_le_of_embedding f).trans (G.card_branchCodes_le q D T c hM)

end BranchCounting

end Net
end Networks
