-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.FiveHalfCount

/-! # Lifting the bound for the five branches

Start with one vertex from each branch and grow a forest. Each new edge
crosses the previous visited set, so the sum of the indegrees on that set
recovers its orientation after the orientations outside the forest are fixed.
-/
@[expose] public section
noncomputable section
open Finset
namespace Networks
namespace Net.Five

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Net V E} {q : V → Branch} {S : Finset V} {T D : Finset E}

private def Determined (G : Net V E) (T : Finset E) : Prop :=
  ∀ o r, G.indeg o = G.indeg r → (∀ f ∉ T, o f = r f) → o = r

private lemma Determined.insert_edge (h : Determined G T)
    (hs : ∀ f ∈ T, G.left f ∈ S ∧ G.right f ∈ S) {e : E} (hc : G.Crosses S e) :
    Determined G (insert e T) := by
  intro o r hd ha
  apply h o r hd
  intro f hf
  by_cases he : f = e
  · subst f
    let w (u : E → Bool) (a : E) : ℕ := if G.head u a ∈ S then 1 else 0
    have total (u) : ∑ a, w u a = ∑ v ∈ S, G.indeg u v := by
      rw [G.sum_indeg_on]
      simp [w]
    have agree : ∑ a ∈ univ.erase e, w o a = ∑ a ∈ univ.erase e, w r a := by
      refine sum_congr rfl fun a hmem => ?_
      have hne := (mem_erase.mp hmem).1
      by_cases hm : a ∈ T
      · obtain ⟨hl,hr⟩ := hs a hm
        cases ho : o a <;> cases hr' : r a <;> simp [w, head, ho, hr', hl, hr]
      · have heq : G.head o a = G.head r a := by simp [head,ha a (by simp [hne,hm])]
        simp [w,heq]
    have hsum := total o
    rw [hd, ← total r, ← add_sum_erase _ (w o) (mem_univ e),
      ← add_sum_erase _ (w r) (mem_univ e), agree] at hsum
    have hw := Nat.add_right_cancel hsum
    unfold Crosses at hc
    cases ho : o e <;> cases hr : r e <;> simp [w,head,ho,hr] at hw ⊢ <;> grind
  · exact ha _ (by simp [he,hf])

private lemma forest (hq : G.Branches q) :
    ∃ T : Finset E, T.card + Fintype.card Branch = Fintype.card V ∧
      (∀ e ∈ T, q (G.left e) = q (G.right e)) ∧ Determined G T := by
  classical
  let good (S : Finset V) := (∀ i, ∃ v ∈ S, q v = i) ∧
    ∃ T : Finset E, T.card + Fintype.card Branch = S.card ∧ Determined G T ∧
      ∀ e ∈ T, q (G.left e) = q (G.right e) ∧ G.left e ∈ S ∧ G.right e ∈ S
  obtain ⟨s,hs⟩ := hq.1.hasRightInverse
  have hne : (univ.filter good).Nonempty := by
    refine ⟨univ.image s,mem_filter.mpr ⟨mem_univ _,fun i =>
      ⟨s i,mem_image_of_mem _ (mem_univ i),hs i⟩,∅,?_,?_,by simp⟩⟩
    · simp [card_image_of_injective _ hs.injective]
    · exact fun o r _ ha => funext fun e => ha e (notMem_empty e)
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ Finset.card hne
  obtain ⟨hrep,T,hcard,hdet,hi⟩ := (mem_filter.mp hS).2
  have hall : S = univ := by
    by_contra hn
    obtain ⟨w,hw⟩ := not_forall.mp (mt eq_univ_of_forall hn)
    obtain ⟨u,hu,huw⟩ := hrep (q w)
    obtain ⟨e,he,hc⟩ := hq.2 S ⟨u,hu,w,hw,huw⟩
    have heT : e ∉ T := fun h => hc (iff_of_true (hi e h).2.1 (hi e h).2.2)
    obtain ⟨v,hv,hl,hr⟩ : ∃ v ∉ S, G.left e ∈ insert v S ∧ G.right e ∈ insert v S := by
      by_cases hl : G.left e ∈ S
      · exact ⟨G.right e,fun hr => hc (iff_of_true hl hr),
          mem_insert_of_mem hl,mem_insert_self _ _⟩
      · have hr : G.right e ∈ S := by_contra fun hr => hc (iff_of_false hl hr)
        exact ⟨G.left e,hl,mem_insert_self _ _,mem_insert_of_mem hr⟩
    have hg : good (insert v S) := by
      refine ⟨?_,insert e T,?_,hdet.insert_edge (fun f hf => (hi f hf).2) hc,?_⟩
      · intro i
        obtain ⟨a,ha,heq⟩ := hrep i
        exact ⟨a,mem_insert_of_mem ha,heq⟩
      · rw [card_insert_of_notMem heT, card_insert_of_notMem hv]
        omega
      · intro f hf
        rcases mem_insert.mp hf with rfl | hf
        · exact ⟨he,hl,hr⟩
        obtain ⟨ha,hb,hc'⟩ := hi f hf
        exact ⟨ha,mem_insert_of_mem hb,mem_insert_of_mem hc'⟩
    have := hmax _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [card_insert_of_notMem hv] at this
    omega
  rw [hall,card_univ] at hcard
  exact ⟨T,hcard,fun e he => (hi e he).1,hdet⟩

/-- Keep the selected edge labels, replacing the endpoints by their branches. -/
def selected (G : Net V E) (q : V → Branch) (D : Finset E) : Net Branch (↥D) :=
  ⟨fun e => q (G.left e), fun e => q (G.right e)⟩

private def onEdges (D : Finset E) (o : E → Bool) : ↥D → Bool := fun e => o e

/-- Forest edges contribute a fixed amount to the indegree sum on each branch.
Thus the remaining selected indegrees depend only on the outside assignment. -/
private lemma residual (hi : ∀ f ∈ T, q (G.left f) = q (G.right f)) {o r : E → Bool}
    (hd : G.indeg o = G.indeg r) (ha : ∀ f ∉ T ∪ D, o f = r f) :
    (selected G q D).indeg (onEdges D o) = (selected G q D).indeg (onEdges D r) := by
  funext i
  let w (u : E → Bool) (a : E) : ℕ := if q (G.head u a) = i then 1 else 0
  let U := univ.filter fun v => q v = i
  have total (u) : ∑ a, w u a = ∑ v ∈ U, G.indeg u v := by
    rw [G.sum_indeg_on]
    simp [w,U]
  have sel (u) : (selected G q D).indeg (onEdges D u) i = ∑ a ∈ D, w u a := by
    unfold indeg
    rw [← Nat.cast_id (card _), ← sum_boole, ← sum_coe_sort D (w u)]
    refine sum_congr rfl fun a _ => ?_
    cases hh : u a <;> simp [w,selected,head,onEdges,hh]
  have agree : ∑ a ∈ Dᶜ, w o a = ∑ a ∈ Dᶜ, w r a := by
    refine sum_congr rfl fun a hmem => ?_
    have heq : q (G.head o a) = q (G.head r a) := by
      by_cases h : a ∈ T
      · cases ho : o a <;> cases hr : r a <;> simp [head,ho,hr,hi a h]
      · simp [head,ha a (by simp [h,mem_compl.mp hmem])]
    simp [w,heq]
  have hsum := total o
  rw [hd, ← total r, ← sum_add_sum_compl D (w o), ← sum_add_sum_compl D (w r),
    agree] at hsum
  rw [sel,sel]
  exact Nat.add_right_cancel hsum

/-- The five-branch instance of the minor bound. The free bits are precisely
the labels outside the forest and the selected edges. -/
theorem lift (hq : G.Branches q) (D : Finset E)
    (hD : ∀ e ∈ D, q (G.left e) ≠ q (G.right e))
    (hb : ∀ c, (selected G q D).count c ≤ 12) :
    Fintype.card V + D.card ≤ Fintype.card E + Fintype.card Branch ∧
    ∀ c, G.count c ≤ 12 * 2 ^ (Fintype.card E + Fintype.card Branch -
      Fintype.card V - D.card) := by
  obtain ⟨T,ht,hi,hdet⟩ := forest hq
  have hdis : Disjoint T D :=
    disjoint_left.mpr fun e he hd => hD e hd (hi e he)
  have hu := card_union_of_disjoint hdis
  have hle := card_le_univ (T ∪ D)
  refine ⟨by omega,?_⟩
  have hfree : (T ∪ D)ᶜ.card =
      Fintype.card E + Fintype.card Branch - Fintype.card V - D.card := by
    rw [card_compl]
    omega
  intro c
  let L := univ.filter fun o => G.indeg o = c
  let rest := onEdges (T ∪ D)ᶜ
  let fiber (s : ↥((T ∪ D)ᶜ) → Bool) := L.filter fun o => rest o = s
  have total : L.card = ∑ s, (fiber s).card :=
    card_eq_sum_card_fiberwise (f := rest) (fun _ _ => mem_univ _)
  have size : 12 * 2 ^ (Fintype.card E + Fintype.card Branch - Fintype.card V - D.card)
      = ∑ _ : ↥((T ∪ D)ᶜ) → Bool, 12 := by
    simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, hfree, Nat.mul_comm]
  change L.card ≤ _
  rw [total,size]
  refine sum_le_sum fun s _ => ?_
  have hd {o} (ho : o ∈ fiber s) : G.indeg o = c :=
    (mem_filter.mp (mem_filter.mp ho).1).2
  have ha {o r} (ho : o ∈ fiber s) (hr : r ∈ fiber s) (e) (he : e ∉ T ∪ D) :
      o e = r e :=
    congrFun ((mem_filter.mp ho).2.trans (mem_filter.mp hr).2.symm) ⟨e,mem_compl.mpr he⟩
  rcases (fiber s).eq_empty_or_nonempty with h | ⟨r,hr⟩
  · simp [h]
  refine le_trans ?_ (hb ((selected G q D).indeg (onEdges D r)))
  apply card_le_card_of_injOn (onEdges D)
  · intro o ho
    exact mem_filter.mpr ⟨mem_univ _, residual hi ((hd ho).trans (hd hr).symm) (ha ho hr)⟩
  · intro o ho p hp heq
    apply hdet _ _ ((hd ho).trans (hd hp).symm)
    intro e he
    by_cases h : e ∈ D
    · exact congrFun heq ⟨e,h⟩
    · exact ha ho hp e (by simp [he,h])

end Net.Five
end Networks
