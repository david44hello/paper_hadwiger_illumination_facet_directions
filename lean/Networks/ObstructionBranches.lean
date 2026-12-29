-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.Circular
public import Mathlib.Data.List.Chain

/-! # Extending disjoint paths to the branches of a minor -/

@[expose] public section
noncomputable section
namespace Networks
namespace Net
namespace Obstruction
open Finset

set_option autoImplicit false

variable {V E : Type} {G : Net V E}
variable {C : Type}

/-- Inside the colored region, the monochromatic edges suffice to test
whether a predicate is constant on each color class. -/
def Coherent (G : Net V E) (W : Finset V) (q : V → C) : Prop :=
  ∀ P : V → Prop,
    (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → q x = q y → (P x ↔ P y)) →
    ∀ x ∈ W, ∀ y ∈ W, q x = q y → (P x ↔ P y)

variable [DecidableEq V]

theorem Coherent.grow {W : Finset V} {q : V → C} (h : Coherent G W q)
    {x y : V} (hx : x ∈ W) (hy : y ∉ W) (hxy : G.Adj x y) :
    ∃ r : V → C, (∀ v ∈ W, r v = q v) ∧ Coherent G (insert y W) r := by
  let p (v : V) := if v = y then x else v
  have fix : ∀ v ∈ W, p v = v :=
    fun v hv => ite_eq_right (show v ≠ y from fun e => hy (e ▸ hv))
  have py : p y = x := ite_eq_left rfl
  refine ⟨q ∘ p, fun v hv => congrArg q (fix v hv), ?_⟩
  intro P step a ha b hb hab
  have old : ∀ u ∈ W, ∀ v ∈ W, q u = q v → (P u ↔ P v) := by
    apply h P
    intro u hu v hv e eq
    apply step u (mem_insert_of_mem hu) v (mem_insert_of_mem hv) e
    simpa only [Function.comp_apply, fix u hu, fix v hv] using eq
  have move : ∀ u ∈ insert y W, p u ∈ W ∧ (P u ↔ P (p u)) := by
    intro u hu
    rcases mem_insert.mp hu with he | hu
    · subst u
      rw [py]
      refine ⟨hx, (step x (mem_insert_of_mem hx) y (mem_insert_self _ _) hxy ?_).symm⟩
      simp only [Function.comp_apply, fix x hx, py]
    · rw [fix u hu]
      exact ⟨hu, Iff.rfl⟩
  obtain ⟨ha', ea⟩ := move a ha
  obtain ⟨hb', eb⟩ := move b hb
  exact ea.trans ((old _ ha' _ hb' hab).trans eb.symm)

variable [Fintype V] [Fintype E]

theorem Coherent.complete (hg : G.Connected) (W : Finset V) (hw : W.Nonempty)
    (q : V → C) (h : Coherent G W q) :
    ∃ r : V → C, (∀ v ∈ W, r v = q v) ∧ Coherent G univ r := by
  revert hw q
  refine Finset.strongDownwardInduction (n := Fintype.card V)
    (p := fun U => U.Nonempty → ∀ q : V → C, Coherent G U q →
      ∃ r : V → C, (∀ v ∈ U, r v = q v) ∧ Coherent G univ r)
    ?_ W (card_le_univ _)
  intro U ih _ hu q h
  by_cases e : U = univ
  · exact ⟨q, fun _ _ => rfl, e ▸ h⟩
  obtain ⟨i, _, hi⟩ := hg U ⟨hu, e⟩
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ U, ∃ y ∉ U, G.Adj x y := by
    by_cases hl : G.left i ∈ U
    · exact ⟨_, hl, G.right i, fun hr => hi (iff_of_true hl hr), i, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨G.right i, of_not_not (fun hr => hi (iff_of_false hl hr)), _, hl,
        i, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨q', hq', h'⟩ := h.grow hx hy hxy
  obtain ⟨r, hr, hc⟩ := ih (card_le_univ _) (ssubset_insert hy) (insert_nonempty _ _) q' h'
  exact ⟨r, fun v hv => (hr _ (mem_insert_of_mem hv)).trans (hq' v hv), hc⟩

omit [Fintype E] [DecidableEq V] in
theorem Coherent.branches {q : V → C} (h : Coherent G univ q) (hs : Function.Surjective q) :
    G.Branches q := by
  refine ⟨hs, ?_⟩
  rintro S ⟨x, hx, y, hy, eq⟩
  by_contra hn
  apply hy
  refine (h (· ∈ S) ?_ x (mem_univ _) y (mem_univ _) eq).mp hx
  rintro u _ v _ ⟨i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ he
  · exact of_not_not (fun hc => hn ⟨i, he, hc⟩)
  · exact (of_not_not (fun hc => hn ⟨i, he.symm, hc⟩) : G.left i ∈ S ↔ G.right i ∈ S).symm

omit [Fintype V] [Fintype E] [DecidableEq V] in
/-- It suffices to check constancy at consecutive vertices of a path. -/
theorem constant_chain {P : V → Prop} {l : List V} (hc : l.IsChain G.Adj)
    (hs : ∀ x ∈ l, ∀ y ∈ l, G.Adj x y → (P x ↔ P y)) :
    ∀ x ∈ l, ∀ y ∈ l, P x ↔ P y := by
  cases l with
  | nil => simp
  | cons a l =>
    have hh : ∀ x ∈ a :: l, P a ↔ P x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      have hc' : (a :: l).IsChain (fun u v => P u ↔ P v) :=
        hc.imp_of_mem_imp (by intro u v hu hv e; exact hs u hu v hv e)
      exact List.IsChain.cons_induction (fun u => P a ↔ P u) l hc'
        (fun _ _ e ih => ih.trans e) Iff.rfl x hx
    exact fun x hx y hy => (hh x hx).symm.trans (hh y hy)

/-- Color a family of disjoint nonempty paths and absorb all remaining
vertices along edges, without changing the colors of the paths. -/
theorem branches_of_paths [Nonempty C] (hg : G.Connected) (B : C → List V)
    (ne : ∀ i, B i ≠ []) (path : ∀ i, (B i).IsChain G.Adj)
    (disj : ∀ i j, i ≠ j → (B i).Disjoint (B j)) :
    ∃ q : V → C, G.Branches q ∧ ∀ i, ∀ x ∈ B i, q x = i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty C›
  have assign : ∀ x : V, ∃ i : C, ∀ j, x ∈ B j → i = j := by
    intro x
    by_cases h : ∃ i, x ∈ B i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj => by_contra fun hij => List.disjoint_left.mp (disj i j hij) hi hj⟩
    · exact ⟨i₀, fun j hj => (h ⟨j,hj⟩).elim⟩
  choose q hq using assign
  let W := univ.filter fun x => ∃ i, x ∈ B i
  have mem (i) (x) (hx : x ∈ B i) : x ∈ W := mem_filter.mpr ⟨mem_univ _,i,hx⟩
  have hw : W.Nonempty := ⟨_, mem i₀ _ (List.getLast_mem (ne i₀))⟩
  have coh : Coherent G W q := by
    intro P step x hx y hy eq
    obtain ⟨i, hxi⟩ := (mem_filter.mp hx).2
    obtain ⟨j, hyj⟩ := (mem_filter.mp hy).2
    rw [hq x i hxi, hq y j hyj] at eq
    subst j
    refine constant_chain (path i) ?_ x hxi y hyj
    intro u hu v hv e
    exact step u (mem i u hu) v (mem i v hv) e ((hq u i hu).trans (hq v i hv).symm)
  obtain ⟨r, hr, hc⟩ := Coherent.complete hg W hw q coh
  have color : ∀ i, ∀ x ∈ B i, r x = i :=
    fun i x hx => (hr x (mem i x hx)).trans (hq x i hx)
  exact ⟨r, hc.branches (fun i => ⟨_,color i _ (List.getLast_mem (ne i))⟩), color⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem link {q : V → C} {i j : C} {x y : V}
    (hx : q x = i) (hy : q y = j) (e : G.Adj x y) : G.Linked q i j := by
  obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := e
  · exact ⟨e, Or.inl ⟨hx,hy⟩⟩
  · exact ⟨e, Or.inr ⟨hy,hx⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem link_symm {q : V → C} {i j : C} (e : G.Linked q i j) : G.Linked q j i := by
  obtain ⟨e, h⟩ := e
  exact ⟨e, h.symm⟩

end Obstruction
end Net
end Networks
