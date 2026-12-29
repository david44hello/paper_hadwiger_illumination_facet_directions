-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.FourCount

/-! # Strict orientation bound for a K₄ minor

Choose a minimal internal forest and six edges of the minor. A fundamental
cut of the forest splits one branch in two. One piece meets at most one of
the six edges. Four completions for every outside assignment would let us
point that one edge either way, so only the forest edge could compensate
for reversing all the other edges of this cut.
-/

@[expose] public section
noncomputable section
open Finset
namespace Networks
namespace Net.FourHalf
open Four

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Net V E} {q : V → Fin 4} {T : Finset E}

def Spans (G : Net V E) (q : V → Fin 4) (T : Finset E) : Prop :=
  ∀ S : Finset V, (∃ v ∈ S, ∃ w ∉ S, q v = q w) →
    ∃ e ∈ T, G.Crosses S e

structure Forest (G : Net V E) (q : V → Fin 4) (T : Finset E) : Prop where
  internal : ∀ e ∈ T, q (G.left e) = q (G.right e)
  spans : Spans G q T
  essential : ∀ e ∈ T, ∃ S : Finset V, G.Crosses S e ∧
    ∀ f ∈ T, G.Crosses S f → f = e

omit [Fintype V] [DecidableEq V] in
lemma exists_forest (h : G.Branches q) : ∃ T, Forest G q T := by
  classical
  let A := (univ : Finset (Finset E)).filter fun T =>
    (∀ e ∈ T, q (G.left e) = q (G.right e)) ∧ Spans G q T
  have hA : A.Nonempty := by
    refine ⟨univ.filter fun e => q (G.left e) = q (G.right e), mem_filter.mpr
      ⟨mem_univ _, fun _ he => (mem_filter.mp he).2, ?_⟩⟩
    intro S hS
    obtain ⟨e, he, hc⟩ := h.2 S hS
    exact ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩, hc⟩
  obtain ⟨T, hT, hmin⟩ := A.exists_min_image card hA
  obtain ⟨hi, hs⟩ := (mem_filter.mp hT).2
  refine ⟨T, hi, hs, ?_⟩
  intro e he
  have hfail : ¬ Spans G q (T.erase e) := by
    intro hsp
    exact (card_erase_lt_of_mem he).not_ge (hmin _ (mem_filter.mpr
      ⟨mem_univ _, fun f hf => hi f (mem_of_mem_erase hf), hsp⟩))
  unfold Spans at hfail
  push Not at hfail
  obtain ⟨S, hS, hno⟩ := hfail
  have only : ∀ f ∈ T, G.Crosses S f → f = e := by
    intro f hf hc
    by_contra hne
    exact hno f (mem_erase.mpr ⟨hne, hf⟩) hc
  obtain ⟨f, hf, hc⟩ := hs S hS
  exact ⟨S, only f hf hc ▸ hc, only⟩

omit [Fintype E] in
/-- One bit per branch and the differences across the forest determine all
vertex bits. This gives the only direction of the size estimate we need. -/
lemma Forest.size (h : Forest G q T) (hs : Function.Surjective q) :
    Fintype.card V ≤ T.card + 4 := by
  choose r hr using hs
  let enc : (V → Bool) → (↥T → Bool) × (Fin 4 → Bool) := fun p =>
    (fun e => decide (p (G.left e) = p (G.right e)), p ∘ r)
  have inj : Function.Injective enc := by
    intro p u he
    funext v
    by_contra hv
    let S := univ.filter fun w => p w = u w
    have hr' : r (q v) ∈ S := by
      exact mem_filter.mpr ⟨mem_univ _, congrFun (congrArg Prod.snd he) (q v)⟩
    obtain ⟨e, het, hc⟩ := h.spans S
      ⟨_, hr', v, fun hmem => hv (mem_filter.mp hmem).2, hr _⟩
    have hd := congrFun (congrArg Prod.fst he) ⟨e, het⟩
    simp only [enc] at hd
    apply hc
    simp only [S, mem_filter, mem_univ, true_and]
    have flip : ∀ i j k l : Bool, decide (i = j) = decide (k = l) →
        (i = k ↔ j = l) := by decide
    exact flip _ _ _ _ hd
  have le := Fintype.card_le_of_injective enc inj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin, ← pow_add] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

def hits (G : Net V E) (S : Finset V) (o : E → Bool) : Finset E :=
  univ.filter fun e => G.head o e ∈ S

variable {S : Finset V} {o p : E → Bool}

omit [Fintype V] [DecidableEq E] in
lemma mem_hits {e : E} : e ∈ hits G S o ↔ G.head o e ∈ S :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

lemma hits_card_eq (hd : G.indeg o = G.indeg p) (S : Finset V) :
    (hits G S o).card = (hits G S p).card := by
  unfold hits
  rw [← G.sum_indeg_on, ← G.sum_indeg_on, hd]

omit [Fintype V] in
lemma crosses_of_diff {e : E} (h : e ∈ hits G S o \ hits G S p) :
    G.Crosses S e ∧ o e ≠ p e := by
  simp only [mem_sdiff, mem_hits, head] at h
  unfold Crosses
  cases ho : o e <;> cases hp : p e <;> simp [ho, hp] at h <;> simp [h.1, h.2]

/-- The forest is forced by all remaining directions and the indegrees. -/
lemma Forest.unique (h : Forest G q T) (hd : G.indeg o = G.indeg p)
    (ho : ∀ f ∉ T, o f = p f) : o = p := by
  funext e
  by_cases he : e ∈ T
  · obtain ⟨S, hc, only⟩ := h.essential e he
    have sub {u v : E → Bool} (hu : ∀ f ∉ T, u f = v f)
        (hne : e ∉ hits G S u) : hits G S u ⊆ hits G S v := by
      intro f hf
      by_contra hnot
      obtain ⟨hx, hdiff⟩ := crosses_of_diff (mem_sdiff.mpr ⟨hf, hnot⟩)
      have hft : f ∈ T := Classical.byContradiction fun ht => hdiff (hu f ht)
      exact hne (only f hft hx ▸ hf)
    have heq : e ∈ hits G S o ↔ e ∈ hits G S p := by
      have hcard := hits_card_eq hd S
      constructor
      · intro h1
        by_contra h2
        exact h2 ((eq_of_subset_of_card_le (sub (fun f hf => (ho f hf).symm) h2)
          hcard.le).symm ▸ h1)
      · intro h2
        by_contra h1
        exact h1 ((eq_of_subset_of_card_le (sub ho h1) hcard.ge).symm ▸ h2)
    simp only [mem_hits, head] at heq
    cases ho' : o e <;> cases hp' : p e <;>
      simp [ho', hp'] at heq ⊢ <;> grind [Crosses]
  · exact ho e he

/-- On a cut of size at least three, reversing all but one crossing edge
from out to in cannot preserve the indegrees. -/
lemma cut_obstruction (hc : G.TripleCut) (hS : Proper S) (hd : G.indeg o = G.indeg p)
    (e : E) (h : ∀ f, f ≠ e → G.Crosses S f → G.head o f ∈ S ∧ G.head p f ∉ S) :
    False := by
  have h1 : hits G S p \ hits G S o ⊆ {e} := by
    intro f hf
    rw [mem_singleton]
    by_contra hne
    exact (h f hne (crosses_of_diff hf).1).2 (mem_filter.mp (mem_sdiff.mp hf).1).2
  have h2 : (univ.filter fun f => ¬ (G.left f ∈ S ↔ G.right f ∈ S)) ⊆
      insert e (hits G S o \ hits G S p) := by
    intro f hf
    by_cases hfe : f = e
    · exact mem_insert.mpr (.inl hfe)
    obtain ⟨hin, hout⟩ := h f hfe (mem_filter.mp hf).2
    simp [hits, hin, hout]
  have hs := card_le_card h1
  rw [card_singleton] at hs
  have h3 := (hc S hS).trans ((card_le_card h2).trans (card_insert_le _ _))
  have heq := hits_card_eq hd S
  have hp := card_sdiff_add_card_inter (hits G S p) (hits G S o)
  have ho := card_sdiff_add_card_inter (hits G S o) (hits G S p)
  rw [inter_comm] at hp
  omega

/-- Keep all edge labels after contracting branches, including the loops.
This allows the clique counting lemmas to work on the original edge type. -/
def quotientNet (G : Net V E) (q : V → Fin 4) : Net (Fin 4) E :=
  ⟨q ∘ G.left, q ∘ G.right⟩

def mask (T : Finset E) (o : E → Bool) (e : E) : Bool :=
  if e ∈ T then false else o e

lemma Forest.quotient_indeg (h : Forest G q T) (o : E → Bool) (i : Fin 4) :
    (quotientNet G q).indeg (mask T o) i =
      ∑ v ∈ univ.filter (fun v => q v = i), G.indeg o v := by
  rw [G.sum_indeg_on, indeg]
  congr 1
  ext e
  have hh : (quotientNet G q).head (mask T o) e = q (G.head o e) := by
    by_cases he : e ∈ T
    · cases ho : o e <;> simp [head, mask, quotientNet, he, ho, h.internal e he]
    · cases ho : o e <;> simp [head, mask, quotientNet, he, ho]
  simp [hh]

variable {a x y z : Fin 4}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma Forest.external (h : Forest G q T) {e : E}
    (hl : Link (quotientNet G q) a x e) (hne : a ≠ x) : e ∉ T := by
  intro he
  have hi := h.internal e he
  simp only [Link, quotientNet, Function.comp_apply] at hl
  grind

variable (K : Clique (quotientNet G q) a x y z)

omit [Fintype V] [DecidableEq V] [Fintype E] in
lemma Forest.disjoint (h : Forest G q T) : Disjoint T K.core := by
  rw [Finset.disjoint_left]
  intro e he hk
  simp only [Clique.core, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.external K.lax K.nax he
  · exact h.external K.lay K.nay he
  · exact h.external K.lxy K.nxy he
  · exact h.external K.laz K.naz he
  · exact h.external K.lxz K.nxz he
  · exact h.external K.lyz K.nyz he

lemma triangles_strict (i j k v : Bool) :
    ((triangles i j k).filter fun t => t.1 ≠ v).card < 4 := by
  cases i <;> cases j <;> cases k <;> cases v <;> decide

omit [Fintype V] [DecidableEq V] in
lemma rest_eq (h : ∀ e ∉ T ∪ K.core, o e = p e) :
    K.rest (mask T o) = K.rest (mask T p) := by
  funext e
  have hk := mem_compl.mp e.property
  by_cases he : e.val ∈ T
  · simp [Clique.rest, mask, he]
  · simp [Clique.rest, mask, he, h e.val (by simp [he, hk])]

/-- Fix the bits off the forest and the six selected links. There are at
most four extensions. In a full fiber either direction of ax occurs. -/
lemma fiber_bound (h : Forest G q T) (L : Finset (E → Bool))
    (hd : ∀ o ∈ L, ∀ p ∈ L, G.indeg o = G.indeg p)
    (hr : ∀ o ∈ L, ∀ p ∈ L, ∀ e ∉ T ∪ K.core, o e = p e) :
    L.card ≤ 4 ∧ (4 ≤ L.card → ∀ r : E → Bool, ∃ o ∈ L, o K.ax = r K.ax) := by
  rcases L.eq_empty_or_nonempty with hem | ⟨u, hu⟩
  · simp [hem]
  let d := (quotientNet G q).indeg (mask T u)
  let s := K.rest (mask T u)
  let f := fun o => K.tri (mask T o)
  have hd' (o) (ho : o ∈ L) : (quotientNet G q).indeg (mask T o) = d := by
    funext i
    dsimp [d]
    rw [h.quotient_indeg, h.quotient_indeg, hd o ho u hu]
  have inj : Set.InjOn f ↑L := by
    intro o ho p hp ht
    have hm := K.tri_injective ((hd' o ho).trans (hd' p hp).symm)
      (rest_eq K (hr o ho p hp)) ht
    apply h.unique (hd o ho p hp)
    intro e he
    simpa [mask, he] using congrFun hm e
  have maps : Set.MapsTo f ↑L ↑(K.possible d s) := by
    intro o ho
    exact K.tri_mem (hd' o ho) (rest_eq K (hr o ho u hu))
  have bound : (K.possible d s).card ≤ 4 := (triangles_card _ _ _).1
  refine ⟨(card_le_card_of_injOn _ maps inj).trans bound, ?_⟩
  intro hfull r
  by_contra hmiss
  let v := towards (quotientNet G q) a r K.ax
  have small : ((K.possible d s).filter fun t => t.1 ≠ v).card < 4 :=
    triangles_strict _ _ _ _
  apply small.not_ge
  refine hfull.trans (card_le_card_of_injOn f ?_ inj)
  intro o ho
  refine mem_filter.mpr ⟨maps ho, fun he => hmiss ⟨o, ho, ?_⟩⟩
  have ht := K.lax.towards_inj K.nax (o := mask T o) (r := r) he
  simpa [mask, h.external K.lax K.nax] using ht

/-- Under failure of the strict bound, we can prescribe the directions
off the forest and clique, as well as the direction of ax. -/
lemma saturation (h : Forest G q T) (hs : Function.Surjective q)
    {c : V → ℕ} (hlarge : 2 ^ (G.dim - 1) ≤ G.count c) (r : E → Bool) :
    ∃ o, G.indeg o = c ∧ o K.ax = r K.ax ∧ ∀ f ∉ T ∪ K.core, o f = r f := by
  let D := (T ∪ K.core)ᶜ
  let π : (E → Bool) → (↥D → Bool) := fun o e => o e
  let L := univ.filter fun o => G.indeg o = c
  let fiber (s : ↥D → Bool) := L.filter fun o => π o = s
  have total : G.count c = ∑ s, (fiber s).card :=
    card_eq_sum_card_fiberwise (s := L) (f := π) (fun _ _ => mem_univ _)
  have bound (s) : (fiber s).card ≤ 4 ∧
      (4 ≤ (fiber s).card → ∀ p : E → Bool, ∃ o ∈ fiber s, o K.ax = p K.ax) := by
    apply fiber_bound K h
    · intro o ho p hp
      exact ((mem_filter.mp (mem_filter.mp ho).1).2).trans
        ((mem_filter.mp (mem_filter.mp hp).1).2).symm
    · intro o ho p hp f hf
      have he := (mem_filter.mp ho).2.trans (mem_filter.mp hp).2.symm
      exact congrFun he ⟨f, mem_compl.mpr hf⟩
  have size : (∑ _ : ↥D → Bool, 4 : ℕ) ≤ 2 ^ (G.dim - 1) := by
    have hD : D.card + (T.card + 6) = Fintype.card E := by
      rw [← K.core_card, ← card_union_of_disjoint (h.disjoint K)]
      exact card_compl_add_card _
    have hv := h.size hs
    simp only [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
    rw [show 4 = (2 : ℕ) ^ 2 by decide, ← pow_add]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr
    unfold dim
    omega
  have hfull : 4 ≤ (fiber (π r)).card := by
    by_contra! hsmall
    rw [total] at hlarge
    exact (sum_lt_sum (fun s _ => (bound s).1) ⟨π r, mem_univ _, hsmall⟩).not_ge
      (size.trans hlarge)
  obtain ⟨o, ho, hr⟩ := (bound (π r)).2 hfull r
  obtain ⟨hol, he⟩ := mem_filter.mp ho
  exact ⟨o, (mem_filter.mp hol).2, hr, fun f hf => congrFun he ⟨f, mem_compl.mpr hf⟩⟩

/-- A cut with just one forest edge and at most the chosen ax link
from the clique witnesses strictness. -/
lemma strict_of_cut (h : Forest G q T) (hs : Function.Surjective q)
    (hc : G.TripleCut) (hS : Proper S) {e : E}
    (ht : ∀ f ∈ T, G.Crosses S f → f = e)
    (hk : ∀ f ∈ K.core, G.Crosses S f → f = K.ax) (c : V → ℕ) :
    G.count c < 2 ^ (G.dim - 1) := by
  by_contra! hlarge
  have prescribe (r : E → Bool) :
      ∃ o, G.indeg o = c ∧ ∀ f, f ≠ e → G.Crosses S f → o f = r f := by
    obtain ⟨o, ho, hax, hr⟩ := saturation K h hs hlarge r
    refine ⟨o, ho, ?_⟩
    intro f hne hcross
    by_cases hf : f ∈ K.core
    · rw [hk f hf hcross, hax]
    exact hr f (fun hm => (mem_union.mp hm).elim
      (fun hft => hne (ht f hft hcross)) hf)
  obtain ⟨o, ho, hi⟩ := prescribe (fun f => decide (G.left f ∈ S))
  obtain ⟨p, hp, hu⟩ := prescribe (fun f => decide (G.left f ∉ S))
  apply cut_obstruction hc hS (ho.trans hp.symm) e
  intro f hne hcross
  by_cases hl : G.left f ∈ S
  · have hr : G.right f ∉ S := fun hr => hcross (iff_of_true hl hr)
    simp [head, hi f hne hcross, hu f hne hcross, hl, hr]
  · have hr : G.right f ∈ S := by
      by_contra hn
      exact hcross (iff_of_false hl hn)
    simp [head, hi f hne hcross, hu f hne hcross, hl, hr]

/-- The endpoint in branch a of an edge linking a to another branch. -/
def atBranch (G : Net V E) (q : V → Fin 4) (a : Fin 4) (f : E) : V :=
  if q (G.left f) = a then G.left f else G.right f

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma misses_of_link {f : E} (hl : Link (quotientNet G q) a x f) (hne : a ≠ x)
    (hs : ∀ v ∈ S, q v = a) (hout : atBranch G q a f ∉ S) : ¬ G.Crosses S f := by
  simp only [atBranch, Link, quotientNet, Function.comp_apply, Crosses] at *
  grind

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
lemma misses_of_other {f : E} (hl : Link (quotientNet G q) x y f)
    (hx : a ≠ x) (hy : a ≠ y) (hs : ∀ v ∈ S, q v = a) : ¬ G.Crosses S f := by
  simp only [Link, quotientNet, Function.comp_apply, Crosses] at *
  grind

/-- If the a-ends of ay and az fall on the same side of a fundamental cut,
use the other piece of branch a. -/
lemma strict_of_pair (h : Forest G q T) (hs : Function.Surjective q)
    (hc : G.TripleCut) {e : E} (he : e ∈ T) (ha : q (G.left e) = a)
    {W : Finset V} (hw : G.Crosses W e) (ht : ∀ f ∈ T, G.Crosses W f → f = e)
    (hpair : atBranch G q a K.ay ∈ W ↔ atBranch G q a K.az ∈ W) (c : V → ℕ) :
    G.count c < 2 ^ (G.dim - 1) := by
  let S := univ.filter fun v => q v = a ∧ ¬ (v ∈ W ↔ atBranch G q a K.ay ∈ W)
  have hsub (v) (hv : v ∈ S) : q v = a := (mem_filter.mp hv).2.1
  have hcross : G.Crosses S e := by
    have hr := (h.internal e he).symm.trans ha
    simp only [Crosses, S, mem_filter, mem_univ, true_and, ha, hr] at hw ⊢
    tauto
  have hS : Proper S := by
    constructor
    · by_contra hn
      apply hcross
      simp [not_nonempty_iff_eq_empty.mp hn]
    · intro hu
      apply hcross
      simp [hu]
  apply strict_of_cut K h hs hc hS (e := e) _ _ c
  · intro f hf hx
    apply ht f hf
    intro hfw
    exact hx (by simp [S, h.internal f hf, hfw])
  · have hy : atBranch G q a K.ay ∉ S := by simp [S]
    have hz : atBranch G q a K.az ∉ S := by simp [S, hpair]
    intro f hf hx
    simp only [Clique.core, mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim (misses_of_link K.lay K.nay hsub hy hx)
    · exact False.elim (misses_of_other K.lxy K.nax K.nay hsub hx)
    · exact False.elim (misses_of_link K.laz K.naz hsub hz hx)
    · exact False.elim (misses_of_other K.lxz K.nax K.naz hsub hx)
    · exact False.elim (misses_of_other K.lyz K.nay K.naz hsub hx)

lemma labels (a : Fin 4) : ∃ x y z : Fin 4,
    a ≠ x ∧ a ≠ y ∧ x ≠ y ∧ a ≠ z ∧ x ≠ z ∧ y ≠ z := by
  revert a
  decide

/-- Two of the three chosen links at the split branch have their endpoints
in the same piece. Name them ay and az. -/
lemma strict (hn : 4 < Fintype.card V) (hc : G.TripleCut) (hm : G.HasFour)
    (c : V → ℕ) : G.count c < 2 ^ (G.dim - 1) := by
  obtain ⟨q, hq, hl⟩ := hm
  obtain ⟨T, h⟩ := exists_forest hq
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < T.card from by have := h.size hq.1; omega)
  obtain ⟨W, hw, ht⟩ := h.essential e he
  let a := q (G.left e)
  obtain ⟨x, y, z, hax, hay, hxy, haz, hxz, hyz⟩ := labels a
  have links (i j : Fin 4) (hne : i ≠ j) : ∃ f, Link (quotientNet G q) i j f :=
    hl i j hne
  obtain ⟨ax, lax⟩ := links a x hax
  obtain ⟨ay, lay⟩ := links a y hay
  obtain ⟨az, laz⟩ := links a z haz
  have finish {i j k : Fin 4} {u v w : E}
      (hi : a ≠ i) (hj : a ≠ j) (hij : i ≠ j) (hk : a ≠ k) (hik : i ≠ k) (hjk : j ≠ k)
      (li : Link (quotientNet G q) a i u) (lj : Link (quotientNet G q) a j v)
      (lk : Link (quotientNet G q) a k w)
      (hp : atBranch G q a v ∈ W ↔ atBranch G q a w ∈ W) :
      G.count c < 2 ^ (G.dim - 1) := by
    obtain ⟨ij, lij⟩ := links i j hij
    obtain ⟨ik, lik⟩ := links i k hik
    obtain ⟨jk, ljk⟩ := links j k hjk
    let K : Clique (quotientNet G q) a i j k :=
      ⟨u, v, ij, w, ik, jk, li, lj, lij, lk, lik, ljk, hi, hj, hij, hk, hik, hjk⟩
    exact strict_of_pair K h hq.1 hc he rfl hw ht hp c
  by_cases h1 : atBranch G q a ay ∈ W ↔ atBranch G q a az ∈ W
  · exact finish hax hay hxy haz hxz hyz lax lay laz h1
  by_cases h2 : atBranch G q a ax ∈ W ↔ atBranch G q a az ∈ W
  · exact finish hay hax hxy.symm haz hyz hxz lay lax laz h2
  exact finish haz hax hxz.symm hay hyz.symm hxy laz lax lay (by tauto)

end Net.FourHalf

namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Net V E} {b : V → ℝ}

/-- Lemma 4.1, the K₄ minor case. -/
theorem Valid.count_lt_half_of_hasFour (_h : G.Valid b) (hn : 4 < Fintype.card V)
    (hc : G.TripleCut) (hm : G.HasFour) (c : V → ℕ) :
    G.count c < 2 ^ (G.dim - 1) :=
  FourHalf.strict hn hc hm c

end Net
end Networks
