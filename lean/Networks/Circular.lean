-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Extensions
public import Networks.Hall
public import Networks.Prefix
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max

/-! # Proposition 2.3. A single demand from a noncrossing circular order

Two side changes along paths replace the topological separation argument.
For the cut reduction, split either disconnected shore and induct on the
number of crossing edges. We prove both orientations of each cut together.
-/

@[expose] public section

noncomputable section
namespace Networks
open Finset

set_option autoImplicit false

variable {V E : Type}

private theorem proper_compl [Fintype V] [DecidableEq V] {S : Finset V} (hs : Proper S) :
    Proper Sᶜ :=
  ⟨ne_empty_iff_nonempty.mp (mt (compl_eq_empty_iff S).mp hs.2),
    (compl_ne_univ_iff_nonempty S).mpr hs.1⟩

namespace Net

/-- An edge with the indicated endpoints, in either order. -/
def Adj (G : Net V E) (x y : V) : Prop :=
  ∃ e, (G.left e = x ∧ G.right e = y) ∨ (G.left e = y ∧ G.right e = x)

theorem Adj.symm {G : Net V E} {x y : V} (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.symm⟩

/-- No two unordered edges have endpoints in strictly alternating order. -/
def NoAlternation [Fintype V] (G : Net V E) (f : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ ⦃i j k l : V⦄, f i < f j → f j < f k → f k < f l → G.Adj i k → G.Adj j l → False

/-- Every two vertices of the shore can be joined by a path staying in it. -/
def ConnectedOn (G : Net V E) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S,
    Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ G.Adj u v) x y

variable {G : Net V E} {S T : Finset V}

/-- A path from one side of a predicate to the other has a step across it. -/
theorem ConnectedOn.side_change (hS : G.ConnectedOn S) (P : V → Prop)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (px : P x) (py : ¬ P y) :
    ∃ u ∈ S, ∃ v ∈ S, G.Adj u v ∧ P u ∧ ¬ P v := by
  have path := hS x hx y hy
  clear hy
  induction path with
  | refl => exact (py px).elim
  | @tail u v _ step ih =>
    by_cases pu : P u
    · exact ⟨u, step.1, v, step.2.1, step.2.2, pu, py⟩
    · exact ih pu

section Order
variable [Fintype V] {f : V ≃ Fin (Fintype.card V)}

private theorem outside {a c z : V} (ha : a ∈ S) (hc : c ∈ S)
    (hz : z ∈ T) (hd : Disjoint S T) (h : ¬ (f a < f z ∧ f z < f c)) :
    f z < f a ∨ f c < f z := by
  have hza : f a ≠ f z := fun e => disjoint_left.mp hd ha (f.injective e ▸ hz)
  have hzc : f c ≠ f z := fun e => disjoint_left.mp hd hc (f.injective e ▸ hz)
  rcases lt_or_gt_of_ne hza with haz | hza'
  · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hzc' => h ⟨haz, hzc'⟩) hzc)
  · exact Or.inl hza'

/-- A disjoint connected set cannot meet both open arcs of an edge. -/
private theorem NoAlternation.no_straddle (hn : G.NoAlternation f)
    (hd : Disjoint S T) (ht : G.ConnectedOn T)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ S) (hd' : d ∈ T)
    (he : G.Adj a c) (hab : f a < f b) (hbc : f b < f c)
    (hout : ¬ (f a < f d ∧ f d < f c)) : False := by
  obtain ⟨w, _, z, hz, hwz, ⟨haw, hwc⟩, hzo⟩ :=
    ht.side_change (fun x => f a < f x ∧ f x < f c) hb hd' ⟨hab, hbc⟩ hout
  rcases outside ha hc hz hd hzo with hza | hcz
  · exact hn hza haw hwc hwz.symm he
  · exact hn haw hwc hcz he hwz

/-- Disjoint connected sets cannot have alternating vertices. The path in
`S` first supplies an edge separating the two vertices of `T`. A path in
`T` would then have to cross that edge. -/
theorem NoAlternation.connected_sides (hn : G.NoAlternation f)
    (hd : Disjoint S T) (hs : G.ConnectedOn S) (ht : G.ConnectedOn T)
    {a b c d : V} (ha : a ∈ S) (hb : b ∈ T) (hc : c ∈ S) (hd' : d ∈ T)
    (hab : f a < f b) (hbc : f b < f c) (hcd : f c < f d) : False := by
  obtain ⟨u, hu, v, hv, huv, ⟨hbu, hud⟩, hvo⟩ :=
    hs.side_change (fun x => f b < f x ∧ f x < f d) hc ha ⟨hbc, hcd⟩
      (fun h => hab.not_gt h.1)
  rcases outside hb hd' hv hd.symm hvo with hvb | hdv
  · exact hn.no_straddle hd ht hv hb hu hd' huv.symm hvb hbu (fun h => hud.not_gt h.2)
  · exact hn.no_straddle hd ht hu hd' hv hb huv hud hdv (fun h => hbu.not_gt h.1)

variable [DecidableEq V]

/-- The shore omitting the first vertex of the order is a linear interval.
Any hole between its extreme vertices gives four alternating vertices. -/
theorem NoAlternation.interval_of_first_outside (hn : G.NoAlternation f)
    (hne : S.Nonempty) (hs : G.ConnectedOn S) (ht : G.ConnectedOn Sᶜ)
    {z : V} (hz : z ∉ S) (hzmin : ∀ v, f z ≤ f v) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ Fintype.card V ∧
      S = univ.filter (fun v => i ≤ (f v).val ∧ (f v).val < j) := by
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hne
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image f hne
  have hza := (hzmin a).lt_of_ne (fun e => hz (f.injective e ▸ ha))
  refine ⟨(f a).val, (f c).val.succ, Nat.le_succ_of_le (hmin c hc), (f c).isLt, ?_⟩
  ext v
  simp only [mem_filter, mem_univ, true_and, Nat.lt_succ_iff]
  constructor
  · intro hv
    exact ⟨hmin v hv, hmax v hv⟩
  · rintro ⟨hav, hvc⟩
    by_contra hv
    have hav' : f a < f v := lt_of_le_of_ne hav (fun e => hv (f.injective e ▸ ha))
    have hvc' : f v < f c := lt_of_le_of_ne hvc (fun e => hv (f.injective e ▸ hc))
    have hdis : Disjoint Sᶜ S := disjoint_left.mpr fun _ hl hr => mem_compl.mp hl hr
    exact hn.connected_sides hdis ht hs (mem_compl.mpr hz) ha (mem_compl.mpr hv) hc hza hav' hvc'

/-- A demand with the correct total and interval discrepancy below one
also has discrepancy below one on every bond, including wrapping shores. -/
theorem NoAlternation.bond_error (hn : G.NoAlternation f)
    {b : V → ℝ} {c : V → ℕ} (hzero : (∑ v, Extensions.err b c v) = 0)
    (hint : ∀ i j : ℕ, i ≤ j → j ≤ Fintype.card V →
      |∑ v ∈ univ.filter (fun v => i ≤ (f v).val ∧ (f v).val < j),
        Extensions.err b c v| < 1)
    (hp : Proper S) (hs : G.ConnectedOn S) (ht : G.ConnectedOn Sᶜ) :
    |∑ v ∈ S, Extensions.err b c v| < 1 := by
  obtain ⟨z, _, hmin⟩ := univ.exists_min_image f (hp.1.mono (subset_univ _))
  have hzmin : ∀ v, f z ≤ f v := fun v => hmin v (mem_univ _)
  by_cases hz : z ∈ S
  · obtain ⟨i, j, hij, hj, hI⟩ := hn.interval_of_first_outside (proper_compl hp).1
      ht (by simpa) (by simpa) hzmin
    have hsum := sum_add_sum_compl S (Extensions.err b c)
    rw [hzero] at hsum
    rw [eq_neg_of_add_eq_zero_left hsum, abs_neg, hI]
    exact hint i j hij hj
  · obtain ⟨i, j, hij, hj, hI⟩ := hn.interval_of_first_outside hp.1 hs ht hz hzmin
    rw [hI]
    exact hint i j hij hj

end Order

section CutReduction

open Extensions
variable [DecidableEq V]

/-- Split a disconnected shore at the vertices reachable from a fixed vertex. -/
private theorem split_shore (hs : ¬ G.ConnectedOn S) :
    ∃ I J : Finset V, I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧
      Separated G I J ∧ I ∪ J = S := by
  classical
  simp only [ConnectedOn, not_forall] at hs
  obtain ⟨x, hx, y, hy, hn⟩ := hs
  let reach := Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ G.Adj u v) x
  let I := S.filter reach
  have hi : x ∈ I := mem_filter.mpr ⟨hx, .refl⟩
  have hj : y ∈ S \ I := mem_sdiff.mpr ⟨hy, fun h => hn (mem_filter.mp h).2⟩
  have step {u v : V} (hu : u ∈ I) (hv : v ∈ S \ I) (he : G.Adj u v) : False := by
    obtain ⟨huS, hr⟩ := mem_filter.mp hu
    obtain ⟨hvS, hvI⟩ := mem_sdiff.mp hv
    exact hvI (mem_filter.mpr ⟨hvS, hr.tail ⟨huS, hvS, he⟩⟩)
  refine ⟨I, S \ I, ⟨x, hi⟩, ⟨y, hj⟩, disjoint_sdiff_self_right, ?_,
    union_sdiff_of_subset (filter_subset _ _)⟩
  intro e
  have he : G.Adj (G.left e) (G.right e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨fun hl hr => step hl hr he, fun hl hr => step hr hl he.symm⟩

variable [Fintype V] [Fintype E]

private def cutEdges (G : Net V E) (S : Finset V) : Finset E := by
  classical
  exact univ.filter (G.Crosses S)

omit [DecidableEq V] [Fintype V] in
private theorem mem_cutEdges {e : E} : e ∈ G.cutEdges S ↔ G.Crosses S e := by
  classical
  simp [cutEdges]

private theorem cutEdges_compl (G : Net V E) (S : Finset V) :
    G.cutEdges Sᶜ = G.cutEdges S := by
  ext e
  simp only [mem_cutEdges, Crosses, mem_compl, not_iff_not]

/-- The other piece has an edge leaving the shore, so the split strictly
reduces the number of crossing edges. -/
private theorem cutEdges_lt (hg : G.Connected) {I J : Finset V} (hj : Proper J)
    (hd : Disjoint I J) (hsep : Separated G I J) :
    (G.cutEdges I).card < (G.cutEdges (I ∪ J)).card := by
  have sub : G.cutEdges I ⊆ G.cutEdges (I ∪ J) := by
    intro e
    have he := hsep e
    simp only [mem_cutEdges, Crosses, mem_union]
    grind
  apply card_lt_card
  apply (ssubset_iff_of_subset sub).mpr
  obtain ⟨e, _, hc⟩ := hg J hj
  refine ⟨e, ?_⟩
  have he := hsep e
  have hl : G.left e ∈ I → G.left e ∉ J := fun h => disjoint_left.mp hd h
  have hr : G.right e ∈ I → G.right e ∉ J := fun h => disjoint_left.mp hd h
  simp only [mem_cutEdges, Crosses, mem_union] at hc ⊢
  grind

/-- Bond induction for a property invariant under interchanging the shores.
When one shore splits into two separated pieces, each piece has strictly
fewer crossing edges than the original shore. -/
theorem Connected.induction_on_bonds (hg : G.Connected) (P : Finset V → Prop)
    (flip : ∀ U, P Uᶜ → P U)
    (join : ∀ I J, Disjoint I J → Separated G I J → P I → P J → P (I ∪ J))
    (bond : ∀ U, Proper U → G.ConnectedOn U → G.ConnectedOn Uᶜ → P U)
    (S : Finset V) (hp : Proper S) : P S := by
  induction S using (measure (fun U => (G.cutEdges U).card)).wf.induction with
  | h S ih =>
    have split {U : Finset V} (he : G.cutEdges U = G.cutEdges S) (hu : Proper U)
        (hn : ¬ G.ConnectedOn U) : P U := by
      obtain ⟨I, J, hi, hj, hd, hsep, rfl⟩ := split_shore hn
      have hpi : Proper I := ⟨hi, fun heq => hu.2 (by simp [heq])⟩
      have hpj : Proper J := ⟨hj, fun heq => hu.2 (by simp [heq])⟩
      have hsep' : Separated G J I := fun e => (hsep e).symm
      apply join I J hd hsep
      · refine ih I ?_ hpi
        change (G.cutEdges I).card < (G.cutEdges S).card
        rw [← he]
        exact cutEdges_lt hg hpj hd hsep
      · refine ih J ?_ hpj
        change (G.cutEdges J).card < (G.cutEdges S).card
        rw [← he, union_comm]
        exact cutEdges_lt hg hpi hd.symm hsep'
    by_cases hs : G.ConnectedOn S
    · by_cases ht : G.ConnectedOn Sᶜ
      · exact bond S hp hs ht
      · exact flip S (split (cutEdges_compl G S) (proper_compl hp) ht)
    · exact split rfl hp hs

end CutReduction
end Net

variable [Fintype V] [DecidableEq V] [Fintype E]
variable {G : Net V E} {b : V → ℝ} {c : V → ℕ} {F : Finset V → ℕ} {r : ℕ}

namespace Extensions

/-- For either cut count, inequalities on bonds suffice. On the opposite
shore use the common total of the demand and the edge count. -/
theorem Cut.of_bonds (H : Cut G b F r) (hg : G.Connected)
    (hc : (∑ v, c v) = Fintype.card E)
    (hb : ∀ S : Finset V, Proper S → G.ConnectedOn S → G.ConnectedOn Sᶜ →
      (∑ v ∈ S, c v) + r ≤ F S)
    (S : Finset V) (hp : Proper S) : (∑ v ∈ S, c v) + r ≤ F S := by
  let D := fun U : Finset V => (∑ v ∈ U, c v) + r ≤ F U
  suffices D S ∧ D Sᶜ from this.1
  refine hg.induction_on_bonds (fun U => D U ∧ D Uᶜ) ?_ ?_ ?_ S hp
  · intro U h
    exact ⟨by simpa using h.2, h.1⟩
  · rintro I J hd hsep ⟨hi, hic⟩ ⟨hj, hjc⟩
    unfold D at hi hic hj hjc ⊢
    constructor
    · rw [H.add_parts hd hsep, sum_union hd]
      omega
    · have hu := sum_add_sum_compl (I ∪ J) c
      rw [sum_union hd] at hu
      have hi' := sum_add_sum_compl I c
      have hj' := sum_add_sum_compl J c
      have ho := H.add_opposite hd hsep
      omega
  · intro U hu hs ht
    exact ⟨hb U hu hs ht, hb Uᶜ (proper_compl hu) ht (by simpa)⟩

/-- The same rounding criterion applies to capacity and to the set of
allowed edges at any point. -/
theorem Cut.of_bond_error (H : Cut G b F r) (hg : G.Connected)
    (hc : (∑ v, c v) = Fintype.card E)
    (herr : ∀ S : Finset V, Proper S → G.ConnectedOn S → G.ConnectedOn Sᶜ →
      |∑ v ∈ S, err b c v| < 1)
    (S : Finset V) (hp : Proper S) : (∑ v ∈ S, c v) + r ≤ F S := by
  refine H.of_bonds hg hc ?_ S hp
  intro U hu hs ht
  exact H.integral hu 0 (by simpa using (abs_lt.mp (herr U hu hs ht)).2)

end Extensions

namespace Net
open Extensions

/-- Proposition 2.3, with the common demand given explicitly by successive
differences of floors of the totals in the noncrossing order. -/
theorem Valid.circular_prefix (hv : G.Valid b) (f : V ≃ Fin (Fintype.card V))
    (hn : G.NoAlternation f) :
    G.Usable (prefixFloorRound f b) ∧
      ∀ p ∈ G.body b, G.Realizes (prefixFloorRound f b) p := by
  classical
  have hg : G.Connected := hv.2.2.2.1
  have hb := G.demands_nonneg hv
  have hsum := G.sum_demands hv
  let g := prefixFloorRound f b
  have hm : (∑ v, g v) = Fintype.card E := sum_prefixFloorRound_eq f b hb hsum
  have hzero : (∑ v, err b g v) = 0 := by
    unfold err
    rw [sum_sub_distrib, ← Nat.cast_sum, hm, hsum, sub_self]
  have herr (S : Finset V) (hp : Proper S) (hs : G.ConnectedOn S) (ht : G.ConnectedOn Sᶜ) :
      |∑ v ∈ S, err b g v| < 1 :=
    hn.bond_error hzero (fun _ _ hij hj => prefixFloorRound_interval f b hb hij hj) hp hs ht
  constructor
  · intro S hp
    exact (capacity_cut G (G.cut_lower hv)).of_bond_error hg hm herr S hp
  · intro p hp
    have H := allowed_cut G p (G.allowed_lower hp)
    apply (G.hall g p hm).mpr
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    by_cases hu : S = univ
    · rw [hu, hm, H.full]
    · exact H.of_bond_error hg hm herr S ⟨hne, hu⟩

/-- The combinatorial conclusion of Proposition 2.3. One usable demand
works simultaneously at every point of the body. -/
theorem Valid.circular (hv : G.Valid b) (f : V ≃ Fin (Fintype.card V))
    (hn : G.NoAlternation f) :
    ∃ c, G.Usable c ∧ ∀ p ∈ G.body b, G.Realizes c p :=
  ⟨prefixFloorRound f b, hv.circular_prefix f hn⟩

end Net
end Networks
