-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Common
public import Networks.Four
public import Networks.FourHalf
public import Networks.FiveHalf
public import Networks.Obstruction
public import Networks.Path
public import Networks.Scc
public import Networks.ReversePath
public import Networks.InteriorCount
public import Networks.DAGEnds
public import Networks.DAGWeights
public import Networks.TopOrder
public import Networks.Vertex

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

theorem Valid.no_crossing {G : Net V E} (hv : G.Valid b)
    (hn : ∃ f, G.NoAlternation f) : Hadwiger (G.body b) G.dim := by
  obtain ⟨f,hf⟩ := hn
  obtain ⟨c,hu,hc⟩ := hv.circular f hf
  exact hv.single_demand c hu hc

/-- Lemma 4.1. Every demand, including a nonrealizable one, costs less than half. -/
theorem Valid.count_lt_half {G : Net V E} (hv : G.Valid b)
    (hn : 4 < Fintype.card V) (ht : G.TripleCut)
    (halt : ¬ ∃ f, G.NoAlternation f) (c : V → ℕ) :
    G.count c < 2^(G.dim - 1) := by
  by_cases h4 : G.HasFour
  · exact hv.count_lt_half_of_hasFour hn ht h4 c
  have h5 := (hv.2.2.2.1.noAlternation_or_hasFour_or_hasFive.resolve_left halt).resolve_left h4
  exact five_half hv ht h4 h5 c

private theorem away_source {C : Type} [Fintype C] [DecidableEq C]
    {D : Net C E} {a z : C} (hend : D.Ends a z) (w : E → ℝ) :
    D.Outflow w {a} = ∑ e : E with D.left e = a, w e := by
  simp [Outflow,hend.source]

/-- Enumerate a family of usable reversals common to all points matched
by a demand whose positive excess is less than two. -/
theorem repair_list (hv : G.Valid b) (ht : G.TripleCut)
    (c : V → ℕ) (hnu : ¬ G.Usable c)
    (he : (∑ v, max ((c v : ℝ) - b v) 0) < 2)
    (o : E → Bool) (ho : G.indeg o = c) :
    ∃ L : Finset (E → Bool), L.card ≤ 2^(G.dim - 1) ∧
      (∀ u ∈ L, G.Usable (G.indeg u)) ∧
      ∀ x ∈ G.body b, G.Realizes c x → ∃ u ∈ L, Respects u x := by
  classical
  obtain ⟨C,⟨hC⟩,q,hq⟩ := G.exists_components ho
  letI : Fintype C := hC
  let D := G.dag q o
  obtain ⟨a,z,hend,hsource,hpos⟩ := hq.exists_ends hv hnu he
  obtain ⟨r,hr⟩ := hq.ascending
  have htop : ∃ f : C → ℕ, ∀ e, f (D.left e) < f (D.right e) :=
    ⟨r, fun e => hr e.val e.property⟩
  obtain ⟨f,hf⟩ := D.exists_topological_order htop
  have htD := hq.tripleCut_dag ht
  obtain ⟨L,hL,hflow,hsel⟩ := D.path_selection a z f hend.ne hf hend.source
    hend.sink hend.prev hend.next htD
  let U := univ.filter fun u => G.indeg u = c
  let A := (U ×ˢ L).image fun w => G.changeAlong q w.1 w.2
  refine ⟨A, ?_, ?_, ?_⟩
  · have hsz := hq.card_le
    have hdc : Fintype.card C ≤ Fintype.card (G.Outside q) :=
      D.card_vertices_le_edges hend htD
    have hcv := Fintype.card_le_of_surjective q hq.onto
    apply card_image_le.trans
    rw [card_product]
    refine (Nat.mul_le_mul hq.count_le hL).trans ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold dim
    omega
  · intro u hu
    obtain ⟨⟨v,P⟩,hvp,rfl⟩ := mem_image.mp hu
    obtain ⟨hu',hp'⟩ := mem_product.mp hvp
    exact G.usable_changeAlong hq hv a z hend hpos P (hflow P hp') v (mem_filter.mp hu').2
  intro x hx hcx
  obtain ⟨u,hu,hr'⟩ := hcx
  have hstart : 1 ≤ (∑ e : G.Outside q with D.left e = a, G.away q o x e) := by
    rw [← away_source hend, hq.outflow_away hx]
    exact hsource
  have hsets : ∀ S : Finset C, a ∈ S → z ∉ S → 0 < D.Outflow (G.away q o x) S := by
    intro S ha hz
    rw [hq.outflow_away hx]
    exact hpos S ha hz
  obtain ⟨P,hP,hP'⟩ := hsel _ (hq.away_bounds hx hu hr') hstart hsets
  exact ⟨_,mem_image.mpr ⟨(u,P),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hu⟩,hP⟩,rfl⟩,hq.respects_changeAlong hu hr' P hP'⟩

def GoodList (b : V → ℝ) (c : V → ℕ) (L : Finset (E → Bool)) : Prop :=
  (∀ u ∈ L, G.Usable (G.indeg u)) ∧
    ∀ x ∈ G.body b, G.Realizes c x → ∃ u ∈ L, Respects u x

theorem good_of_usable (b : V → ℝ) (c : V → ℕ) (hu : G.Usable c) :
    ∃ L, L.card = G.count c ∧ G.GoodList b c L := by
  refine ⟨univ.filter (fun u => G.indeg u = c),rfl,?_,?_⟩
  · intro u hu'
    rw [(mem_filter.mp hu').2]
    exact hu
  · rintro x _ ⟨u,hc,hr⟩
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hc⟩,hr⟩

/-- Proposition 4.3 after removal of cuts of size two. -/
theorem repair_reduced (hv : G.Valid b) (ht : G.TripleCut)
    (c d : V → ℕ) (hu : G.Usable c)
    (he : (∑ v, max ((d v : ℝ) - b v) 0) < 2)
    (hc : ∀ x ∈ G.body b, G.Realizes c x ∨ G.Realizes d x) :
    Hadwiger (G.body b) G.dim := by
  classical
  by_cases hn : Fintype.card V ≤ 4
  · exact hv.four hn
  by_cases ha : ∃ f, G.NoAlternation f
  · exact hv.no_crossing ha
  have half := hv.count_lt_half (lt_of_not_ge hn) ht ha
  obtain ⟨A,hA,huA,hrA⟩ := G.good_of_usable b c hu
  by_cases hr : ∃ o, G.indeg o = d
  · have hl : ∃ L, L.card ≤ 2^(G.dim-1) ∧ G.GoodList b d L := by
      by_cases hd : G.Usable d
      · obtain ⟨L,hL,h⟩ := G.good_of_usable b d hd
        exact ⟨L,hL.trans_le (half d).le,h⟩
      obtain ⟨o,ho⟩ := hr
      exact G.repair_list hv ht d hd he o ho
    obtain ⟨L,hL,huL,hrL⟩ := hl
    have hcov : ∀ x ∈ G.body b, ∃ u ∈ A ∪ L, Respects u x := by
      intro x hx
      rcases hc x hx with h | h
      · obtain ⟨u,ha',hres⟩ := hrA x hx h
        exact ⟨u,mem_union_left _ ha',hres⟩
      · obtain ⟨u,hl',hres⟩ := hrL x hx h
        exact ⟨u,mem_union_right _ hl',hres⟩
    obtain ⟨x,hx⟩ := G.valid_nonempty hv
    obtain ⟨u,hu',_⟩ := hcov x hx
    have hus : ∀ o ∈ A ∪ L, G.Usable (G.indeg o) :=
      fun o ho => (mem_union.mp ho).elim (huA o) (huL o)
    apply hv.of_strict
    apply lt_of_le_of_lt (illuminationNumber_le_of_usable_cover G.hall hv ⟨u,hu'⟩ hus hcov)
    apply lt_of_le_of_lt (card_union_le A L)
    calc
      _ < 2^(G.dim-1) + 2^(G.dim-1) := Nat.add_lt_add_of_lt_of_le (hA.trans_lt (half c)) hL
      _ = 2^G.dim := by rw [← Nat.mul_two,← pow_succ,Nat.sub_add_cancel hv.one_le_dim]
  · exact hv.single_demand c hu fun x hx => (hc x hx).resolve_right
      fun ⟨u,h,_⟩ => hr ⟨u,h⟩

end Net
end Networks
