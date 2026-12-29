-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import SlabsIllumination.Basic
public import Networks.Single
public import Networks.Hall
public import Networks.FourPairs

/-! # Proposition 3.1. Networks on at most four vertices -/

@[expose] public section

noncomputable section

open Finset SlabsIllumination

namespace Networks

namespace Net

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {G : Net V E} {b : V → ℝ} {a x y z : V}

namespace Four

omit [DecidableEq V] in
lemma size_bound (d : Data b) (K : Clique G a x y z) :
    4 * 2 ^ (Fintype.card E - 6) + 4 * 2 ^ (Fintype.card E - 6) = 2 ^ G.dim := by
  have hc : 6 ≤ Fintype.card E := K.core_card ▸ card_le_univ K.core
  have hd : G.dim = Fintype.card E - 6 + 3 := by rw [dim, d.size]; omega
  rw [hd, pow_add]
  omega

/-- The full first class and the second class restricted to orientations with
an ax edge pointing to a give a strict bound, also when edges are parallel. -/
theorem strict_bound (hv : G.Valid b) (d : Data b) (K : Clique G a x y z)
    (u : G.Usable (rounded b {a,x})) (v : G.Usable (rounded b {a,y})) :
    illuminationNumber (G.body b) < 2 ^ G.dim := by
  classical
  let P := rounded b {a,x}
  let Q := rounded b {a,y}
  let A := univ.filter fun o => G.indeg o = P
  let B := univ.filter fun o => G.indeg o = Q ∧ ∃ e, Link G a x e ∧ G.head o e = a
  have memA (o) (ho : o ∈ A) : G.indeg o = P := (mem_filter.mp ho).2
  have memB (o) (ho : o ∈ B) : G.indeg o = Q := (mem_filter.mp ho).2.1
  have use : ∀ o ∈ A ∪ B, G.Usable (G.indeg o) := by
    intro o ho
    rcases mem_union.mp ho with ha | hb
    · rw [memA o ha]
      exact u
    · rw [memB o hb]
      exact v
  have cover : ∀ p ∈ G.body b, ∃ o ∈ A ∪ B, Respects o p := by
    intro p hp
    by_cases h : G.Realizes P p
    · obtain ⟨o,ho,hr⟩ := h
      exact ⟨o, mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ho⟩), hr⟩
    obtain ⟨o,ho,hr⟩ := (either_realizes hv d K.nax K.nay K.nxy hp).resolve_left h
    have he := must_point_to_a hv d K.nax hp h ho hr
    exact ⟨o, mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ho,he⟩), hr⟩
  obtain ⟨p,hp⟩ := G.valid_nonempty hv
  obtain ⟨o,ho,_⟩ := cover p hp
  have ha := (K.bounds P A memA).1
  have hb := (K.bounds Q B memB).2 (fun _ h => (mem_filter.mp h).2.2)
  calc
    illuminationNumber (G.body b) ≤ (A ∪ B).card :=
      illuminationNumber_le_of_usable_cover G.hall hv ⟨o,ho⟩ use cover
    _ ≤ A.card + B.card := card_union_le _ _
    _ < _ := Nat.add_lt_add_of_le_of_lt ha hb
    _ = 2 ^ G.dim := size_bound d K

lemma of_complete (hv : G.Valid b) (d : Data b)
    (all : ∀ a x : V, a ≠ x → ∃ e, Link G a x e) :
    illuminationNumber (G.body b) < 2 ^ G.dim := by
  obtain ⟨a,x,y,z,hax,hay,hxy,haz,hxz,hyz,u,v⟩ := two_usable hv d
  obtain ⟨ax,lax⟩ := all _ _ hax
  obtain ⟨ay,lay⟩ := all _ _ hay
  obtain ⟨xy,lxy⟩ := all _ _ hxy
  obtain ⟨az,laz⟩ := all _ _ haz
  obtain ⟨xz,lxz⟩ := all _ _ hxz
  obtain ⟨yz,lyz⟩ := all _ _ hyz
  exact strict_bound hv d (z := z)
    ⟨ax,ay,xy,az,xz,yz,lax,lay,lxy,laz,lxz,lyz,hax,hay,hxy,haz,hxz,hyz⟩ u v

omit [DecidableEq E] in
lemma parallelotope_eq (hv : G.Valid b) (h : IsParallelotope (G.body b)) :
    illuminationNumber (G.body b) = 2 ^ G.dim := by
  rw [illuminationNumber_of_isParallelotope h, hv.affineDim_body]

private lemma common (hv : G.Valid b) {c : V → ℕ} (hu : G.Usable c)
    (hc : ∀ p ∈ G.body b, G.Realizes c p) : Hadwiger (G.body b) G.dim := by
  have hl := G.lights_le_count hv hu hc
  have he := hv.count_le c
  refine ⟨hl.trans he, fun h => hv.isParallelotope_of_count_eq c ?_, parallelotope_eq hv⟩
  exact le_antisymm he (h ▸ hl)

lemma of_data (hv : G.Valid b) (d : Data b) : Hadwiger (G.body b) G.dim := by
  by_cases all : ∀ a x : V, a ≠ x → ∃ e, Link G a x e
  · have hs := of_complete hv d all
    exact ⟨hs.le, fun he => (hs.ne he).elim, parallelotope_eq hv⟩
  push Not at all
  obtain ⟨a,x,hax,hn⟩ := all
  obtain ⟨hu,hc⟩ := nonadjacent hv d hax (not_exists.mpr hn)
  exact common hv hu hc

/- For the reduction to the four-terminal case, take any rounding on the
terminals with the correct sum. A cut failing the discrepancy bound needs
at least two rounded-up and at least two rounded-down terminals. -/

private lemma nonneg (hv : G.Valid b) (v : V) : 0 ≤ frac b v :=
  sub_nonneg.mpr (Nat.floor_le (G.demands_nonneg hv v))

private lemma terminal_sum (hv : G.Valid b) (S : Finset V) :
    (∑ v ∈ S, frac b v) ≤ ((S ∩ terminals b).card : ℝ) ∧
    (0 < ∑ v ∈ S, frac b v → (∑ v ∈ S, frac b v) < ((S ∩ terminals b).card : ℝ)) := by
  have hs : (∑ v ∈ S ∩ terminals b, frac b v) = ∑ v ∈ S, frac b v := by
    apply sum_subset inter_subset_left
    intro v hvS h
    have hn : ¬ 0 < frac b v := fun hpos => h (mem_inter.mpr ⟨hvS,
      mem_filter.mpr ⟨mem_univ _,hpos⟩⟩)
    exact le_antisymm (not_lt.mp hn) (nonneg hv v)
  rw [← hs]
  rcases (S ∩ terminals b).eq_empty_or_nonempty with he | he
  · simp [he]
  have hl : (∑ v ∈ S ∩ terminals b, frac b v) < ((S ∩ terminals b).card : ℝ) := by
    have hu (v : V) : frac b v < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (b v))
    simpa using sum_lt_sum_of_nonempty he (fun v _ => hu v)
  exact ⟨hl.le, fun _ => hl⟩

private lemma choose_rounding (hv : G.Valid b) :
    ∃ P ⊆ terminals b, (∑ v, frac b v) = (P.card : ℝ) ∧
      (∑ v, rounded b P v) = Fintype.card E := by
  let n := ∑ v, floorVec b v
  have hm : (Fintype.card E : ℝ) = n + ∑ v, frac b v := by
    rw [← G.sum_demands hv]
    exact sum_decomp _ _
  have hn : n ≤ Fintype.card E := by
    have hf : 0 ≤ ∑ v, frac b v := sum_nonneg (fun v _ => nonneg hv v)
    exact_mod_cast (show (n : ℝ) ≤ Fintype.card E by linarith)
  have hk : (∑ v, frac b v) = ((Fintype.card E - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]
    linarith
  have hsize := (terminal_sum hv univ).1
  rw [univ_inter, hk] at hsize
  obtain ⟨P,hp,hc⟩ := exists_subset_card_eq
    (show Fintype.card E - n ≤ (terminals b).card by exact_mod_cast hsize)
  refine ⟨P,hp,by rw [hc,hk],?_⟩
  rw [sum_rounded, univ_inter, hc]
  exact Nat.add_sub_of_le hn

private lemma data_of_bad_cut (hv : G.Valid b) (hn : Fintype.card V ≤ 4)
    {P : Finset V} (hp : P ⊆ terminals b) (hm : (∑ v, frac b v) = (P.card : ℝ))
    (S : Finset V) (h : (∑ v ∈ S, b v) + 1 ≤ (↑(∑ v ∈ S, rounded b P v) : ℝ)) :
    Data b := by
  rw [sum_decomp, sum_rounded, Nat.cast_add] at h
  have bad : (∑ v ∈ S, frac b v) + 1 ≤ ((S ∩ P).card : ℝ) := by linarith
  have hpos : 0 < (S ∩ P).card := by
    have hf : 0 ≤ ∑ v ∈ S, frac b v := sum_nonneg (fun v _ => nonneg hv v)
    exact_mod_cast (show (0 : ℝ) < (S ∩ P).card by linarith)
  obtain ⟨v,hv'⟩ := card_pos.mp hpos
  have hfrac : 0 < ∑ v ∈ S, frac b v := sum_pos' (fun i _ => nonneg hv i)
    ⟨v,(mem_inter.mp hv').1,(mem_filter.mp (hp (mem_inter.mp hv').2)).2⟩
  have hlo : 1 < (S ∩ P).card := by
    exact_mod_cast (show (1 : ℝ) < (S ∩ P).card by linarith)
  have hle : (S ∩ P).card ≤ P.card := card_le_card inter_subset_right
  have hle' : ((S ∩ P).card : ℝ) ≤ P.card := by exact_mod_cast hle
  have hsum := sum_add_sum_compl S (frac b)
  rw [hm] at hsum
  have hs := (terminal_sum hv Sᶜ).2 (by linarith)
  have htot : (S ∩ P).card + (Sᶜ ∩ terminals b).card ≤ (terminals b).card := by
    apply add_cards (Subset.trans inter_subset_right hp) inter_subset_right
    intro i hi hi'
    exact mem_compl.mp (mem_inter.mp hi').1 (mem_inter.mp hi).1
  have hhi : P.card + 1 < (S ∩ P).card + (Sᶜ ∩ terminals b).card := by
    exact_mod_cast (show (P.card : ℝ) + 1 <
      (S ∩ P).card + ((Sᶜ ∩ terminals b).card : ℝ) by linarith)
  have ht := card_le_univ (terminals b)
  have ht' : terminals b = univ := eq_univ_of_card _ (by omega)
  refine ⟨by omega,fun v => ?_,?_⟩
  · have hmem : v ∈ terminals b := by rw [ht']; exact mem_univ _
    exact (mem_filter.mp hmem).2
  · rw [hm, show P.card = 2 by omega]
    norm_num

private lemma of_discrepancy (hv : G.Valid b) {c : V → ℕ}
    (hc : (∑ v, c v) = Fintype.card E)
    (hd : ∀ S : Finset V, (↑(∑ v ∈ S, c v) : ℝ) < (∑ v ∈ S, b v) + 1) :
    Hadwiger (G.body b) G.dim := by
  apply common hv (c := c)
  · intro S hs
    exact_mod_cast (hd S).trans_le (G.cut_lower hv S hs)
  intro p hp
  apply (G.hall _ _ hc).mpr
  intro S
  have hh : (↑(∑ v ∈ S, c v) : ℝ) < G.allowed p S + (1 : ℝ) :=
    (hd S).trans_le (add_le_add_left (G.allowed_lower hp S) 1)
  have : (∑ v ∈ S, c v) < G.allowed p S + 1 := by exact_mod_cast hh
  omega

theorem of_le_four (hv : G.Valid b) (hn : Fintype.card V ≤ 4) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨P,hp,hm,hc⟩ := choose_rounding hv
  by_cases hd : Data b
  · exact of_data hv hd
  apply of_discrepancy hv hc
  intro S
  exact lt_of_not_ge (fun h => hd (data_of_bad_cut hv hn hp hm S h))

end Four

/-- The four-terminal, fractional-total-two case of Proposition 3.1. -/
theorem Valid.four_k_two (hv : G.Valid b) (hV : Fintype.card V = 4)
    (hT : terminals b = univ) (hk : ∑ v, frac b v = 2) : Hadwiger (G.body b) G.dim := by
  apply Four.of_data hv
  refine ⟨hV,fun v => ?_,hk⟩
  have hm : v ∈ terminals b := hT.symm ▸ mem_univ v
  exact (mem_filter.mp hm).2

/-- Proposition 3.1. -/
theorem Valid.four (hv : G.Valid b) (hn : Fintype.card V ≤ 4) :
    Hadwiger (G.body b) G.dim :=
  Four.of_le_four hv hn

end Net
end Networks
