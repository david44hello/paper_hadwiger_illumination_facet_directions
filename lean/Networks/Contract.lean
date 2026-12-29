-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.ContractBody
public import Networks.Loops

/-! # Section 4. Reduction at a cut of size two

The induction parameter is just the number of vertices. Contract one edge
of the cut, then remove every loop made by this identification.
-/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Net V E} {b : V → ℝ}

/-- A smaller valid network, with the implication restoring all loop factors
and the deleted edge coordinate. -/
theorem Contraction.reduce (C : Contraction G) (hv : G.Valid b)
    (hn : 4 < Fintype.card V) (hc : C.SmallCut) :
    Fintype.card C.Vert < Fintype.card V ∧
    C.net.withoutLoops.Valid (C.net.stripTotals (C.totals b)) ∧
    (Hadwiger (C.net.withoutLoops.body (C.net.stripTotals (C.totals b)))
      C.net.withoutLoops.dim → Hadwiger (G.body b) G.dim) := by
  have hcard := C.card_vert
  obtain ⟨hr, lift⟩ := C.net.reduce_loops (C.totals b) (by omega)
    (C.connected hv.2.2.2.1) (C.fullRange hv.2.2.2.2)
  exact ⟨by omega, hr, fun h => (C.hadwiger_iff hv hc).mp (lift h)⟩

/-- One reduction step for the unrestricted statement. -/
theorem Valid.reduce_two_cut (hv : G.Valid b) (hn : 4 < Fintype.card V)
    (ht : ¬ G.TripleCut)
    (ih : ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (H : Net V' E') (b' : V' → ℝ), Fintype.card V' < Fintype.card V →
      H.Valid b' → Hadwiger (H.body b') H.dim) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨C, hc⟩ := Contraction.exists_smallCut hv ht
  obtain ⟨hlt, hr, lift⟩ := C.reduce hv hn hc
  exact lift (ih _ _ hlt hr)

/-- One reduction step for the two-demand statement. A realization of the
second demand supplies the units lost to contraction and loop deletion,
and already implies its sum condition. The induction hypothesis requires
no realization witness for that demand. -/
theorem Valid.reduce_two_cut_demands (hv : G.Valid b) (hn : 4 < Fintype.card V)
    (ht : ¬ G.TripleCut) (c d : V → ℕ)
    (hc : ∑ v, c v = Fintype.card E) (_hd : ∑ v, d v = Fintype.card E)
    (hu : G.Usable c) (he : ∑ v, max ((d v : ℝ) - b v) 0 < 2)
    (hcover : ∀ p ∈ G.body b, G.Realizes c p ∨ G.Realizes d p)
    (hw : ∃ p ∈ G.body b, G.Realizes d p)
    (ih : ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (H : Net V' E') (b' : V' → ℝ), Fintype.card V' < Fintype.card V →
      H.Valid b' → ∀ c' d' : V' → ℕ, (∑ v, c' v) = Fintype.card E' →
      (∑ v, d' v) = Fintype.card E' → H.Usable c' →
      (∑ v, max ((d' v : ℝ) - b' v) 0) < 2 →
      (∀ p ∈ H.body b', H.Realizes c' p ∨ H.Realizes d' p) →
      Hadwiger (H.body b') H.dim) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨C, hcut⟩ := Contraction.exists_smallCut hv ht
  obtain ⟨hlt, hr, lift⟩ := C.reduce hv hn hcut
  obtain ⟨p, _, hp⟩ := hw
  have hu' := C.usable hu hc
  have hc' := C.sum_demand (C.root_le_of_usable hu hc) hc
  have hp' := C.realizes hp
  refine lift (ih _ _ hlt hr (C.net.stripDemand (C.demand c))
    (C.net.stripDemand (C.demand d)) (hu'.sum_stripDemand hr.1 hc') hp'.sum_stripDemand
    (hu'.withoutLoops hr.1 hc') ?_ ?_)
  · rw [hp'.excess_withoutLoops]
    exact lt_of_le_of_lt (C.excess_le (C.root_le_of_realizes hp) b) he
  · exact C.net.two_demands_withoutLoops (C.cover hcut hv.2.2.2.2 hcover)


end Net
end Networks
