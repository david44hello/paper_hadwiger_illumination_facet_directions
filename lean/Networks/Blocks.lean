-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Statements
public import Networks.Nine
public import Networks.BlockHall
public import Networks.BlockNumerics
public import Networks.BlockFourier
public import Networks.Load
public import Networks.PhaseRec

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Overcounting is harmless, including summands for demands with no realization. -/
theorem cover_bound (hv : G.Valid b) (c : ι → V → ℕ)
    (hu : ∀ i, G.Usable (c i)) (hs : ∀ x ∈ G.body b, ∃ i, G.Realizes (c i) x) :
    illuminationNumber (G.body b) ≤ ∑ i, G.count (c i) := by
  classical
  let U := fun i => univ.filter (fun o => G.indeg o = c i)
  let L := univ.biUnion U
  have hcov : ∀ x ∈ G.body b, ∃ o ∈ L, Respects o x := by
    intro x hx
    obtain ⟨i,o,ho,hr⟩ := hs x hx
    exact ⟨o,mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,ho⟩⟩,hr⟩
  have hus : ∀ o ∈ L, G.Usable (G.indeg o) := by
    intro o ho
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ho
    rw [(mem_filter.mp hi).2]
    exact hu i
  obtain ⟨x,hx⟩ := G.valid_nonempty hv
  obtain ⟨o,ho,_⟩ := hcov x hx
  exact (illuminationNumber_le_of_usable_cover G.hall hv ⟨o,ho⟩ hus hcov).trans
    (card_biUnion_le (s := univ) (t := U))

theorem scale_count (hv : G.Valid b) (a : ℕ) {y z : ℝ}
    (h : (a:ℝ) / 2^Fintype.card E ≤ y^(Fintype.card V - 1) * z) :
    (a:ℝ) / 2^G.dim ≤ (2*y)^(Fintype.card V - 1) * z := by
  have he : Fintype.card E = G.dim + (Fintype.card V - 1) := by
    have hd := hv.one_le_dim
    have hn := hv.1
    unfold dim at *
    omega
  rw [he,pow_add,div_mul_eq_div_div] at h
  rw [mul_pow,mul_assoc,mul_comm ((2:ℝ) ^ _)]
  exact (div_le_iff₀ (by positivity)).mp h

theorem flows [Nonempty V] : G.BlockTreeFlows :=
  fun _ hT d hd => (hT.existsUnique_intFlow d hd).exists

theorem recurrence {t : ℝ} (ht : 0 < t) : BlockCosRecurrence t := coeff_recurrence ht

/-- Theorem 7.2. -/
theorem blocks (b : V → ℝ) (B : ι → Finset V) : G.BlockClaim b B := by
  intro hv hk hsum hd hn ht hs hc
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by have := hv.1; omega)
  obtain ⟨hresp,hus⟩ := block_hall G b B hd hn ht hk hsum hv hs
    (fun S hS => by have := hc S hS; omega)
  let pick := fun f : (∀ i, ↥(B i)) => univ.image fun i => (f i).val
  have hu : ∀ f : (∀ i, ↥(B i)), G.Usable (rounded b (pick f)) :=
    fun f => hus (fun i => (f i).val) (fun i => (f i).property)
  have hr : ∀ x ∈ G.body b, ∃ f : (∀ i, ↥(B i)), G.Realizes (rounded b (pick f)) x := by
    intro x hx
    obtain ⟨f,hf,h⟩ := hresp x hx
    exact ⟨fun i => ⟨f i,hf i⟩,h⟩
  have hb := G.cover_bound hv (fun f => rounded b (pick f)) hu hr
  have bound : ∀ t : ℝ, 0 < t → G.Packing t →
      (illuminationNumber (G.body b) : ℝ) / 2^G.dim ≤
      (2 * Networks.p t)^(Fintype.card V - 1) *
        ∏ i, Real.sqrt (((B i).card : ℝ) + t/(t+2) * (B i).card * ((B i).card - 1 : ℝ)) := by
    intro t htp hp
    apply G.scale_count hv
    have hcount := sum_count_rounded_le_of_packing htp hp (recurrence htp)
      G.flows (fun i j h => hd i j h) hn b
    refine le_trans ?_ hcount
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hb
  have heq : ∀ t, Networks.p t = pMoment t := p_eq_interval
  refine ⟨fun t ht' hp => ?_,?_⟩
  · rw [← heq t]
    exact bound t ht' hp
  intro hp he
  have hbi : (univ.biUnion B).card = ∑ i, (B i).card :=
    card_biUnion (fun i _ j _ h => hd i j h)
  have hle : ∑ i, (B i).card ≤ Fintype.card V := hbi ▸ card_le_univ _
  have hcase : (∑ i, (B i).card) < Fintype.card V ∨ ∃ i, (B i).card = 1 := by
    rcases he with h | ⟨v,hv'⟩
    · exact Or.inr h
    · left
      rw [← hbi, ← card_univ]
      exact card_lt_card ⟨subset_univ _,fun h => by
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp (h (mem_univ v))
        exact hv' i hi⟩
  have hnum := blocks_strict_22_5 _ hv.1 (fun i => (B i).card)
    (fun i => card_pos.mpr (hn i)) hle hcase (2 * Networks.p (22/5))
      (by have := p_pos (show (0:ℝ) < 22/5 by norm_num); positivity)
      (by rw [p_eq_interval]; exact pMoment_twenty_two_fifths_le)
  have hb' := bound (22/5) (by norm_num) hp
  rw [show (22/5:ℝ) / (22/5 + 2) = 11/16 by norm_num] at hb'
  have hfinal := (div_lt_one (by positivity)).mp (hb'.trans_lt hnum)
  exact_mod_cast hfinal

end Net
end Networks
