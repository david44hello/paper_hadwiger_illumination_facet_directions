-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Integral
public import Networks.Common
public import Networks.StarCount
public import Networks.CosMoment
public import Networks.Strong

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

theorem packing_scale {m n : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ m+1-n) :
    (2:ℝ)^(m+(n-1)) * (252 / 1024 : ℝ)^(n-1) < 2^(m+1-n) := by
  have h : m + (n-1) = (m+1-n) + 2*(n-1) := by omega
  have ht : ((2:ℝ)^2 * (252/1024))^(n-1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  rw [h,pow_add,pow_mul,mul_assoc,← mul_pow]
  exact mul_lt_of_lt_one_right (by positivity) ht

theorem all_roundings_cover (hv : G.Valid b) :
    illuminationNumber (G.body b) ≤
      (univ.filter fun o : E → Bool =>
        ∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊).card := by
  classical
  let L := univ.filter fun o : E → Bool =>
    ∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊
  let D := L.filter fun o => G.Usable (G.indeg o)
  have cov : ∀ x ∈ G.body b, ∃ o ∈ D, Respects o x := by
    intro x hx
    obtain ⟨q,o,ho,hu,hr,_⟩ := convexHull_nonempty_iff.mp
      (Set.nonempty_of_mem (strong_rounding hv hx))
    exact ⟨o,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,hu⟩,ho⟩
  obtain ⟨x,hx⟩ := G.valid_nonempty hv
  obtain ⟨o,ho,_⟩ := cov x hx
  exact (illuminationNumber_le_of_usable_cover G.hall hv (L := D) ⟨o,ho⟩
    (fun _ h => (mem_filter.mp h).2) cov).trans (card_le_card (filter_subset _ _))

theorem p_four : Networks.p 4 = 3/8 := by
  rw [p_eq_interval]
  exact pMoment_four

theorem p_ten : Networks.p 10 = 252/1024 := by
  rw [p_eq_interval]
  exact pMoment_ten

/-- Theorem 1.1, packing of weight nine. -/
theorem Valid.nine {G : Net V E} (hv : G.Valid b) (hp : G.Packing 9) :
    illuminationNumber (G.body b) < 2^G.dim := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by have := hv.1; omega)
  obtain ⟨c,hc⟩ := G.count_roundings_le_count_addStar b r
  have hstar : (G.addStar r).Packing 10 := by
    simpa only [show (9:ℝ) + 1 = 10 by norm_num] using G.packing_addStar r hp
  have hh := count_div_pow_le_of_packing (G := G.addStar r) (by norm_num) hstar c
  rw [p_ten, div_le_iff₀ (by positivity), mul_comm] at hh
  have hs : Fintype.card {v : V // v ≠ r} = Fintype.card V - 1 := by
    simp
  rw [Fintype.card_sum, hs] at hh
  have hlt := hh.trans_lt (packing_scale hv.1 hv.one_le_dim)
  have hbound : (G.addStar r).count c < 2^G.dim := by exact_mod_cast hlt
  exact lt_of_le_of_lt ((G.all_roundings_cover hv).trans hc) hbound

end Net
end Networks
