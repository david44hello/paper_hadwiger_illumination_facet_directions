-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Hall
public import Networks.Single
public import Mathlib.Data.Finset.Powerset

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

/-- One usable demand for the entire section suffices, with the sharp equality test. -/
theorem Valid.single_demand {G : Net V E} (hv : G.Valid b) (c : V → ℕ)
    (hu : G.Usable c) (hc : ∀ p ∈ G.body b, G.Realizes c p) :
    Hadwiger (G.body b) G.dim := by
  have hle := G.lights_le_count hv hu hc
  have hcount := hv.count_le c
  refine ⟨hle.trans hcount, fun heq => hv.isParallelotope_of_count_eq c
    (le_antisymm hcount (heq ▸ hle)), ?_⟩
  intro hp
  rw [illuminationNumber_of_isParallelotope hp, hv.affineDim_body]

theorem Valid.of_strict {G : Net V E} (hv : G.Valid b)
    (h : illuminationNumber (G.body b) < 2 ^ G.dim) :
    Hadwiger (G.body b) G.dim := by
  refine ⟨h.le, fun e => (h.ne e).elim, fun hp => ?_⟩
  rw [illuminationNumber_of_isParallelotope hp, hv.affineDim_body]

/-- One-sided discrepancy less than one on all subsets is enough. -/
theorem of_discrepancy (hv : G.Valid b) (c : V → ℕ) (hm : ∑ v, c v = Fintype.card E)
    (h : ∀ S : Finset V, (∑ v ∈ S, (c v : ℝ)) < (∑ v ∈ S, b v) + 1) :
    Hadwiger (G.body b) G.dim := by
  refine hv.single_demand c ?_ ?_
  · intro S hS
    exact_mod_cast (h S).trans_le (G.cut_lower hv S hS)
  intro x hx
  apply (G.hall c x hm).mpr
  intro S
  have he : ∑ v ∈ S, (c v : ℝ) < (G.allowed x S : ℝ) + 1 :=
    lt_of_lt_of_le (h S) (by gcongr; exact G.allowed_lower hx S)
  have hi : ∑ v ∈ S, c v < G.allowed x S + 1 := by exact_mod_cast he
  exact Nat.le_of_lt_succ hi

theorem frac_nonneg (hv : G.Valid b) (v : V) : 0 ≤ frac b v :=
  sub_nonneg.mpr (Nat.floor_le (G.demands_nonneg hv v))

theorem frac_lt_one (b : V → ℝ) (v : V) : frac b v < 1 := by
  unfold frac floorVec
  linarith [Nat.lt_floor_add_one (b v)]

theorem sum_frac_terminals (hv : G.Valid b) :
    ∑ v ∈ terminals b, frac b v = ∑ v, frac b v := by
  apply sum_subset (subset_univ _)
  intro v _ hn
  exact le_antisymm (not_lt.mp fun hp => hn (mem_filter.mpr ⟨mem_univ _, hp⟩))
    (G.frac_nonneg hv v)

theorem exists_k (hv : G.Valid b) :
    ∃ k : ℕ, (∑ v, frac b v) = (k : ℝ) ∧ k ≤ (terminals b).card := by
  have hf : ∑ v, frac b v = (Fintype.card E : ℝ) - ∑ v, (floorVec b v : ℝ) := by
    simp only [frac, sum_sub_distrib, G.sum_demands hv]
  have hle : ∑ v, floorVec b v ≤ Fintype.card E := by
    have h0 := sum_nonneg (s := univ) (fun v _ => G.frac_nonneg hv v)
    rw [hf, sub_nonneg] at h0
    exact_mod_cast h0
  have hk : ∑ v, frac b v = ((Fintype.card E - ∑ v, floorVec b v : ℕ) : ℝ) := by
    rw [hf, Nat.cast_sub hle, Nat.cast_sum]
  refine ⟨_, hk, ?_⟩
  have : ∑ v ∈ terminals b, frac b v ≤ ∑ _v ∈ terminals b, (1 : ℝ) :=
    sum_le_sum fun v _ => (frac_lt_one b v).le
  rw [sum_frac_terminals G hv, hk, sum_const, nsmul_one] at this
  exact_mod_cast this

theorem rounded_sum (b : V → ℝ) (B S : Finset V) :
    ∑ v ∈ S, rounded b B v = (∑ v ∈ S, floorVec b v) + (S ∩ B).card := by
  simp only [rounded, sum_add_distrib, ← card_filter, filter_mem_eq_inter]

theorem rounded_total (hv : G.Valid b) {B : Finset V}
    (hB : (∑ v, frac b v) = B.card) :
    ∑ v, rounded b B v = Fintype.card E := by
  rw [rounded_sum, univ_inter]
  simp only [frac, sum_sub_distrib, G.sum_demands hv] at hB
  have h' : (∑ v, (floorVec b v : ℝ)) + B.card = (Fintype.card E : ℝ) := by linarith
  exact_mod_cast h'

theorem rounded_error (b : V → ℝ) (B S : Finset V) :
    (∑ v ∈ S, (rounded b B v : ℝ)) - (∑ v ∈ S, b v) =
    ((S ∩ B).card : ℝ) - ∑ v ∈ S, frac b v := by
  rw [← Nat.cast_sum, rounded_sum, Nat.cast_add, Nat.cast_sum]
  simp only [frac, sum_sub_distrib]
  ring

/-- For a rounding with at most one selected terminal, the discrepancy is strictly below one. -/
private theorem small_selected (hv : G.Valid b) {B : Finset V}
    (hsub : B ⊆ terminals b) (hcard : B.card ≤ 1) (S : Finset V) :
    ((S ∩ B).card : ℝ) - ∑ v ∈ S, frac b v < 1 := by
  rcases (S ∩ B).eq_empty_or_nonempty with he | ⟨v,hv'⟩
  · rw [he, card_empty, Nat.cast_zero]
    linarith [sum_nonneg (s := S) (fun i _ => G.frac_nonneg hv i)]
  · have hc : ((S ∩ B).card : ℝ) ≤ 1 := by
      exact_mod_cast (card_le_card inter_subset_right).trans hcard
    have hpos := sum_pos' (s := S) (f := frac b) (fun i _ => G.frac_nonneg hv i)
      ⟨v, (mem_inter.mp hv').1, (mem_filter.mp (hsub (mem_inter.mp hv').2)).2⟩
    linarith

private theorem small_omitted (hv : G.Valid b) {B : Finset V}
    (hsub : B ⊆ terminals b) (hcard : (terminals b \ B).card ≤ 1) (S : Finset V) :
    (∑ v ∈ S, frac b v) - ((S ∩ B).card : ℝ) < 1 := by
  have hB : ∑ v ∈ S ∩ B, frac b v ≤ ((S ∩ B).card : ℝ) := by
    simpa using sum_le_sum (s := S ∩ B) (fun i _ => (frac_lt_one b i).le)
  have hr : ∑ v ∈ S \ B, frac b v ≤ ∑ v ∈ terminals b \ B, frac b v := by
    have h' : ∑ v ∈ S \ B, frac b v =
        ∑ v ∈ (S \ B) ∩ terminals b, frac b v := by
      symm
      apply sum_subset inter_subset_left
      intro i hi hn
      exact le_antisymm (not_lt.mp fun hp =>
        hn (mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hp⟩⟩)) (G.frac_nonneg hv i)
    rw [h']
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).2,(mem_sdiff.mp (mem_inter.mp hi).1).2⟩)
      (fun i _ _ => G.frac_nonneg hv i)
  have ho : ∑ v ∈ terminals b \ B, frac b v < 1 := by
    rcases (terminals b \ B).eq_empty_or_nonempty with he | he
    · simp [he]
    have ht := sum_lt_sum_of_nonempty he (fun i _ => frac_lt_one b i)
    simp only [sum_const, nsmul_one] at ht
    exact ht.trans_le (by exact_mod_cast hcard)
  rw [← sum_inter_add_sum_sdiff S B]
  linarith

theorem Valid.one_rounding {G : Net V E} (hv : G.Valid b) {k : ℕ}
    (hk : ∑ v, frac b v = (k : ℝ))
    (hsmall : k ≤ 1 ∨ (terminals b).card ≤ k + 1) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨l,hl,hle⟩ := G.exists_k hv
  have heq : l = k := by exact_mod_cast hl.symm.trans hk
  subst l
  obtain ⟨B,hsub,hcard⟩ := exists_subset_card_eq hle
  have hm := G.rounded_total (B := B) hv (by rw [hcard,hk])
  apply G.of_discrepancy hv _ hm
  intro S
  have hsum : (∑ v, (rounded b B v : ℝ)) = ∑ v, b v := by
    rw [← Nat.cast_sum,hm,G.sum_demands hv]
  rcases hsmall with h | h
  · have he := G.small_selected hv hsub (hcard.trans_le h) S
    rw [← rounded_error] at he
    linarith
  · have he := G.small_omitted hv hsub
      (by rw [card_sdiff_of_subset hsub,hcard]; omega) Sᶜ
    have h' := rounded_error b B Sᶜ
    rw [← sum_add_sum_compl S, ← sum_add_sum_compl S b] at hsum
    linarith

end Net
end Networks
