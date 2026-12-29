-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs

/-! ## Disjoint transversals and odd tree frequencies for Theorem 7.2 -/

@[expose] public section
noncomputable section

open Finset

namespace Networks

variable {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype ι]
  {B : ι → Finset V}

namespace Net

/-- The tree flow input to Theorem 7.2. -/
def BlockTreeFlows (G : Net V E) : Prop :=
  ∀ (T : Finset E), G.Tree T → ∀ d : V → ℤ, (∑ v, d v) = 0 →
    ∃ w : T → ℤ, ∀ v, (∑ e : T, ((if G.left e.val = v then w e else 0) -
      (if G.right e.val = v then w e else 0))) = d v

/-- Odd divergence can only occur at an endpoint of an odd edge. -/
theorem card_odd_divergence_le {G : Net V E} {T : Finset E} (w : T → ℤ) (d : V → ℤ)
    (hw : ∀ v, (∑ e : T, ((if G.left e.val = v then w e else 0) -
      (if G.right e.val = v then w e else 0))) = d v) :
    (univ.filter fun v => Odd (d v)).card ≤
      2 * (univ.filter fun e : T => Odd (w e)).card := by
  let s := univ.filter fun e : T => Odd (w e)
  let L : T → V := fun e => G.left e.val
  let R : T → V := fun e => G.right e.val
  have hsub : (univ.filter fun v => Odd (d v)) ⊆ s.image L ∪ s.image R := by
    intro v hv
    by_contra h
    have hn : ¬ Even (d v) := Int.not_even_iff_odd.mpr (mem_filter.mp hv).2
    apply hn
    rw [← hw v]
    apply even_sum
    intro e _
    by_cases he : Odd (w e)
    · have hs : e ∈ s := mem_filter.mpr ⟨mem_univ _, he⟩
      have hl : G.left e.val ≠ v := fun h' => h <|
        mem_union_left _ (mem_image.mpr ⟨e, hs, h'⟩)
      have hr : G.right e.val ≠ v := fun h' => h <|
        mem_union_right _ (mem_image.mpr ⟨e, hs, h'⟩)
      simp [hl, hr]
    · have he' := Int.not_odd_iff_even.mp he
      exact Even.sub (by split <;> simp [he']) (by split <;> simp [he'])
  rw [two_mul]
  exact (card_le_card hsub).trans <| (card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)

end Net

namespace BlockFourier

variable (B) (f g : ∀ i, ↥(B i))

/-- The transversal selected by a choice function. -/
def picked : Finset V := univ.image fun i => (f i).val

/-- The cross term between two rounded demands has these signed frequencies. -/
def freq (b : V → ℝ) (v : V) : ℤ :=
  (rounded b (picked B f) v : ℤ) - (rounded b (picked B g) v : ℤ)

variable {B}

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private theorem same_block (hB : Pairwise fun i j => Disjoint (B i) (B j))
    {i j : ι} (h : (f i).val = (g j).val) : i = j := by
  by_contra hne
  exact disjoint_left.mp (hB hne) (f i).property (h.symm ▸ (g j).property)

omit [Fintype V] [DecidableEq V] [Fintype ι] in
private theorem pick_inj (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    Function.Injective (fun i => (f i).val) :=
  fun _ _ h => same_block f f hB h

omit [Fintype V] in
private theorem miss_other (hB : Pairwise fun i j => Disjoint (B i) (B j))
    {i : ι} (hi : f i ≠ g i) : (f i).val ∉ picked B g := by
  intro h
  obtain ⟨j, _, hj⟩ := mem_image.mp h
  obtain rfl := same_block g f hB hj
  exact hi (Subtype.ext hj.symm)

omit [Fintype V] in
theorem freq_apply (b : V → ℝ) (v : V) :
    freq B f g b v = (if v ∈ picked B f then 1 else 0) -
      (if v ∈ picked B g then 1 else 0 : ℤ) := by
  simp [freq, rounded]

theorem sum_freq (hB : Pairwise fun i j => Disjoint (B i) (B j)) (b : V → ℝ) :
    (∑ v, freq B f g b v) = 0 := by
  simp only [freq_apply, sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter]
  simp [picked, card_image_of_injective _ (pick_inj f hB),
    card_image_of_injective _ (pick_inj g hB)]

/-- Each disagreeing block gives two distinct odd vertices. -/
theorem twice_card_disagree_le (hB : Pairwise fun i j => Disjoint (B i) (B j)) (b : V → ℝ) :
    2 * (univ.filter fun i => f i ≠ g i).card ≤
      (univ.filter fun v => Odd (freq B f g b v)).card := by
  let s := univ.filter fun i => f i ≠ g i
  let F : ι → V := fun i => (f i).val
  let H : ι → V := fun i => (g i).val
  have hd : Disjoint (s.image F) (s.image H) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact miss_other f g hB (mem_filter.mp hi).2 (image_mono H (subset_univ s) hv')
  have hsub : s.image F ∪ s.image H ⊆ univ.filter fun v => Odd (freq B f g b v) := by
    intro v hv
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [freq_apply]
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have hf : F i ∈ picked B f := mem_image_of_mem _ (mem_univ i)
      have hg : F i ∉ picked B g := miss_other f g hB (mem_filter.mp hi).2
      simp [hf, hg]
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      have hg : H i ∈ picked B g := mem_image_of_mem _ (mem_univ i)
      have hf : H i ∉ picked B f := miss_other g f hB (Ne.symm (mem_filter.mp hi).2)
      simp [hf, hg]
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd, card_image_of_injective _ (pick_inj f hB),
    card_image_of_injective _ (pick_inj g hB), ← two_mul] at h
  exact h

private theorem single_block_sum (α : Type) [Fintype α] [DecidableEq α] (ρ : ℝ) :
    (∑ a : α, ∑ b : α, if a ≠ b then ρ else 1) =
      Fintype.card α + ρ * Fintype.card α * (Fintype.card α - 1 : ℝ) := by
  have he (a b : α) : (if a ≠ b then ρ else 1) =
      ρ + (if a = b then 1 - ρ else 0) := by
    by_cases h : a = b <;> simp [h]
  simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
    nsmul_eq_mul]
  ring

omit [Fintype V] in
/-- Sum the weights of ordered pairs independently over each block. -/
theorem sum_pairs [DecidableEq ι] (B : ι → Finset V) (ρ : ℝ) :
    (∑ f : ∀ i, ↥(B i), ∑ g : ∀ i, ↥(B i),
      ρ ^ (univ.filter fun i => f i ≠ g i).card) =
      ∏ i, ((B i).card + ρ * (B i).card * ((B i).card - 1 : ℝ)) := by
  let K (i : ι) (a b : ↥(B i)) := if a ≠ b then ρ else 1
  have he (f g : ∀ i, ↥(B i)) :
      ρ ^ (univ.filter fun i => f i ≠ g i).card = ∏ i, K i (f i) (g i) := by
    rw [← prod_const, prod_filter]
  have hrow (f : ∀ i, ↥(B i)) : (∑ g : ∀ i, ↥(B i), ∏ i, K i (f i) (g i)) =
      ∏ i, ∑ b, K i (f i) b :=
    (Fintype.prod_sum (κ := fun i => ↥(B i)) (fun i b => K i (f i) b)).symm
  simp_rw [he, hrow]
  rw [← Fintype.prod_sum (κ := fun i => ↥(B i)) (fun i a => ∑ b, K i a b)]
  simp only [K, single_block_sum, Fintype.card_coe]

end BlockFourier
end Networks
