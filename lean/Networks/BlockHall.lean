-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section

namespace Networks

open Finset

/-! # Disjoint terminal blocks and Hall matching (Theorem 7.2, first paragraph) -/

section BodyBounds

theorem share_nonneg {V E : Type} [DecidableEq V] (G : Net V E) {x : E → ℝ} {e : E}
    (hx : x e ∈ Set.Icc (0 : ℝ) 1) (v : V) :
    0 ≤ G.share x e v := by
  unfold Net.share
  split_ifs <;> linarith [hx.1, hx.2]

theorem sum_share_univ {V E : Type} [Fintype V] [DecidableEq V]
    (G : Net V E) (x : E → ℝ) (e : E) :
    ∑ v : V, G.share x e v = 1 := by
  unfold Net.share
  rw [Finset.sum_add_distrib]
  simp

theorem sum_share_le_allowed_ite {V E : Type} [DecidableEq V]
    (G : Net V E) {x : E → ℝ} {e : E}
    (hx : x e ∈ Set.Icc (0 : ℝ) 1) (S : Finset V) :
    ∑ v ∈ S, G.share x e v ≤
      if (G.left e ∈ S ∧ x e ≠ 0) ∨ (G.right e ∈ S ∧ x e ≠ 1) then (1 : ℝ) else 0 := by
  have hsum : ∑ v ∈ S, G.share x e v =
      (if G.left e ∈ S then x e else 0) + (if G.right e ∈ S then 1 - x e else 0) := by
    unfold Net.share
    rw [Finset.sum_add_distrib]
    simp
  rw [hsum]
  by_cases hcond : (G.left e ∈ S ∧ x e ≠ 0) ∨ (G.right e ∈ S ∧ x e ≠ 1)
  · simp only [hcond, ↓reduceIte]
    split_ifs <;> linarith [hx.1, hx.2]
  · simp only [hcond, ↓reduceIte]
    push Not at hcond
    rcases hcond with ⟨hL, hR⟩
    have h1 : (if G.left e ∈ S then x e else 0) = 0 := by
      split_ifs with h
      · exact hL h
      · rfl
    have h2 : (if G.right e ∈ S then 1 - x e else 0) = 0 := by
      split_ifs with h
      · rw [hR h, sub_self]
      · rfl
    linarith

theorem body_nonneg {V E : Type} [DecidableEq V] [Fintype E]
    (G : Net V E) {b : V → ℝ} {p : E → ℝ}
    (hp : p ∈ G.body b) (v : V) :
    0 ≤ b v := by
  rw [← hp.2]
  exact Finset.sum_nonneg fun e _ => share_nonneg G (hp.1 e) v

theorem body_sum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Net V E) {b : V → ℝ} {p : E → ℝ}
    (hp : p ∈ G.body b) :
    (∑ v : V, b v) = Fintype.card E := by
  rw [← hp.2]
  unfold Net.total
  rw [Finset.sum_comm]
  simp [sum_share_univ]

theorem body_sum_le_allowed {V E : Type} [DecidableEq V] [Fintype E]
    (G : Net V E) {b : V → ℝ} {p : E → ℝ}
    (hp : p ∈ G.body b) (S : Finset V) :
    ∑ v ∈ S, b v ≤ (G.allowed p S : ℝ) := by
  have hb : ∀ v, b v = ∑ e : E, G.share p e v := fun v => by
    rw [← hp.2]; rfl
  calc ∑ v ∈ S, b v
      = ∑ v ∈ S, ∑ e : E, G.share p e v := by simp [hb]
    _ = ∑ e : E, ∑ v ∈ S, G.share p e v := Finset.sum_comm
    _ ≤ ∑ e : E,
          if (G.left e ∈ S ∧ p e ≠ 0) ∨ (G.right e ∈ S ∧ p e ≠ 1) then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun e _ => sum_share_le_allowed_ite G (hp.1 e) S
    _ = (G.allowed p S : ℝ) := by
        unfold Net.allowed
        simp [Finset.sum_boole]

theorem valid_body_nonempty {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Net V E) {b : V → ℝ} (hv : G.Valid b) :
    (G.body b).Nonempty := by
  rcases hv with ⟨_, hE, _, _, hfull⟩
  have : Nonempty E := Fintype.card_pos_iff.mp hE
  obtain ⟨e⟩ := ‹Nonempty E›
  rcases (hfull e).1 with ⟨x, hx, _⟩
  exact ⟨x, hx⟩

theorem valid_nonneg {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Net V E) {b : V → ℝ} (hv : G.Valid b) (v : V) :
    0 ≤ b v := by
  rcases valid_body_nonempty G hv with ⟨p, hp⟩
  exact body_nonneg G hp v

theorem valid_sum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Net V E) {b : V → ℝ} (hv : G.Valid b) :
    (∑ v : V, b v) = Fintype.card E := by
  rcases valid_body_nonempty G hv with ⟨p, hp⟩
  exact body_sum G hp

theorem floorVec_add_frac {V : Type} (b : V → ℝ) (v : V) :
    (floorVec b v : ℝ) + frac b v = b v := by
  unfold frac
  ring

theorem frac_nonneg {V : Type} {b : V → ℝ} {v : V} (hv : 0 ≤ b v) :
    0 ≤ frac b v := by
  unfold frac floorVec
  exact sub_nonneg.mpr (Nat.floor_le hv)

end BodyBounds

section AllowsHead

/-- Vertex `v` is an allowed head of edge `e` at `p`. -/
def AllowsHead {V E : Type} (G : Net V E) (p : E → ℝ) (e : E) (v : V) : Prop :=
  (G.left e = v ∧ p e ≠ 0) ∨ (G.right e = v ∧ p e ≠ 1)

theorem allowsHead_iff_exists_bool {V E : Type} (G : Net V E) (p : E → ℝ) (e : E) (v : V) :
    AllowsHead G p e v ↔
      ∃ β : Bool, (if β then G.left e else G.right e) = v ∧
        (p e = 0 → β = false) ∧ (p e = 1 → β = true) := by
  constructor
  · rintro (⟨hL, hp0⟩ | ⟨hR, hp1⟩)
    · exact ⟨true, hL, fun h => (hp0 h).elim, fun _ => rfl⟩
    · exact ⟨false, hR, fun _ => rfl, fun h => (hp1 h).elim⟩
  · rintro ⟨(_ | _), hv, h0, h1⟩
    · right
      refine ⟨hv, fun hp1 => ?_⟩
      have := h1 hp1
      contradiction
    · left
      refine ⟨hv, fun hp0 => ?_⟩
      have := h0 hp0
      contradiction

theorem exists_allowsHead_iff {V E : Type} (G : Net V E) (p : E → ℝ) (S : Finset V) (e : E) :
    (∃ v ∈ S, AllowsHead G p e v) ↔
      (G.left e ∈ S ∧ p e ≠ 0) ∨ (G.right e ∈ S ∧ p e ≠ 1) := by
  unfold AllowsHead
  constructor
  · rintro ⟨v, hvS, (⟨rfl, hp0⟩ | ⟨rfl, hp1⟩)⟩
    · exact Or.inl ⟨hvS, hp0⟩
    · exact Or.inr ⟨hvS, hp1⟩
  · rintro (⟨hL, hp0⟩ | ⟨hR, hp1⟩)
    · exact ⟨G.left e, hL, Or.inl ⟨rfl, hp0⟩⟩
    · exact ⟨G.right e, hR, Or.inr ⟨rfl, hp1⟩⟩

end AllowsHead

section BlockHall

theorem injective_of_mem_disjoint {V : Type} {ι : Type*} {B : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {f : ι → V} (hf : ∀ i, f i ∈ B i) :
    Function.Injective f := by
  intro i j hij
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj i j hne) (hf i) (hij ▸ hf j)

theorem rounded_image_eq_iff {V : Type} [DecidableEq V] (b : V → ℝ)
    {ι : Type} [Fintype ι] {B : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    {f₁ f₂ : ι → V} (hf₁ : ∀ i, f₁ i ∈ B i) (hf₂ : ∀ i, f₂ i ∈ B i) :
    rounded b (univ.image f₁) = rounded b (univ.image f₂) ↔ f₁ = f₂ := by
  refine ⟨fun h => funext fun i => ?_, fun h => h ▸ rfl⟩
  have hv := congr_fun h (f₁ i)
  unfold rounded at hv
  have hmem1 : f₁ i ∈ univ.image f₁ := Finset.mem_image_of_mem f₁ (Finset.mem_univ i)
  have hmem2 : f₁ i ∈ univ.image f₂ := by
    by_contra hnot
    simp only [hmem1, hnot, ↓reduceIte] at hv
    omega
  rcases Finset.mem_image.mp hmem2 with ⟨j, _, hfj⟩
  by_cases hij : i = j
  · subst hij
    exact hfj.symm
  · exact (Finset.disjoint_left.mp (hdisj i j hij) (hf₁ i) (hfj ▸ hf₂ j)).elim

theorem sum_rounded_transversal {V : Type} [Fintype V] [DecidableEq V] (b : V → ℝ)
    {ι : Type} [Fintype ι] {B : ι → Finset V}
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hk : (∑ v : V, frac b v) = Fintype.card ι)
    {m : ℕ} (hsum : (∑ v : V, b v) = m)
    {f : ι → V} (hf : ∀ i, f i ∈ B i) :
    (∑ v : V, rounded b (univ.image f) v) = m := by
  have hfinj : Function.Injective f := injective_of_mem_disjoint hdisj hf
  have hcard : (univ.image f).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective univ hfinj, Finset.card_univ]
  have hcast : ((∑ v : V, rounded b (univ.image f) v : ℕ) : ℝ) = (m : ℝ) := by
    unfold rounded
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
    push_cast
    rw [← hk, ← Finset.sum_add_distrib]
    simp_rw [floorVec_add_frac]
    exact hsum
  exact Nat.cast_injective hcast

theorem sum_rounded_le {V : Type} [DecidableEq V] (b : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → Finset V) {f : ι → V} (hf : ∀ i, f i ∈ B i) (S : Finset V) :
    ∑ v ∈ S, rounded b (univ.image f) v ≤
      (∑ v ∈ S, floorVec b v) + (univ.filter fun i => (B i ∩ S).Nonempty).card := by
  have hsum : ∑ v ∈ S, rounded b (univ.image f) v =
      (∑ v ∈ S, floorVec b v) + (S.filter fun v => v ∈ univ.image f).card := by
    unfold rounded
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_boole]
  have hsub : S.filter (fun v => v ∈ univ.image f) ⊆
      (univ.filter fun i => (B i ∩ S).Nonempty).image f := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_image] at hv
    rcases hv with ⟨hvS, i, _, rfl⟩
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ i, ⟨f i, Finset.mem_inter.mpr ⟨hf i, hvS⟩⟩⟩
  have hcard : (S.filter fun v => v ∈ univ.image f).card ≤
      (univ.filter fun i => (B i ∩ S).Nonempty).card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Every transversal `f` of `B` yields a usable rounded demand under the block cut hypothesis. -/
theorem block_usable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Net V E) (b : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V)
    (hcut : ∀ S : Finset V, Proper S →
      G.capacity S - ∑ v ∈ S, floorVec b v >
        (univ.filter fun i => (B i ∩ S).Nonempty).card)
    (f : ι → V) (hf : ∀ i, f i ∈ B i) :
    G.Usable (rounded b (univ.image f)) := by
  intro S hS
  have h1 := sum_rounded_le b B hf S
  have h2 := hcut S hS
  omega

/-- Variant of `block_usable` accepting the block cut hypothesis written with real subtraction. -/
theorem block_usable_of_real_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Net V E) (b : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V)
    (hcut : ∀ S : Finset V, Proper S →
      (G.capacity S : ℝ) - ∑ v ∈ S, (floorVec b v : ℝ) >
        ((univ.filter fun i => (B i ∩ S).Nonempty).card : ℝ))
    (f : ι → V) (hf : ∀ i, f i ∈ B i) :
    G.Usable (rounded b (univ.image f)) := by
  refine block_usable G b B (fun S hS => ?_) f hf
  have h := hcut S hS
  have hlt : ((∑ v ∈ S, floorVec b v +
      (univ.filter fun i => (B i ∩ S).Nonempty).card : ℕ) : ℝ) < (G.capacity S : ℝ) := by
    push_cast
    linarith
  have hnat : (∑ v ∈ S, floorVec b v) +
      (univ.filter fun i => (B i ∩ S).Nonempty).card < G.capacity S :=
    Nat.cast_lt.mp hlt
  omega

/-- Hall matching step for disjoint blocks, taking the vertex total and cut bounds directly. -/
theorem block_realizes_of_bounds {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hk : (∑ v : V, frac b v) = Fintype.card ι)
    (hshort : (∑ i : ι, max (0 : ℝ) (1 - ∑ v ∈ B i, frac b v)) < 1)
    {p : E → ℝ}
    (hallowed : ∀ S : Finset V, ∑ v ∈ S, b v ≤ (G.allowed p S : ℝ))
    (hsum : (∑ v : V, b v) = Fintype.card E)
    (hnonneg : ∀ v : V, 0 ≤ b v) :
    ∃ f : ι → V, (∀ i, f i ∈ B i) ∧ G.Realizes (rounded b (univ.image f)) p := by
  classical
  let t : ((Σ v : V, Fin (floorVec b v)) ⊕ ι) → Finset E :=
    Sum.elim
      (fun x => univ.filter fun e => AllowsHead G p e x.1)
      (fun i => univ.filter fun e => ∃ v ∈ B i, AllowsHead G p e v)
  have hHall : ∀ s : Finset ((Σ v : V, Fin (floorVec b v)) ⊕ ι),
      s.card ≤ (s.biUnion t).card := by
    intro s
    let sL := s.toLeft
    let sR := s.toRight
    have hs_card : s.card = sL.card + sR.card := s.card_toLeft_add_card_toRight.symm
    let S : Finset V := sL.image Sigma.fst ∪ sR.biUnion B
    have hsL_sub : sL ⊆ S.sigma (fun v => (univ : Finset (Fin (floorVec b v)))) := by
      intro x hx
      rw [Finset.mem_sigma]
      refine ⟨?_, Finset.mem_univ _⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sigma.fst hx)
    have hsL_card : sL.card ≤ ∑ v ∈ S, floorVec b v := by
      calc sL.card
          ≤ (S.sigma (fun v => (univ : Finset (Fin (floorVec b v))))).card :=
            Finset.card_le_card hsL_sub
        _ = ∑ v ∈ S, floorVec b v := by
            simp [Finset.card_sigma]
    have hallow_sub :
        (univ.filter fun e => (G.left e ∈ S ∧ p e ≠ 0) ∨ (G.right e ∈ S ∧ p e ≠ 1)) ⊆
          s.biUnion t := by
      intro e he
      rw [Finset.mem_filter] at he
      rcases (exists_allowsHead_iff G p S e).mpr he.2 with ⟨v, hvS, hve⟩
      rw [Finset.mem_biUnion]
      rcases Finset.mem_union.mp hvS with hvL | hvR
      · rcases Finset.mem_image.mp hvL with ⟨x, hx, rfl⟩
        refine ⟨Sum.inl x, Finset.mem_toLeft.mp hx, ?_⟩
        simp [t, hve]
      · rcases Finset.mem_biUnion.mp hvR with ⟨i, hi, hvi⟩
        refine ⟨Sum.inr i, Finset.mem_toRight.mp hi, ?_⟩
        simp only [t, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨v, hvi, hve⟩
    have hallow_le : G.allowed p S ≤ (s.biUnion t).card :=
      Finset.card_le_card hallow_sub
    have hfrac_nonneg : ∀ v : V, 0 ≤ frac b v := fun v => frac_nonneg (hnonneg v)
    have hdisj_sR : (sR : Set ι).PairwiseDisjoint B := by
      intro i _ j _ hij
      exact hdisj i j hij
    have hsum_sR_frac :
        ∑ i ∈ sR, ∑ v ∈ B i, frac b v ≤ ∑ v ∈ S, frac b v := by
      rw [← Finset.sum_biUnion hdisj_sR]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
        (fun v _ _ => hfrac_nonneg v)
    have hshort_sR : ∑ i ∈ sR, (1 - ∑ v ∈ B i, frac b v) < 1 := by
      calc ∑ i ∈ sR, (1 - ∑ v ∈ B i, frac b v)
          ≤ ∑ i ∈ sR, max (0 : ℝ) (1 - ∑ v ∈ B i, frac b v) :=
            Finset.sum_le_sum fun i _ => le_max_right _ _
        _ ≤ ∑ i : ι, max (0 : ℝ) (1 - ∑ v ∈ B i, frac b v) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ sR)
              (fun i _ _ => le_max_left _ _)
        _ < 1 := hshort
    have hshort_eq :
        ∑ i ∈ sR, (1 - ∑ v ∈ B i, frac b v) =
          (sR.card : ℝ) - ∑ i ∈ sR, ∑ v ∈ B i, frac b v := by
      rw [Finset.sum_sub_distrib]
      simp
    have hfrac_gt : (sR.card : ℝ) - 1 < ∑ v ∈ S, frac b v := by
      linarith
    have hb_split : ∑ v ∈ S, b v =
        (∑ v ∈ S, (floorVec b v : ℝ)) + ∑ v ∈ S, frac b v := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => (floorVec_add_frac b v).symm
    have hsL_real : (sL.card : ℝ) ≤ ∑ v ∈ S, (floorVec b v : ℝ) := by
      exact_mod_cast hsL_card
    have hlt_real : ((sL.card + sR.card : ℕ) : ℝ) < ((G.allowed p S + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [hallowed S]
    have hlt_nat : sL.card + sR.card < G.allowed p S + 1 := Nat.cast_lt.mp hlt_real
    omega
  rcases (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall with ⟨g, hg_inj, hg_mem⟩
  have hcard_copy :
      Fintype.card ((Σ v : V, Fin (floorVec b v)) ⊕ ι) = Fintype.card E := by
    have hcast :
        ((Fintype.card ((Σ v : V, Fin (floorVec b v)) ⊕ ι) : ℕ) : ℝ) =
          (Fintype.card E : ℝ) := by
      rw [Fintype.card_sum, Fintype.card_sigma]
      simp only [Fintype.card_fin]
      push_cast
      rw [← hk, ← Finset.sum_add_distrib]
      simp_rw [floorVec_add_frac]
      exact hsum
    exact Nat.cast_injective hcast
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard_copy⟩
  let eqv : ((Σ v : V, Fin (floorVec b v)) ⊕ ι) ≃ E := Equiv.ofBijective g hg_bij
  have hex_f : ∀ i : ι, ∃ v ∈ B i, AllowsHead G p (g (Sum.inr i)) v := by
    intro i
    simpa [t] using hg_mem (Sum.inr i)
  let f : ι → V := fun i => Classical.choose (hex_f i)
  have hf_mem : ∀ i : ι, f i ∈ B i := fun i => (Classical.choose_spec (hex_f i)).1
  have hf_allow : ∀ i : ι, AllowsHead G p (g (Sum.inr i)) (f i) :=
    fun i => (Classical.choose_spec (hex_f i)).2
  let target : ((Σ v : V, Fin (floorVec b v)) ⊕ ι) → V := Sum.elim Sigma.fst f
  have htarget_allow : ∀ c, AllowsHead G p (eqv c) (target c) := by
    rintro (x | i)
    · simpa [t, target, eqv] using hg_mem (Sum.inl x)
    · simpa [target, eqv] using hf_allow i
  have hedge_allow : ∀ e : E,
      ∃ β : Bool, (if β then G.left e else G.right e) = target (eqv.symm e) ∧
        (p e = 0 → β = false) ∧ (p e = 1 → β = true) := by
    intro e
    rw [← allowsHead_iff_exists_bool]
    simpa using htarget_allow (eqv.symm e)
  let o : E → Bool := fun e => Classical.choose (hedge_allow e)
  have ho_head : ∀ e : E, G.head o e = target (eqv.symm e) :=
    fun e => (Classical.choose_spec (hedge_allow e)).1
  have ho_resp : Net.Respects o p :=
    fun e => (Classical.choose_spec (hedge_allow e)).2
  have hf_inj : Function.Injective f := injective_of_mem_disjoint hdisj hf_mem
  have ho_indeg : G.indeg o = rounded b (univ.image f) := by
    funext w
    unfold Net.indeg rounded
    have hcard_eqv :
        (univ.filter fun e : E => G.head o e = w).card =
          (univ.filter fun c : (Σ v : V, Fin (floorVec b v)) ⊕ ι => target c = w).card := by
      simp_rw [ho_head]
      refine Finset.card_bij (fun e _ => eqv.symm e) ?_ ?_ ?_
      · intro e he
        simpa using he
      · intro e₁ _ e₂ _ h
        exact eqv.symm.injective h
      · intro c hc
        refine ⟨eqv c, ?_, eqv.symm_apply_apply c⟩
        simpa using hc
    rw [hcard_eqv]
    have hsplit :
        (univ.filter fun c : (Σ v : V, Fin (floorVec b v)) ⊕ ι => target c = w).card =
          (univ.filter fun x : (Σ v : V, Fin (floorVec b v)) => x.1 = w).card +
            (univ.filter fun i : ι => f i = w).card := by
      let u := univ.filter fun c : (Σ v : V, Fin (floorVec b v)) ⊕ ι => target c = w
      rw [← u.card_toLeft_add_card_toRight]
      congr 1
      · congr 1
        ext x
        simp [u, target]
      · congr 1
        ext i
        simp [u, target]
    rw [hsplit]
    congr 1
    · have hleft :
          (univ.filter fun x : (Σ v : V, Fin (floorVec b v)) => x.1 = w) =
            ({w} : Finset V).sigma (fun v => (univ : Finset (Fin (floorVec b v)))) := by
        ext ⟨v, j⟩
        simp
      rw [hleft, Finset.card_sigma]
      simp
    · by_cases hw : w ∈ univ.image f
      · simp only [hw, ↓reduceIte]
        rcases Finset.mem_image.mp hw with ⟨i₀, _, rfl⟩
        have hright : (univ.filter fun i : ι => f i = f i₀) = {i₀} := by
          ext i
          simp [hf_inj.eq_iff]
        rw [hright, Finset.card_singleton]
      · simp only [hw, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hfi
        apply hw
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hfi⟩
  exact ⟨f, hf_mem, o, ho_indeg, ho_resp⟩

/-- Every point `p ∈ G.body b` is realized by a rounded demand of some transversal `f` of `B`. -/
theorem block_realizes {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hk : (∑ v : V, frac b v) = Fintype.card ι)
    (hshort : (∑ i : ι, max (0 : ℝ) (1 - ∑ v ∈ B i, frac b v)) < 1)
    {p : E → ℝ} (hp : p ∈ G.body b) :
    ∃ f : ι → V, (∀ i, f i ∈ B i) ∧ G.Realizes (rounded b (univ.image f)) p :=
  block_realizes_of_bounds G b B hdisj hk hshort
    (body_sum_le_allowed G hp) (body_sum G hp) (body_nonneg G hp)

/-- Combined first-paragraph statement of Theorem 7.2 (`blocks`):
for disjoint nonempty blocks `B : ι → Finset V` in `terminals b` with
`1 ≤ Fintype.card ι`, `(∑ v, frac b v) = Fintype.card ι`, and `G.Valid b`,
under both printed hypotheses of the blocks theorem, every `p ∈ G.body b` is realized by
a rounded transversal demand, and every rounded transversal demand is usable. -/
theorem block_hall {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (_hnonempty : ∀ i, (B i).Nonempty)
    (_hterm : ∀ i, B i ⊆ terminals b)
    (_hk_pos : 1 ≤ Fintype.card ι)
    (hk : (∑ v : V, frac b v) = Fintype.card ι)
    (_hvalid : G.Valid b)
    (hshort : (∑ i : ι, max (0 : ℝ) (1 - ∑ v ∈ B i, frac b v)) < 1)
    (hcut : ∀ S : Finset V, Proper S →
      G.capacity S - ∑ v ∈ S, floorVec b v >
        (univ.filter fun i => (B i ∩ S).Nonempty).card) :
    (∀ p ∈ G.body b, ∃ f : ι → V, (∀ i, f i ∈ B i) ∧ G.Realizes (rounded b (univ.image f)) p) ∧
      (∀ f : ι → V, (∀ i, f i ∈ B i) → G.Usable (rounded b (univ.image f))) :=
  ⟨fun _ hp => block_realizes G b B hdisj hk hshort hp, block_usable G b B hcut⟩

end BlockHall

end Networks
