-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.HalfMatch
public import Networks.Common

/-! # Six half terminals and the marked pairs of Lemma 5.2

A bound on the residual capacity of a terminal subset retains a witnessing
shore in the whole network. Uncrossing these witnesses gives simultaneous
bounds on the intersection and union, even with nonterminal vertices.
-/

@[expose] public section

noncomputable section
namespace Networks
namespace Net.Marks

open Finset
open scoped Classical
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : Net V E} {b : V → ℝ} {A B P Q : Finset V}

structure Six (G : Net V E) (b : V → ℝ) : Prop where
  valid : G.Valid b
  card : (terminals b).card = 6
  halves : ∀ v ∈ terminals b, frac b v = 1 / 2

/-- Some shore with these terminals has at most n units left above the floors. -/
def Low (G : Net V E) (b : V → ℝ) (A : Finset V) (n : ℕ) : Prop :=
  ∃ S : Finset V, S ∩ terminals b = A ∧ G.capacity S ≤ (∑ v ∈ S, floorVec b v) + n

/-- A pair is marked if it or its complement has a witness of margin one. -/
def Mark (G : Net V E) (b : V → ℝ) (P : Finset V) : Prop :=
  P ⊆ terminals b ∧ P.card = 2 ∧ (Low G b P 2 ∨ Low G b (terminals b \ P) 3)

lemma Six.lower (h : Six G b) {S : Finset V} (hs : Proper S) :
    2 * (∑ v ∈ S, floorVec b v) + (S ∩ terminals b).card + 2 ≤ 2 * G.capacity S := by
  obtain ⟨p, hp⟩ := G.valid_nonempty h.valid
  have hb : ∑ v ∈ S, b v = (∑ v ∈ S, (floorVec b v : ℝ)) +
      ((S ∩ terminals b).card : ℝ) * (1 / 2) := by
    calc
      _ = ∑ v ∈ S, ((floorVec b v : ℝ) + if v ∈ terminals b then 1 / 2 else 0) :=
        sum_congr rfl fun v _ => HalfMatch.half_formula hp h.halves v
      _ = _ := by rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul]
  have hc := G.cut_lower h.valid S hs
  rw [hb] at hc
  have he : 2 * (∑ v ∈ S, (floorVec b v : ℝ)) + ((S ∩ terminals b).card : ℝ) + 2 ≤
      2 * (G.capacity S : ℝ) := by linarith
  exact_mod_cast he

lemma Six.lower_trace (h : Six G b) {S : Finset V} (ha : S ∩ terminals b = A)
    (hp : 0 < A.card) (hu : A.card < 6) :
    2 * (∑ v ∈ S, floorVec b v) + A.card + 2 ≤ 2 * G.capacity S := by
  have hs : Proper S := by
    constructor
    · rw [← ha] at hp
      exact (card_pos.mp hp).mono inter_subset_left
    · intro he
      rw [← ha, he, univ_inter, h.card] at hu
      omega
  rw [← ha]
  exact h.lower hs

/-- The two new integral bounds sum to at most the old bounds. -/
lemma Six.uncross (h : Six G b) {m n : ℕ} (ha : Low G b A m) (hb : Low G b B n)
    (hi : 0 < (A ∩ B).card) (hu : (A ∪ B).card < 6) :
    ∃ i j : ℕ, Low G b (A ∩ B) i ∧ Low G b (A ∪ B) j ∧
      (A ∩ B).card + 2 ≤ 2 * i ∧ (A ∪ B).card + 2 ≤ 2 * j ∧ i + j ≤ m + n := by
  obtain ⟨S, hs, hS⟩ := ha
  obtain ⟨T, ht, hT⟩ := hb
  have hI : (S ∩ T) ∩ terminals b = A ∩ B := by
    rw [← hs, ← ht]
    ext v
    simp only [mem_inter]
    tauto
  have hU : (S ∪ T) ∩ terminals b = A ∪ B := by rw [union_inter_distrib_right, hs, ht]
  have hle : (A ∩ B).card ≤ (A ∪ B).card :=
    card_le_card (Subset.trans inter_subset_left subset_union_left)
  have h₁ := h.lower_trace hI hi (hle.trans_lt hu)
  have h₂ := h.lower_trace hU (hi.trans_le hle) hu
  have h₃ := G.capacity_submodular S T
  have h₄ : (∑ v ∈ S ∪ T, floorVec b v) + (∑ v ∈ S ∩ T, floorVec b v) =
      (∑ v ∈ S, floorVec b v) + ∑ v ∈ T, floorVec b v := sum_union_inter
  refine ⟨G.capacity (S ∩ T) - ∑ v ∈ S ∩ T, floorVec b v,
    G.capacity (S ∪ T) - ∑ v ∈ S ∪ T, floorVec b v,
    ⟨S ∩ T, hI, ?_⟩, ⟨S ∪ T, hU, ?_⟩, ?_, ?_, ?_⟩ <;> omega

omit [Fintype V] in
lemma card_inter_diff {D : Finset V} (ha : A ⊆ D) (B : Finset V) :
    (A ∩ (D \ B)).card + (A ∩ B).card = A.card := by
  have he : A ∩ (D \ B) = A \ B := by
    ext v
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha h.1, h.2⟩⟩
  rw [he, card_sdiff_add_card_inter]

lemma Six.mark_disjoint (h : Six G b) (hp : Mark G b P) (hq : Mark G b Q)
    (hne : P ≠ Q) : Disjoint P Q := by
  obtain ⟨hP, p2, pLow⟩ := hp
  obtain ⟨hQ, q2, qLow⟩ := hq
  by_contra hd
  have hi : (P ∩ Q).card = 1 := by
    have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp
      (mt disjoint_iff_inter_eq_empty.mpr hd))
    have hlt : (P ∩ Q).card < P.card := by
      refine card_lt_card ⟨inter_subset_left, fun hsub => hne ?_⟩
      exact eq_of_subset_of_card_le (Subset.trans hsub inter_subset_right) (by omega)
    omega
  have pc : (terminals b \ P).card = 4 := by rw [card_sdiff_of_subset hP, h.card, p2]
  have qc : (terminals b \ Q).card = 4 := by rw [card_sdiff_of_subset hQ, h.card, q2]
  have hi' := card_inter_diff hP Q
  have hi'' := card_inter_diff hQ P
  rw [inter_comm Q P, inter_comm Q (terminals b \ P)] at hi''
  have hi''' := card_inter_diff (show terminals b \ P ⊆ terminals b from sdiff_subset) Q
  rcases pLow with hp | hp <;> rcases qLow with hq | hq
  · have := card_union_add_card_inter P Q
    obtain ⟨i, j, -, -, h₁, h₂, h₃⟩ := h.uncross hp hq (by omega) (by omega)
    omega
  · have := card_union_add_card_inter P (terminals b \ Q)
    obtain ⟨i, j, -, -, h₁, h₂, h₃⟩ := h.uncross hp hq (by omega) (by omega)
    omega
  · have := card_union_add_card_inter (terminals b \ P) Q
    obtain ⟨i, j, -, -, h₁, h₂, h₃⟩ := h.uncross hp hq (by omega) (by omega)
    omega
  · have := card_union_add_card_inter (terminals b \ P) (terminals b \ Q)
    obtain ⟨i, j, -, -, h₁, h₂, h₃⟩ := h.uncross hp hq (by omega) (by omega)
    omega

/-- A selection splits every marked pair. -/
def Splits (G : Net V E) (b : V → ℝ) (B : Finset V) : Prop :=
  ∀ P, Mark G b P → (B ∩ P).card = 1

lemma Six.mark_four (h : Six G b) (ha : A ⊆ terminals b) (h4 : A.card = 4)
    (hl : Low G b A 3) : Mark G b (terminals b \ A) := by
  refine ⟨sdiff_subset, by rw [card_sdiff_of_subset ha, h.card, h4], Or.inr ?_⟩
  rwa [Finset.sdiff_sdiff_eq_self ha]

lemma Six.excludes_four (h : Six G b) (hs : Splits G b B)
    (ha : A ⊆ terminals b) (h4 : A.card = 4) (hba : B ⊆ A)
    (hl : Low G b A 3) : False := by
  have h₁ := hs _ (h.mark_four ha h4 hl)
  have h₂ := card_inter_diff (Subset.trans hba ha) A
  rw [inter_eq_left.mpr hba] at h₂
  omega

/-- Once the marks are split, a failing shore must have exactly the selected
three terminals. The other two possible sizes would give a monochromatic mark. -/
lemma Six.bad_low (h : Six G b) (hb : B ⊆ terminals b) (h3 : B.card = 3)
    (hs : Splits G b B) (hn : ¬ G.Usable (rounded b B)) : Low G b B 3 := by
  unfold Usable at hn
  push Not at hn
  obtain ⟨S, hS, hc⟩ := hn
  rw [rounded_sum] at hc
  let A := S ∩ terminals b
  have ha : A ⊆ terminals b := inter_subset_right
  have he : S ∩ B = B ∩ A := by
    rw [inter_comm B A]
    symm
    exact (inter_assoc S (terminals b) B).trans (by rw [inter_eq_right.mpr hb])
  rw [he] at hc
  have hl : 2 * (∑ v ∈ S, floorVec b v) + A.card + 2 ≤ 2 * G.capacity S := h.lower hS
  have h₁ : (B ∩ A).card ≤ B.card := card_le_card inter_subset_left
  have h₂ : (B ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have cases : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 := by omega
  rcases cases with h2 | h3' | h4
  · have hm : Mark G b A := ⟨ha, h2, Or.inl ⟨S, rfl, by omega⟩⟩
    have := hs A hm
    omega
  · have hba : B = A := by
      have ht : B ∩ A = B := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact eq_of_subset_of_card_le (inter_eq_left.mp ht) (by omega)
    exact ⟨S, hba.symm, by omega⟩
  · have hba : B ⊆ A :=
      inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
    exact (h.excludes_four hs ha h4 hba ⟨S, rfl, by omega⟩).elim

/-- In the presence of a mark, every triple splitting the marks works. -/
lemma Six.usable_of_mark (h : Six G b) (hp : Mark G b P)
    (hb : B ⊆ terminals b) (h3 : B.card = 3) (hs : Splits G b B) :
    G.Usable (rounded b B) := by
  by_contra hn
  have hl := h.bad_low hb h3 hs hn
  have hi := hs P hp
  obtain ⟨hP, p2, hp | hp⟩ := hp
  · have := card_union_add_card_inter B P
    obtain ⟨i, j, -, hj, h₁, h₂, h₃⟩ := h.uncross hl hp (by omega) (by omega)
    have ej : j = 3 := by omega
    subst j
    exact h.excludes_four hs (union_subset hb hP) (by omega) subset_union_left hj
  · have pc : (terminals b \ P).card = 4 := by rw [card_sdiff_of_subset hP, h.card, p2]
    have hi' := card_inter_diff hb P
    have := card_union_add_card_inter B (terminals b \ P)
    obtain ⟨i, j, hiLow, -, h₁, h₂, h₃⟩ := h.uncross hl hp (by omega) (by omega)
    have ei : i = 2 := by omega
    subst i
    have hm : Mark G b (B ∩ (terminals b \ P)) :=
      ⟨Subset.trans inter_subset_left hb, by omega, Or.inl hiLow⟩
    have hsplit := hs _ hm
    rw [inter_eq_right.mpr inter_subset_left] at hsplit
    omega

/-- Two failing triples that meet in two terminals force a mark. -/
lemma Six.mark_of_cross (h : Six G b) (ha : A ⊆ terminals b) (hb : B ⊆ terminals b)
    (ha3 : A.card = 3) (hb3 : B.card = 3) (hi : (A ∩ B).card = 2)
    (hla : Low G b A 3) (hlb : Low G b B 3) : ∃ P, Mark G b P := by
  have := card_union_add_card_inter A B
  obtain ⟨i, j, hI, hU, h₁, h₂, h₃⟩ := h.uncross hla hlb (by omega) (by omega)
  by_cases ei : i = 2
  · subst i
    exact ⟨_, Subset.trans inter_subset_left ha, hi, Or.inl hI⟩
  · have ej : j = 3 := by omega
    subst j
    exact ⟨_, h.mark_four (union_subset ha hb) (by omega) hU⟩

end Net.Marks
end Networks
