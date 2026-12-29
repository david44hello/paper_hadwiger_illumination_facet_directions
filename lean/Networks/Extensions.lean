-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Linarith

/-! # Two extensions of a common partial rounding (Theorem 4.4) -/

@[expose] public section

noncomputable section
namespace Networks
open Finset

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- In the graph left after deleting the other terminals, a vertex cut into two
sides with no edge across separates two nonempty parts of `C`. Equivalently,
the graph on `C` joining terminals by paths through nonterminals is disconnected. -/
def Net.TerminalDisconnected (G : Net V E) (D C : Finset V) : Prop :=
  C ⊆ D ∧ ∃ W : Finset V, (C ∩ W).Nonempty ∧ (C \ W).Nonempty ∧
    ∀ e, G.Crosses W e → G.left e ∈ D \ C ∨ G.right e ∈ D \ C

namespace Extensions

variable {G : Net V E} {b : V → ℝ} {A B D S T I J : Finset V} {x y : V}

/-- No edge has one end in each piece. -/
def Separated (G : Net V E) (I J : Finset V) : Prop :=
  ∀ e, (G.left e ∈ I → G.right e ∉ J) ∧ (G.left e ∈ J → G.right e ∉ I)

/-- Both cut counts are submodular, with equality if the two differences
are separated. This also gives the addition formula for opposite shores. -/
structure Cut (G : Net V E) (b : V → ℝ) (F : Finset V → ℕ) (r : ℕ) : Prop where
  lower : ∀ S, Proper S → (∑ v ∈ S, b v) + r ≤ (F S : ℝ)
  empty : F ∅ = 0
  full : F univ = Fintype.card E
  submod : ∀ S T, F (S ∪ T) + F (S ∩ T) ≤ F S + F T
  add : ∀ S T, Separated G (S \ T) (T \ S) → F (S ∪ T) + F (S ∩ T) = F S + F T

section Edges
variable (G) (L R : E → Prop) [DecidablePred L] [DecidablePred R]

def hits (S : Finset V) : Finset E :=
  univ.filter fun e => (G.left e ∈ S ∧ L e) ∨ (G.right e ∈ S ∧ R e)

omit [Fintype V] in
theorem hits_union (S T : Finset V) :
    hits G L R (S ∪ T) = hits G L R S ∪ hits G L R T := by
  ext e
  simp only [hits, mem_filter, mem_univ, true_and, mem_union]
  grind

omit [Fintype V] in
theorem hits_inter (S T : Finset V) :
    hits G L R (S ∩ T) ⊆ hits G L R S ∩ hits G L R T := by
  intro e
  simp only [hits, mem_filter, mem_univ, true_and, mem_inter]
  grind

omit [Fintype V] in
theorem hits_inter_eq (h : Separated G (S \ T) (T \ S)) :
    hits G L R (S ∩ T) = hits G L R S ∩ hits G L R T := by
  refine Subset.antisymm (hits_inter G L R S T) ?_
  intro e
  have he := h e
  simp only [hits, mem_filter, mem_univ, true_and, mem_inter, mem_sdiff] at he ⊢
  grind

theorem cut_of_hits {F : Finset V → ℕ} {r : ℕ}
    (hF : ∀ S, F S = (hits G L R S).card)
    (hends : ∀ e, L e ∨ R e)
    (hl : ∀ S, Proper S → (∑ v ∈ S, b v) + r ≤ (F S : ℝ)) :
    Cut G b F r := by
  refine ⟨hl, ?_, ?_, ?_, ?_⟩
  · simp [hF, hits]
  · simp [hF, hits, hends]
  · intro S T
    simp only [hF, hits_union]
    exact (Nat.add_le_add_left (card_le_card (hits_inter G L R S T)) _).trans_eq
      (card_union_add_card_inter _ _)
  · intro S T h
    simp only [hF, hits_union, hits_inter_eq G L R h]
    exact card_union_add_card_inter _ _

theorem capacity_cut
    (hl : ∀ S, Proper S → (∑ v ∈ S, b v) + 1 ≤ (G.capacity S : ℝ)) :
    Cut G b G.capacity 1 := by
  apply cut_of_hits G (fun _ => True) (fun _ => True)
  · intro S
    simp [hits, Net.capacity]
  · simp
  · simpa using hl

theorem allowed_cut (p : E → ℝ)
    (hl : ∀ S, (∑ v ∈ S, b v) ≤ (G.allowed p S : ℝ)) :
    Cut G b (G.allowed p) 0 := by
  apply cut_of_hits G (fun e => p e ≠ 0) (fun e => p e ≠ 1)
  · intro S
    rfl
  · intro e
    by_cases h : p e = 0
    · exact Or.inr (by simp [h])
    · exact Or.inl h
  · intro S _
    simpa using hl S

end Edges

section Splitting

variable {w : V → ℝ} {C : Finset V}

/-- At equality the shore can be split into two pieces, each strictly below
the threshold. We use this with the error on one shore and its negative on
the opposite shore. -/
def Splits (G : Net V E) (w : V → ℝ) (S : Finset V) : Prop :=
  ∃ I J : Finset V, I ∪ J = S ∧ Disjoint I J ∧ Separated G I J ∧
    Proper I ∧ Proper J ∧ (∑ v ∈ I, w v) < 1 ∧ (∑ v ∈ J, w v) < 1

omit [Fintype V] in
theorem mass_bound (hpos : ∀ v ∈ C, 0 < w v)
    (hneg : ∀ v ∈ S, v ∉ C → w v ≤ 0 ∧ (v ∈ D → w v < 0))
    (hmax : (∑ v ∈ C, w v) ≤ 1) :
    (∑ v ∈ S, w v) ≤ 1 ∧
      ((∑ v ∈ S, w v) = 1 → (∑ v ∈ C, w v) = 1 ∧ C ⊆ S ∧ Disjoint S (D \ C)) := by
  have h₁ := sum_inter_add_sum_sdiff S C w
  have h₂ := sum_inter_add_sum_sdiff C S w
  rw [inter_comm C S] at h₂
  have hp : ∀ v ∈ C \ S, 0 ≤ w v := fun v hv => (hpos v (mem_sdiff.mp hv).1).le
  have hn : ∀ v ∈ S \ C, w v ≤ 0 := by
    intro v hv
    obtain ⟨hs, hc⟩ := mem_sdiff.mp hv
    exact (hneg v hs hc).1
  have h₃ := sum_nonneg hp
  have h₄ := sum_nonpos hn
  refine ⟨by linarith, fun he => ⟨by linarith, ?_, ?_⟩⟩
  · have hz := (sum_eq_zero_iff_of_nonneg hp).mp (by linarith)
    intro v hv
    by_contra hs
    exact (hpos v hv).ne' (hz v (mem_sdiff.mpr ⟨hv, hs⟩))
  · have hz := (sum_eq_zero_iff_of_nonpos hn).mp (by linarith)
    apply disjoint_left.mpr
    intro v hs hv
    obtain ⟨hd, hc⟩ := mem_sdiff.mp hv
    exact ((hneg v hs hc).2 hd).ne (hz v (mem_sdiff.mpr ⟨hs, hc⟩))

omit [Fintype E] [DecidableEq E] in
theorem mass_split (hpos : ∀ v ∈ C, 0 < w v)
    (hneg : ∀ v ∈ S, v ∉ C → w v ≤ 0 ∧ (v ∈ D → w v < 0))
    (hmax : (∑ v ∈ C, w v) ≤ 1)
    (hdisc : (∑ v ∈ C, w v) = 1 → G.TerminalDisconnected D C) :
    (∑ v ∈ S, w v) ≤ 1 ∧ ((∑ v ∈ S, w v) = 1 → Splits G w S) := by
  obtain ⟨hle, heq⟩ := mass_bound hpos hneg hmax
  refine ⟨hle, fun h => ?_⟩
  obtain ⟨hC, hCS, haway⟩ := heq h
  obtain ⟨_, W, ⟨u, hu⟩, ⟨v, hv⟩, hW⟩ := hdisc hC
  obtain ⟨huC, huW⟩ := mem_inter.mp hu
  obtain ⟨hvC, hvW⟩ := mem_sdiff.mp hv
  have hlt : ∀ T ⊆ S, ∀ z ∈ C, z ∉ T → (∑ i ∈ T, w i) < 1 := by
    intro T hT z hz hn
    obtain ⟨hl, he⟩ := mass_bound hpos (S := T) (fun i hi => hneg i (hT hi)) hmax
    exact hl.lt_of_ne fun ht => hn ((he ht).2.1 hz)
  have hi : u ∈ S ∩ W := mem_inter.mpr ⟨hCS huC, huW⟩
  have hj : v ∈ S \ W := mem_sdiff.mpr ⟨hCS hvC, hvW⟩
  have hni : v ∉ S ∩ W := fun ht => hvW (mem_inter.mp ht).2
  have hnj : u ∉ S \ W := fun ht => (mem_sdiff.mp ht).2 huW
  refine ⟨S ∩ W, S \ W, ?_, ?_, ?_, ⟨⟨u, hi⟩, ?_⟩, ⟨⟨v, hj⟩, ?_⟩,
    hlt _ inter_subset_left v hvC hni, hlt _ sdiff_subset u huC hnj⟩
  · ext z
    simp only [mem_union, mem_inter, mem_sdiff]
    grind
  · exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 (mem_inter.mp h₁).2
  · intro e
    have hagree : G.left e ∈ S → G.right e ∈ S → (G.left e ∈ W ↔ G.right e ∈ W) := by
      intro hl hr
      by_contra hcross
      exact (hW e hcross).elim (disjoint_left.mp haway hl) (disjoint_left.mp haway hr)
    simp only [mem_inter, mem_sdiff]
    grind
  · intro ht
    exact hni (ht.symm ▸ mem_univ v)
  · intro ht
    exact hnj (ht.symm ▸ mem_univ u)

end Splitting

variable {g : V → ℕ} {k r : ℕ} {F : Finset V → ℕ}

def err (b : V → ℝ) (g : V → ℕ) (v : V) := (g v : ℝ) - b v

/-- The partial demand is one unit short. Its error is controlled on all
shores, and its negative is controlled on shores missing both candidates. -/
structure Partial (G : Net V E) (b : V → ℝ) (g : V → ℕ) (x y : V) : Prop where
  total : (∑ v, g v) + 1 = Fintype.card E
  deficit : (∑ v, err b g v) = -1
  upper : ∀ S, (∑ v ∈ S, err b g v) ≤ 1 ∧
    ((∑ v ∈ S, err b g v) = 1 → Splits G (err b g) S)
  lower : ∀ S : Finset V, x ∉ S → y ∉ S → (∑ v ∈ S, -err b g v) ≤ 1 ∧
    ((∑ v ∈ S, -err b g v) = 1 → Splits G (fun v => -err b g v) S)

section Rounding

omit [Fintype V] [DecidableEq V] in
theorem frac_bounds (hb : ∀ v, 0 ≤ b v) (v : V) :
    0 ≤ frac b v ∧ frac b v < 1 := by
  unfold frac floorVec
  exact ⟨sub_nonneg.mpr (Nat.floor_le (hb v)), by linarith [Nat.lt_floor_add_one (b v)]⟩

omit [Fintype V] in
theorem err_mem {v : V} (hv : v ∈ A) :
    err b (rounded b A) v = 1 - frac b v := by
  simp [err, rounded, hv, frac]
  linarith

omit [Fintype V] in
theorem err_notMem {v : V} (hv : v ∉ A) :
    err b (rounded b A) v = -frac b v := by
  simp [err, rounded, hv, frac]

omit [Fintype V] in
theorem sum_extend (b : V → ℝ) (S : Finset V) (hx : x ∉ A) :
    (∑ v ∈ S, rounded b (insert x A) v) =
      (∑ v ∈ S, rounded b A v) + if x ∈ S then 1 else 0 := by
  have he : ∀ v, rounded b (insert x A) v = rounded b A v + if v = x then 1 else 0 := by
    intro v
    by_cases h : v = x
    · subst v
      simp [rounded, hx]
    · simp [rounded, h]
  simp [he, sum_add_distrib]

theorem positive_error (hb : ∀ v, 0 ≤ b v)
    (ha : (∑ v ∈ A, (1 - frac b v)) ≤ 1)
    (hx : x ∉ A) (hxt : x ∈ terminals b) :
    (∑ v, max ((rounded b (insert x A) v : ℝ) - b v) 0) < 2 := by
  have he (v : V) : max ((rounded b (insert x A) v : ℝ) - b v) 0 =
      if v ∈ insert x A then 1 - frac b v else 0 := by
    change max (err b (rounded b (insert x A)) v) 0 = _
    obtain ⟨h₁, h₂⟩ := frac_bounds hb v
    by_cases h : v ∈ insert x A
    · rw [err_mem h, ite_eq_left h, max_eq_left (by linarith)]
    · rw [err_notMem h, ite_eq_right h, max_eq_right (by linarith)]
  simp only [he, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_insert hx]
  have hxpos : 0 < frac b x := (mem_filter.mp hxt).2
  linarith

omit [DecidableEq E] in
theorem partial_rounded
    (hsum : (∑ v, b v) = Fintype.card E) (hb : ∀ v, 0 ≤ b v)
    (hk : (∑ v, frac b v) = k) (hcard : A.card + 1 = k)
    (hD : terminals b = insert x (insert y (A ∪ B))) (hAB : Disjoint A B)
    (ha : (∑ v ∈ A, (1 - frac b v)) ≤ 1)
    (hc : (∑ v ∈ B, frac b v) ≤ 1)
    (hda : (∑ v ∈ A, (1 - frac b v)) = 1 → G.TerminalDisconnected (terminals b) A)
    (hdc : (∑ v ∈ B, frac b v) = 1 → G.TerminalDisconnected (terminals b) B) :
    Partial G b (rounded b A) x y := by
  have ht : (∑ v, rounded b A v) + 1 = Fintype.card E := by
    have hf : (∑ v, floorVec b v) + k = Fintype.card E := by
      have hre : (∑ v, (floorVec b v : ℝ)) + (k : ℝ) = (Fintype.card E : ℝ) := by
        unfold frac at hk
        rw [sum_sub_distrib] at hk
        linarith
      exact_mod_cast hre
    simp only [rounded, sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
      sum_const, smul_eq_mul, mul_one]
    omega
  have hf (v : V) (hv : v ∈ terminals b) : 0 < frac b v := (mem_filter.mp hv).2
  refine ⟨ht, ?_, ?_, ?_⟩
  · have ht' : (∑ v, (rounded b A v : ℝ)) + 1 = (Fintype.card E : ℝ) := by
      exact_mod_cast ht
    unfold err
    rw [sum_sub_distrib]
    linarith
  · intro S
    have he : (∑ v ∈ A, err b (rounded b A) v) = ∑ v ∈ A, (1 - frac b v) :=
      sum_congr rfl fun _ hv => err_mem hv
    apply mass_split (C := A) (D := terminals b)
    · intro v hv
      rw [err_mem hv]
      exact sub_pos.mpr (frac_bounds hb v).2
    · intro v _ hv
      rw [err_notMem hv]
      exact ⟨neg_nonpos.mpr (frac_bounds hb v).1, fun hd => neg_lt_zero.mpr (hf v hd)⟩
    · rwa [he]
    · rwa [he]
  · intro S hx hy
    have he : (∑ v ∈ B, -err b (rounded b A) v) = ∑ v ∈ B, frac b v := by
      refine sum_congr rfl fun v hv => ?_
      rw [err_notMem (disjoint_right.mp hAB hv), neg_neg]
    apply mass_split (C := B) (D := terminals b)
    · intro v hv
      rw [err_notMem (disjoint_right.mp hAB hv), neg_neg]
      exact hf v (by simp [hD, hv])
    · intro v hs hv
      by_cases h : v ∈ A
      · rw [err_mem h]
        have hh := neg_lt_zero.mpr (sub_pos.mpr (frac_bounds hb v).2)
        exact ⟨hh.le, fun _ => hh⟩
      · have hn : v ∉ terminals b := by
          rw [hD]
          simp only [mem_insert, mem_union]
          grind
        have hz : ¬ 0 < frac b v := fun hpos => hn (mem_filter.mpr ⟨mem_univ _, hpos⟩)
        rw [err_notMem h, neg_neg]
        exact ⟨le_of_not_gt hz, fun hd => (hn hd).elim⟩
    · rwa [he]
    · rwa [he]

end Rounding

section Margins
omit [DecidableEq E]

theorem Cut.add_parts (H : Cut G b F r) (hd : Disjoint I J) (h : Separated G I J) :
    F (I ∪ J) = F I + F J := by
  have he := H.add I J (by rwa [sdiff_eq_self_of_disjoint hd, sdiff_eq_self_of_disjoint hd.symm])
  rwa [disjoint_iff_inter_eq_empty.mp hd, H.empty, add_zero] at he

theorem Cut.add_opposite (H : Cut G b F r) (hd : Disjoint I J) (h : Separated G I J) :
    Fintype.card E + F (I ∪ J)ᶜ = F Iᶜ + F Jᶜ := by
  have hs : Separated G (Iᶜ \ Jᶜ) (Jᶜ \ Iᶜ) := by
    intro e
    have he := h e
    simp only [mem_sdiff, mem_compl, not_not]
    grind
  have he := H.add Iᶜ Jᶜ hs
  rwa [← compl_inter, ← compl_union, disjoint_iff_inter_eq_empty.mp hd, compl_empty,
    H.full] at he

theorem Partial.opposite (P : Partial G b g x y) (S : Finset V) :
    (∑ v ∈ Sᶜ, -err b g v) = 1 + ∑ v ∈ S, err b g v := by
  rw [sum_neg_distrib]
  linarith only [sum_add_sum_compl S (err b g), P.deficit]

theorem Partial.both_le (P : Partial G b g x y) (hx : x ∈ S) (hy : y ∈ S) :
    (∑ v ∈ S, err b g v) ≤ 0 := by
  have h := (P.lower Sᶜ (by simpa) (by simpa)).1
  rw [P.opposite] at h
  linarith

theorem Cut.integral (H : Cut G b F r) (hs : Proper S) (n : ℕ)
    (h : (∑ v ∈ S, err b g v) + n < 1) : (∑ v ∈ S, g v) + r + n ≤ F S := by
  unfold err at h
  rw [sum_sub_distrib, ← Nat.cast_sum] at h
  have he : ((∑ v ∈ S, g v : ℕ) : ℝ) + r + n < (F S : ℝ) + 1 := by
    linarith only [h, H.lower S hs]
  have hn : (∑ v ∈ S, g v) + r + n < F S + 1 := by exact_mod_cast he
  omega

/-- The usual margin is `r`. At error one both pieces contribute `r`. -/
theorem Cut.margins (H : Cut G b F r) (P : Partial G b g x y) (hs : Proper S) :
    (∑ v ∈ S, g v) + r ≤ F S ∧
    ((∑ v ∈ S, err b g v) = 1 → (∑ v ∈ S, g v) + r + r ≤ F S) := by
  obtain ⟨hle, heq⟩ := P.upper S
  rcases hle.lt_or_eq with hl | he
  · exact ⟨H.integral hs 0 (by simpa), fun h => (hl.ne h).elim⟩
  obtain ⟨I, J, hU, hd, hsep, hi, hj, hi', hj'⟩ := heq he
  have h₁ := H.integral (g := g) hi 0 (by simpa)
  have h₂ := H.integral (g := g) hj 0 (by simpa)
  rw [← hU, H.add_parts hd hsep, sum_union hd]
  omega

theorem Cut.opposite_piece (H : Cut G b F r) (P : Partial G b g x y) (hi : Proper I)
    (he : (∑ v ∈ I, -err b g v) < 1) :
    (∑ v ∈ Iᶜ, g v) + r + 1 ≤ F Iᶜ := by
  have hc : Proper Iᶜ :=
    ⟨ne_empty_iff_nonempty.mp (mt (compl_eq_empty_iff I).mp hi.2),
      (compl_ne_univ_iff_nonempty I).mpr hi.1⟩
  apply H.integral hc 1
  have ho := P.opposite Iᶜ
  rw [compl_compl] at ho
  rw [Nat.cast_one]
  linarith

/-- On a shore containing both candidates the usual margin increases by
one. At zero error we get the extra contribution from the opposite split. -/
theorem Cut.both_margins (H : Cut G b F r) (P : Partial G b g x y)
    (hs : Proper S) (hx : x ∈ S) (hy : y ∈ S) :
    (∑ v ∈ S, g v) + r + 1 ≤ F S ∧
    ((∑ v ∈ S, err b g v) = 0 → (∑ v ∈ S, g v) + r + r + 1 ≤ F S) := by
  rcases (P.both_le hx hy).lt_or_eq with hl | he
  · exact ⟨H.integral hs 1 (by rw [Nat.cast_one]; linarith), fun h => (hl.ne h).elim⟩
  obtain ⟨I, J, hU, hd, hsep, hi, hj, hi', hj'⟩ :=
    (P.lower Sᶜ (by simpa) (by simpa)).2 (by rw [P.opposite, he, add_zero])
  have h₁ := H.opposite_piece P hi hi'
  have h₂ := H.opposite_piece P hj hj'
  have h₃ := H.add_opposite hd hsep
  rw [hU, compl_compl] at h₃
  have h₄ := sum_union_inter (s₁ := Iᶜ) (s₂ := Jᶜ) (f := g)
  rw [← compl_inter, ← compl_union, disjoint_iff_inter_eq_empty.mp hd, compl_empty,
    hU, compl_compl] at h₄
  have ht := P.total
  omega

end Margins

section Cover
omit [DecidableEq E]

theorem Cut.point_bounds (H : Cut G b F 0) (P : Partial G b g x y) (S : Finset V) :
    (∑ v ∈ S, g v) ≤ F S ∧ (x ∈ S → y ∈ S → (∑ v ∈ S, g v) + 1 ≤ F S) := by
  by_cases h₀ : S = ∅
  · simp [h₀]
  by_cases h₁ : S = univ
  · rw [h₁, H.full]
    have ht := P.total
    omega
  have hs : Proper S := ⟨ne_empty_iff_nonempty.mp h₀, h₁⟩
  exact ⟨(H.margins P hs).1, fun hx hy => (H.both_margins P hs hx hy).1⟩

theorem Cut.point_witness (H : Cut G b F 0) (P : Partial G b (rounded b A) x y)
    {z : V} (hz : z ∉ A)
    (hn : ¬ ∀ S, (∑ v ∈ S, rounded b (insert z A) v) ≤ F S) :
    ∃ S : Finset V, z ∈ S ∧ F S = ∑ v ∈ S, rounded b A v := by
  obtain ⟨S, hs⟩ := not_forall.mp hn
  rw [sum_extend b S hz] at hs
  have h := (H.point_bounds P S).1
  refine ⟨S, ?_⟩
  by_cases hm : z ∈ S
  · rw [ite_eq_left hm] at hs
    exact ⟨hm, by omega⟩
  · rw [ite_eq_right hm, add_zero] at hs
    exact (hs h).elim

/-- Two failed extensions would have tight witnesses whose union is not tight. -/
theorem Cut.cover (H : Cut G b F 0) (P : Partial G b (rounded b A) x y)
    (hx : x ∉ A) (hy : y ∉ A) :
    (∀ S, (∑ v ∈ S, rounded b (insert x A) v) ≤ F S) ∨
    (∀ S, (∑ v ∈ S, rounded b (insert y A) v) ≤ F S) := by
  by_contra hn
  obtain ⟨hnx, hny⟩ := not_or.mp hn
  obtain ⟨S, hs, hS⟩ := H.point_witness P hx hnx
  obtain ⟨T, ht, hT⟩ := H.point_witness P hy hny
  have hi := (H.point_bounds P (S ∩ T)).1
  have hu := (H.point_bounds P (S ∪ T)).2 (mem_union_left _ hs) (mem_union_right _ ht)
  have hm := H.submod S T
  have ha := sum_union_inter (s₁ := S) (s₂ := T) (f := rounded b A)
  omega

/-- When the margin is one the error is nonnegative. -/
theorem Cut.small_margin (H : Cut G b F 1) (hs : Proper S)
    (he : F S = (∑ v ∈ S, g v) + 1) : 0 ≤ ∑ v ∈ S, err b g v := by
  have hl := H.lower S hs
  rw [he, Nat.cast_add, Nat.cast_one] at hl
  unfold err
  rw [sum_sub_distrib, ← Nat.cast_sum]
  linarith

/-- Two margins of one would force a total margin of at most two on
the union and intersection. The equality cases provide the missing unit
even if the union is full or the intersection empty. -/
theorem Cut.no_pair (H : Cut G b F 1) (P : Partial G b g x y)
    (hs : Proper S) (ht : Proper T) (hx : x ∈ S) (hy : y ∈ T)
    (hS : F S = (∑ v ∈ S, g v) + 1) (hT : F T = (∑ v ∈ T, g v) + 1) :
    False := by
  have hx' := mem_union_left T hx
  have hy' := mem_union_right S hy
  have hm := H.submod S T
  have ha := sum_union_inter (s₁ := S) (s₂ := T) (f := g)
  have he := sum_union_inter (s₁ := S) (s₂ := T) (f := err b g)
  have h₁ := H.small_margin hs hS
  have h₂ := H.small_margin ht hT
  have h₃ := (P.upper (S ∩ T)).1
  have h₄ := P.both_le hx' hy'
  have hJ : S ∩ T ≠ univ := by
    intro h
    apply hs.2
    exact eq_univ_of_forall fun z => (mem_inter.mp (show z ∈ S ∩ T by rw [h]; simp)).1
  by_cases hu : S ∪ T = univ
  · have hej : (∑ v ∈ S ∩ T, err b g v) = 1 := by
      rw [hu, P.deficit] at he
      linarith only [he, h₁, h₂, h₃]
    have hj : Proper (S ∩ T) := by
      refine ⟨ne_empty_iff_nonempty.mp fun h => ?_, hJ⟩
      simp [h] at hej
    have hj' := (H.margins P hj).2 hej
    rw [hu, H.full] at hm
    rw [hu] at ha
    have ht' := P.total
    omega
  have hu' : Proper (S ∪ T) := ⟨⟨x, hx'⟩, hu⟩
  obtain ⟨hU, hU'⟩ := H.both_margins P hu' hx' hy'
  by_cases hj : S ∩ T = ∅
  · have heu : (∑ v ∈ S ∪ T, err b g v) = 0 := by
      rw [hj, sum_empty] at he
      linarith only [he, h₁, h₂, h₄]
    have hu₃ := hU' heu
    rw [hj, sum_empty] at ha
    omega
  have hj' := (H.margins P (S := S ∩ T) ⟨ne_empty_iff_nonempty.mp hj, hJ⟩).1
  omega

end Cover

omit [DecidableEq E] in
theorem unusable_witness (H : Cut G b G.capacity 1) (P : Partial G b (rounded b A) x y)
    {z : V} (hz : z ∉ A) (hn : ¬ G.Usable (rounded b (insert z A))) :
    ∃ S : Finset V, Proper S ∧ z ∈ S ∧ G.capacity S = (∑ v ∈ S, rounded b A v) + 1 := by
  unfold Net.Usable at hn
  obtain ⟨S, hs⟩ := not_forall.mp hn
  obtain ⟨hp, hs⟩ := not_imp.mp hs
  rw [sum_extend b S hz] at hs
  have h := (H.margins P hp).1
  by_cases hm : z ∈ S
  · rw [ite_eq_left hm] at hs
    exact ⟨S, hp, hm, by omega⟩
  · rw [ite_eq_right hm] at hs
    omega

omit [DecidableEq E] in
theorem usable_or (H : Cut G b G.capacity 1) (P : Partial G b (rounded b A) x y)
    (hx : x ∉ A) (hy : y ∉ A) :
    G.Usable (rounded b (insert x A)) ∨ G.Usable (rounded b (insert y A)) := by
  by_contra hn
  obtain ⟨hnx, hny⟩ := not_or.mp hn
  obtain ⟨S, hs, hxs, hS⟩ := unusable_witness H P hx hnx
  obtain ⟨T, ht, hyt, hT⟩ := unusable_witness H P hy hny
  exact H.no_pair P hs ht hxs hyt hS hT

omit [DecidableEq E] in
theorem extended_total (P : Partial G b (rounded b A) x y) {z : V} (hz : z ∉ A) :
    (∑ v, rounded b (insert z A) v) = Fintype.card E := by
  simpa [sum_extend b univ hz] using P.total

omit [Fintype V] in
theorem extended_ne (b : V → ℝ) (hx : x ∉ A) (hxy : x ≠ y) :
    rounded b (insert x A) ≠ rounded b (insert y A) := by
  intro he
  have := congrFun he x
  simp [rounded, hx, hxy] at this

omit [DecidableEq E] in
theorem valid_totals (hG : G.Valid b) :
    (∑ v, b v) = Fintype.card E ∧ ∀ v, 0 ≤ b v := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hG.2.1
  obtain ⟨p, hp, _⟩ := (hG.2.2.2.2 e).1
  obtain ⟨hi, ht⟩ := hp
  rw [← ht]
  constructor
  · have he (f : E) : (∑ v, G.share p f v) = 1 := by
      simp [Net.share, sum_add_distrib]
    unfold Net.total
    rw [sum_comm]
    simp [he]
  · intro v
    refine sum_nonneg fun f _ => ?_
    exact add_nonneg (ite_nonneg (hi f).1 le_rfl)
      (ite_nonneg (sub_nonneg.mpr (hi f).2) le_rfl)

end Extensions

namespace Net
open Extensions

variable {G : Net V E} {b : V → ℝ} {k : ℕ} {A B : Finset V} {x y : V}

/-- Theorem 4.4 up to Proposition 4.3, with the two specified roundings.
The only prior results required are the two cut inequalities and the Hall criterion. -/
theorem extensions_rounded
    (hG : G.Valid b)
    (hcap : ∀ S, Proper S → (∑ v ∈ S, b v) + 1 ≤ (G.capacity S : ℝ))
    (hallowed : ∀ p ∈ G.body b, ∀ S, (∑ v ∈ S, b v) ≤ (G.allowed p S : ℝ))
    (hall : ∀ (c : V → ℕ) (p : E → ℝ), (∑ v, c v) = Fintype.card E →
      (G.Realizes c p ↔ ∀ S : Finset V, (∑ v ∈ S, c v) ≤ G.allowed p S))
    (hk : (∑ v, frac b v) = k)
    (hD : terminals b = insert x (insert y (A ∪ B)))
    (hAB : Disjoint A B) (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B) (hxy : x ≠ y)
    (hcard : A.card + 1 = k)
    (ha : (∑ v ∈ A, (1 - frac b v)) ≤ 1)
    (hc : (∑ v ∈ B, frac b v) ≤ 1)
    (hda : (∑ v ∈ A, (1 - frac b v)) = 1 → G.TerminalDisconnected (terminals b) A)
    (hdc : (∑ v ∈ B, frac b v) = 1 → G.TerminalDisconnected (terminals b) B) :
    let c := rounded b (insert x A)
    let d := rounded b (insert y A)
    c ≠ d ∧ (∑ v, c v) = Fintype.card E ∧ (∑ v, d v) = Fintype.card E ∧
    (∀ p ∈ G.body b, G.Realizes c p ∨ G.Realizes d p) ∧
    (G.Usable c ∨ G.Usable d) ∧
    (∑ v, max ((c v : ℝ) - b v) 0) < 2 ∧ (∑ v, max ((d v : ℝ) - b v) 0) < 2 := by
  obtain ⟨hsum, hb⟩ := valid_totals hG
  have hxA : x ∉ A := fun h => hx (mem_union_left _ h)
  have hyA : y ∉ A := fun h => hy (mem_union_left _ h)
  have P := partial_rounded hsum hb hk hcard hD hAB ha hc hda hdc
  have htx := extended_total P hxA
  have hty := extended_total P hyA
  refine ⟨extended_ne b hxA hxy, htx, hty, ?_, usable_or (capacity_cut G hcap) P hxA hyA,
    positive_error hb ha hxA (by simp [hD]), positive_error hb ha hyA (by simp [hD])⟩
  intro p hp
  exact ((allowed_cut G p (hallowed p hp)).cover P hxA hyA).imp
    (hall _ p htx).mpr (hall _ p hty).mpr

/-- The two demands in the order needed for Proposition 4.3. The first is
usable, both have positive error sum less than two, and together they
respect every point of the body. -/
theorem extensions
    (hG : G.Valid b)
    (hcap : ∀ S, Proper S → (∑ v ∈ S, b v) + 1 ≤ (G.capacity S : ℝ))
    (hallowed : ∀ p ∈ G.body b, ∀ S, (∑ v ∈ S, b v) ≤ (G.allowed p S : ℝ))
    (hall : ∀ (c : V → ℕ) (p : E → ℝ), (∑ v, c v) = Fintype.card E →
      (G.Realizes c p ↔ ∀ S : Finset V, (∑ v ∈ S, c v) ≤ G.allowed p S))
    (hk : (∑ v, frac b v) = k)
    (hD : terminals b = insert x (insert y (A ∪ B)))
    (hAB : Disjoint A B) (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B) (hxy : x ≠ y)
    (hcard : A.card + 1 = k)
    (ha : (∑ v ∈ A, (1 - frac b v)) ≤ 1)
    (hc : (∑ v ∈ B, frac b v) ≤ 1)
    (hda : (∑ v ∈ A, (1 - frac b v)) = 1 → G.TerminalDisconnected (terminals b) A)
    (hdc : (∑ v ∈ B, frac b v) = 1 → G.TerminalDisconnected (terminals b) B) :
    ∃ c d : V → ℕ, (∑ v, c v) = Fintype.card E ∧ (∑ v, d v) = Fintype.card E ∧
      (∀ p ∈ G.body b, G.Realizes c p ∨ G.Realizes d p) ∧ G.Usable c ∧
      (∑ v, max ((c v : ℝ) - b v) 0) < 2 ∧ (∑ v, max ((d v : ℝ) - b v) 0) < 2 := by
  obtain ⟨_, htx, hty, hcover, husable, herx, hery⟩ :=
    extensions_rounded hG hcap hallowed hall hk hD hAB hx hy hxy hcard ha hc hda hdc
  rcases husable with hu | hu
  · exact ⟨_, _, htx, hty, hcover, hu, herx, hery⟩
  · exact ⟨_, _, hty, htx, fun p hp => (hcover p hp).symm, hu, hery, herx⟩

end Net

end Networks
