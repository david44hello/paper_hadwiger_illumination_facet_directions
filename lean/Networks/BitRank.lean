-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchDefs
public import Networks.ParityInject
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Two disjoint lists of independent coordinates -/

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

variable {E : Type}

section LinearPacking

variable {W : Type} [AddCommGroup W]

private abbrev familySpan (K : Type) [Field K] [Module K W]
    (v : E → W) (A : Finset E) : Submodule K W :=
  Submodule.span K (v '' (A : Set E))

/-- A pair of disjoint independent sets covering as many labels as possible. -/
private structure OptimalPair (K : Type) [Field K] [Module K W]
    (v : E → W) (A B : Finset E) : Prop where
  disj : Disjoint A B
  left : LinearIndepOn K v (A : Set E)
  right : LinearIndepOn K v (B : Set E)
  bound : ∀ X Y : Finset E, Disjoint X Y →
    LinearIndepOn K v (X : Set E) → LinearIndepOn K v (Y : Set E) →
    X.card + Y.card ≤ A.card + B.card

/-- Starting from an optimal pair, interchange the two sets or replace
the first set while retaining optimality. -/
private inductive PairReach (K : Type) [Field K] [Module K W]
    (v : E → W) (S T : Finset E) : Finset E → Finset E → Prop where
  | initial (h : OptimalPair K v S T) : PairReach K v S T S T
  | flip {A B : Finset E} (p : PairReach K v S T A B) :
      PairReach K v S T B A
  | renew {A B C : Finset E} (p : PairReach K v S T A B)
      (h : OptimalPair K v C B) : PairReach K v S T C B

variable {K : Type} [Field K] [Module K W] {v : E → W}
variable {S T A B R : Finset E}

private theorem familySpan_mono (h : A ⊆ B) :
    familySpan K v A ≤ familySpan K v B :=
  Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr h))

private theorem finrank_familySpan (hi : LinearIndepOn K v (A : Set E)) :
    Module.finrank K (familySpan K v A) = A.card := by
  have hi' : LinearIndependent K (fun e : ↥A => v e.val) := hi
  have he : v '' (A : Set E) = Set.range (fun e : ↥A => v e.val) :=
    Set.image_eq_range v (A : Set E)
  unfold familySpan
  rw [he, finrank_span_eq_card hi', Fintype.card_coe]

/-- Extend an independent set to a basis of the span of a larger set. -/
private theorem extend_independent_finset [Fintype E]
    (hi : LinearIndepOn K v (A : Set E)) (hab : A ⊆ B) :
    ∃ C : Finset E, A ⊆ C ∧ C ⊆ B ∧ LinearIndepOn K v (C : Set E) ∧
      C.card = Module.finrank K (familySpan K v B) := by
  classical
  obtain ⟨s, hsb, has, hspan, hs⟩ :=
    exists_linearIndepOn_extension hi (Finset.coe_subset.mpr hab)
  obtain ⟨C, rfl⟩ : ∃ C : Finset E, (C : Set E) = s :=
    ⟨s.toFinset, Set.coe_toFinset s⟩
  have heq : familySpan K v B = familySpan K v C :=
    le_antisymm (Submodule.span_le.mpr hspan)
      (Submodule.span_mono (Set.image_mono hsb))
  refine ⟨C, Finset.coe_subset.mp has, Finset.coe_subset.mp hsb, hs, ?_⟩
  rw [heq, finrank_familySpan hs]

private theorem exists_optimal_pair [Fintype E] :
    ∃ S T : Finset E, OptimalPair K v S T := by
  classical
  let F := (univ : Finset (Finset E × Finset E)).filter fun p =>
    Disjoint p.1 p.2 ∧ LinearIndepOn K v (p.1 : Set E) ∧
      LinearIndepOn K v (p.2 : Set E)
  have hmem (X Y : Finset E) :
      (X, Y) ∈ F ↔ Disjoint X Y ∧ LinearIndepOn K v (X : Set E) ∧
        LinearIndepOn K v (Y : Set E) := by
    simp only [F, mem_filter, mem_univ, true_and]
  have hn : F.Nonempty := by
    refine ⟨(∅, ∅), (hmem ∅ ∅).mpr ?_⟩
    simp
  obtain ⟨⟨S, T⟩, hm, hmax⟩ :=
    Finset.exists_max_image F (fun p => p.1.card + p.2.card) hn
  obtain ⟨hd, hs, ht⟩ := (hmem S T).mp hm
  refine ⟨S, T, ⟨hd, hs, ht, ?_⟩⟩
  intro X Y hxy hx hy
  exact hmax (X, Y) ((hmem X Y).mpr ⟨hxy, hx, hy⟩)

private theorem reachable_optimal (p : PairReach K v S T A B) :
    OptimalPair K v A B := by
  induction p with
  | initial h => exact h
  | flip _ ih =>
    refine ⟨ih.disj.symm, ih.right, ih.left, ?_⟩
    intro X Y hd hx hy
    have h := ih.bound Y X hd.symm hy hx
    omega
  | renew _ h _ => exact h

private theorem card_inter_of_span [DecidableEq E]
    (hi : LinearIndepOn K v (A : Set E))
    (hle : familySpan K v R ≤ familySpan K v (A ∩ R)) :
    (A ∩ R).card = Module.finrank K (familySpan K v R) := by
  have heq : familySpan K v R = familySpan K v (A ∩ R) :=
    le_antisymm hle (familySpan_mono Finset.inter_subset_right)
  have hi' : LinearIndepOn K v ((A ∩ R : Finset E) : Set E) :=
    hi.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  rw [heq, finrank_familySpan hi']

variable [Fintype E] [DecidableEq E]

private theorem card_partition (hd : Disjoint S T) (hc : Rᶜ ⊆ S ∪ T) :
    S.card + T.card = (S ∩ R).card + (T ∩ R).card + (Rᶜ).card := by
  have hd' : Disjoint (S \ R) (T \ R) :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hd)
  have heq : Rᶜ = (S \ R) ∪ (T \ R) := by
    rw [← Finset.union_sdiff_distrib]
    exact Finset.Subset.antisymm
      (fun _ he => mem_sdiff.mpr ⟨hc he, mem_compl.mp he⟩)
      (fun _ he => mem_compl.mpr (mem_sdiff.mp he).2)
  rw [heq, card_union_of_disjoint hd']
  have hs := Finset.card_inter_add_card_sdiff S R
  have ht := Finset.card_inter_add_card_sdiff T R
  omega

variable [FiniteDimensional K W]

/-- Any independent subset of the complement of the second set can
be included in an optimal replacement for the first set. -/
private theorem optimal_extension (h : OptimalPair K v A B) {U : Finset E}
    (hi : LinearIndepOn K v (U : Set E)) (hu : U ⊆ Bᶜ) :
    ∃ C : Finset E, U ⊆ C ∧ OptimalPair K v C B := by
  obtain ⟨C, huc, hcb, hci, hcard⟩ := extend_independent_finset hi hu
  have ha : A ⊆ Bᶜ := Finset.subset_compl_iff_disjoint_right.mpr h.disj
  have hle : A.card ≤ C.card := by
    rw [← finrank_familySpan h.left, hcard]
    exact Submodule.finrank_mono (familySpan_mono ha)
  refine ⟨C, huc,
    ⟨Finset.subset_compl_iff_disjoint_right.mp hcb, hci, h.right, ?_⟩⟩
  intro X Y hd hx hy
  exact (h.bound X Y hd hx hy).trans (Nat.add_le_add_right hle _)

/-- Every label in `R` outside the second set is spanned by the
first set restricted to `R`, provided all reachable pairs cover `Rᶜ`. -/
private theorem mem_reachable_span
    (hcov : ∀ ⦃X Y : Finset E⦄, PairReach K v S T X Y → Rᶜ ⊆ X ∪ Y)
    (p : PairReach K v S T A B) {x : E} (hx : x ∈ R) (hn : x ∉ B) :
    v x ∈ familySpan K v (A ∩ R) := by
  have h := reachable_optimal p
  have hi : LinearIndepOn K v ((A ∩ R : Finset E) : Set E) :=
    h.left.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
  refine (hi.mem_span_iff (a := x)).mpr ?_
  intro hins
  rw [← Finset.coe_insert] at hins
  have hsub : insert x (A ∩ R) ⊆ Bᶜ :=
    Finset.insert_subset (mem_compl.mpr hn)
      (Finset.Subset.trans Finset.inter_subset_left
        (Finset.subset_compl_iff_disjoint_right.mpr h.disj))
  obtain ⟨C, hC, hc⟩ := optimal_extension h hins hsub
  have hac : A ⊆ C := by
    intro y hy
    by_cases hyr : y ∈ R
    · exact hC (Finset.mem_insert_of_mem (mem_inter.mpr ⟨hy, hyr⟩))
    · have hy' := hcov (PairReach.renew p hc) (mem_compl.mpr hyr)
      exact (mem_union.mp hy').resolve_right (Finset.disjoint_left.mp h.disj hy)
  have hle := h.bound C B hc.disj hc.left hc.right
  have heq := Finset.eq_of_subset_of_card_le hac (Nat.le_of_add_le_add_right hle)
  change x ∈ A ∩ R
  refine mem_inter.mpr ⟨?_, hx⟩
  rw [heq]
  exact hC (mem_insert_self _ _)

/-- The common part of the two restricted spans cannot grow along
a sequence of replacements and interchanges. -/
private theorem reachable_span_le
    (hcov : ∀ ⦃X Y : Finset E⦄, PairReach K v S T X Y → Rᶜ ⊆ X ∪ Y)
    (p : PairReach K v S T A B) :
    familySpan K v (A ∩ R) ⊓ familySpan K v (B ∩ R) ≤
      familySpan K v (S ∩ R) ⊓ familySpan K v (T ∩ R) := by
  induction p with
  | initial _ => exact le_rfl
  | flip _ ih =>
    rw [inf_comm]
    exact ih
  | @renew A B C p h ih =>
    have hle : familySpan K v (C ∩ R) ≤ familySpan K v (A ∩ R) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      change x ∈ C ∩ R at hx
      obtain ⟨hc, hr⟩ := mem_inter.mp hx
      exact mem_reachable_span hcov p hr (Finset.disjoint_left.mp h.disj hc)
    exact le_trans (inf_le_inf hle le_rfl) ih

/-- Take `R` to consist of labels uncovered by some reachable pair. -/
private theorem exists_tight_set (h : OptimalPair K v S T) :
    ∃ R : Finset E, Rᶜ ⊆ S ∪ T ∧
      familySpan K v R ≤
        familySpan K v (S ∩ R) ⊓ familySpan K v (T ∩ R) := by
  classical
  let R := univ.filter fun x : E =>
    ∃ X Y : Finset E, PairReach K v S T X Y ∧ x ∉ X ∧ x ∉ Y
  have hR (x : E) : x ∈ R ↔
      ∃ X Y : Finset E, PairReach K v S T X Y ∧ x ∉ X ∧ x ∉ Y := by
    simp only [R, mem_filter, mem_univ, true_and]
  have hcov : ∀ ⦃X Y : Finset E⦄, PairReach K v S T X Y → Rᶜ ⊆ X ∪ Y := by
    intro X Y p x hx
    by_contra hn
    exact (mem_compl.mp hx)
      ((hR x).mpr ⟨X, Y, p, Finset.notMem_union.mp hn⟩)
  refine ⟨R, hcov (PairReach.initial h), ?_⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨A, B, p, ha, hb⟩ := (hR x).mp hx
  exact reachable_span_le hcov p (Submodule.mem_inf.mpr
    ⟨mem_reachable_span hcov p hx hb,
      mem_reachable_span hcov (PairReach.flip p) hx ha⟩)

variable (K v) in
/-- The two-copy linear matroid min-max theorem. -/
theorem exists_disjoint_linearIndependent_minmax :
    ∃ A B R : Finset E, Disjoint A B ∧
      LinearIndependent K (fun e : ↥A => v e.val) ∧
      LinearIndependent K (fun e : ↥B => v e.val) ∧
      A.card + B.card =
        2 * Module.finrank K (Submodule.span K (v '' (R : Set E))) +
          (Rᶜ).card := by
  obtain ⟨S, T, h⟩ := exists_optimal_pair (K := K) (v := v)
  obtain ⟨R, hc, hs⟩ := exists_tight_set h
  have ha : (S ∩ R).card = Module.finrank K (familySpan K v R) :=
    card_inter_of_span h.left (le_trans hs inf_le_left)
  have hb : (T ∩ R).card = Module.finrank K (familySpan K v R) :=
    card_inter_of_span h.right (le_trans hs inf_le_right)
  refine ⟨S, T, R, h.disj, h.left.linearIndependent, h.right.linearIndependent, ?_⟩
  change S.card + T.card = 2 * Module.finrank K (familySpan K v R) + (Rᶜ).card
  rw [card_partition h.disj hc, ha, hb, two_mul]

end LinearPacking

namespace Net

variable {I : Type}

private def listForm (D : (I → F₂) →ₗ[F₂] (E → F₂)) (e : E) :
    Module.Dual F₂ (I → F₂) :=
  (LinearMap.proj e : (E → F₂) →ₗ[F₂] F₂).comp D

variable (D : (I → F₂) →ₗ[F₂] (E → F₂))

/-- The vectors annihilated by the selected coordinate forms are
exactly the kernel of the corresponding restriction. -/
private theorem listForm_coannihilator (R : Finset E) :
    (familySpan F₂ (listForm D) R).dualCoannihilator =
      LinearMap.ker ((Coord R).comp D) := by
  unfold familySpan
  rw [SetLike.ext'_iff, Submodule.coe_dualCoannihilator_span]
  refine Set.ext fun x => ?_
  change (∀ f ∈ listForm D '' (R : Set E), f x = 0) ↔
    x ∈ LinearMap.ker ((Coord R).comp D)
  rw [LinearMap.mem_ker]
  constructor
  · intro hx
    funext e
    exact hx (listForm D e.val) ⟨e.val, e.property, rfl⟩
  · rintro hx f ⟨e, he, rfl⟩
    exact congrFun hx (⟨e, he⟩ : ↥R)

variable [Fintype I]

private theorem listForm_rank_nullity (R : Finset E) :
    Module.finrank F₂ (familySpan F₂ (listForm D) R) +
      Module.finrank F₂ (LinearMap.ker ((Coord R).comp D)) = Fintype.card I := by
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (familySpan F₂ (listForm D) R)
  rw [listForm_coannihilator D R, Module.finrank_pi] at h
  exact h

private theorem listForm_rank_univ [Fintype E] (hD : Function.Injective D) :
    Module.finrank F₂ (familySpan F₂ (listForm D) univ) = Fintype.card I := by
  have hi : Function.Injective ((Coord (univ : Finset E)).comp D) := by
    intro x y h
    apply hD
    funext e
    exact congrFun h (⟨e, mem_univ e⟩ : ↥(univ : Finset E))
  have h := listForm_rank_nullity D (univ : Finset E)
  rw [LinearMap.ker_eq_bot.mpr hi, finrank_bot, add_zero] at h
  exact h

/-- Independence of the selected forms makes every assignment of
values on their labels attainable. -/
private theorem coord_surjective_of_independent {R : Finset E}
    (hi : LinearIndepOn F₂ (listForm D) (R : Set E)) :
    Function.Surjective ((Coord R).comp D) := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have h₁ := ((Coord R).comp D).finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₁
  have h₂ := listForm_rank_nullity D R
  rw [finrank_familySpan hi] at h₂
  rw [Module.finrank_pi, Fintype.card_coe]
  exact Nat.add_right_cancel (h₁.trans h₂.symm)

private theorem coord_bijective_of_independent {R : Finset E}
    (hi : LinearIndepOn F₂ (listForm D) (R : Set E))
    (hc : R.card = Fintype.card I) :
    Function.Bijective ((Coord R).comp D) := by
  have hs := coord_surjective_of_independent D hi
  have hd : Module.finrank F₂ (I → F₂) = Module.finrank F₂ (↥R → F₂) := by
    simp only [Module.finrank_pi, Fintype.card_coe, hc]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

private theorem card_after_extension [DecidableEq E] {A B T : Finset E}
    (hd : Disjoint A B) (ha : A ⊆ T) :
    A.card + B.card ≤ (B \ T).card + T.card := by
  rw [← Finset.card_union_of_disjoint hd, Finset.card_sdiff_add_card,
    Finset.union_comm B T]
  exact Finset.card_le_card (Finset.union_subset_union ha (Finset.Subset.refl B))

private theorem twoLists_rank_bound {k r n s L : ℕ}
    (hr : r + n = k) (hn : 3 * n ≤ 2 * s + L) :
    3 * k ≤ 2 * (2 * r + s) + L := by
  omega

/-- Lemma 8.1. The nullity bounds give a full list of free coordinates
and a disjoint second list of at least `(k - L) / 2` independent bits. -/
theorem exists_twoLists [Fintype E] [DecidableEq E] [DecidableEq I]
    (hD : Function.Injective D) (L : ℕ)
    (hker : ∀ R : Finset E,
      3 * Module.finrank F₂ (LinearMap.ker ((Coord R).comp D)) ≤
        2 * (Rᶜ).card + L) :
    ∃ l : ℕ, Fintype.card I ≤ 2 * l + L ∧ TwoLists D l := by
  obtain ⟨A, B, R, hd, hA, hB, heq⟩ :=
    exists_disjoint_linearIndependent_minmax F₂ (listForm D)
  change LinearIndepOn F₂ (listForm D) (A : Set E) at hA
  change LinearIndepOn F₂ (listForm D) (B : Set E) at hB
  have htotal : 3 * Fintype.card I ≤ 2 * (A.card + B.card) + L := by
    rw [heq]
    exact twoLists_rank_bound (listForm_rank_nullity D R) (hker R)
  obtain ⟨T, hat, _, hiT, hcard⟩ :=
    extend_independent_finset hA (Finset.subset_univ A)
  have ht : T.card = Fintype.card I :=
    hcard.trans (listForm_rank_univ D hD)
  have hiB : LinearIndepOn F₂ (listForm D) ((B \ T : Finset E) : Set E) :=
    hB.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  refine ⟨(B \ T).card, ?_, ?_⟩
  · have hkeep := card_after_extension hd hat
    omega
  · exact ⟨T, B \ T, Finset.disjoint_sdiff, ht, rfl,
      coord_bijective_of_independent D hiT ht,
      coord_surjective_of_independent D hiB⟩

end Net
end Networks
