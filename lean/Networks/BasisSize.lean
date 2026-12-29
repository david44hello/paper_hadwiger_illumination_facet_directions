-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.BasisStatement
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Theorem 6.2. Spanning by boundaries through a vertex and the basis size bound -/

@[expose] public section
noncomputable section
open Finset
namespace Networks

variable {V : Type} [DecidableEq V]

/-- Every valid coordinate survives exactly two deletions from a set of size `k + 1`.
All other coordinates vanish on every summand. -/
theorem sum_boundary_erase_eq_zero {k : ℕ} {S : Finset V} (hS : S.card = k + 1) :
    (∑ x ∈ S, boundary k (S.erase x)) = 0 := by
  funext J
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hJ : J.card + 1 = k ∧ J ⊆ S
  · have htwo : (S \ J).card = 2 := by
      rw [card_sdiff_of_subset hJ.2, hS, ← hJ.1]
      omega
    calc
      _ = ∑ _x ∈ S \ J, (1 : ZMod 2) := by
        rw [sdiff_eq_filter, Finset.sum_filter]
        apply sum_congr rfl
        intro x _
        simp [boundary, subset_erase, hJ.1, hJ.2]
      _ = 0 := by rw [sum_const, htwo, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  · apply sum_eq_zero
    intro x _
    unfold boundary
    exact ite_eq_right fun h => hJ ⟨h.1, h.2.trans (erase_subset _ _)⟩

namespace Net

/-- For a set missing `a`, adjoin `a` and solve the deletion identity for that set. -/
theorem spansBoundaries_through (k : ℕ) {A : Finset V} {a : V} (ha : a ∈ A) :
    SpansBoundaries k ((A.powersetCard k).filter (a ∈ ·)) (A.powersetCard k) := by
  have through (B : Finset V) (hB : B ∈ A.powersetCard k) (haB : a ∈ B) :
      boundary k B ∈ Submodule.span (ZMod 2)
        ((boundary k) '' (((A.powersetCard k).filter (a ∈ ·)) : Set (Finset V))) :=
    Submodule.subset_span ⟨B, mem_filter.mpr ⟨hB, haB⟩, rfl⟩
  intro B hB
  by_cases haB : a ∈ B
  · exact through B hB haB
  obtain ⟨hBA, hcard⟩ := mem_powersetCard.mp hB
  have hsize : (insert a B).card = k + 1 := by rw [card_insert_of_notMem haB, hcard]
  have hsum := sum_boundary_erase_eq_zero hsize
  rw [sum_insert haB, erase_insert haB] at hsum
  rw [eq_neg_of_add_eq_zero_left hsum]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro x hx
  apply through
  · refine mem_powersetCard.mpr ⟨(erase_subset _ _).trans (insert_subset ha hBA), ?_⟩
    rw [card_erase_of_mem (mem_insert_of_mem hx), hsize, Nat.add_sub_cancel]
  · exact mem_erase.mpr ⟨fun h => haB (h.symm ▸ hx), mem_insert_self _ _⟩

/-- An independent family has at most as many members as any family spanning it. -/
theorem SpansBoundaries.card_le_of_linearIndependent {k : ℕ} {R F : Finset (Finset V)}
    (hspan : SpansBoundaries k R F)
    (hind : LinearIndependent (ZMod 2) (fun B : ↥F => boundary k B.val)) :
    F.card ≤ R.card := by
  classical
  have hle : Submodule.span (ZMod 2) (Set.range fun B : ↥F => boundary k B.val) ≤
      Submodule.span (ZMod 2) (↑(R.image (boundary k)) : Set (Finset V → ZMod 2)) := by
    rw [coe_image]
    apply Submodule.span_le.mpr
    rintro _ ⟨B, rfl⟩
    exact hspan B.val B.property
  calc
    F.card = Fintype.card ↥F := (Fintype.card_coe _).symm
    _ = _ := (finrank_span_eq_card hind).symm
    _ ≤ _ := Submodule.finrank_mono hle
    _ ≤ (R.image (boundary k)).card := finrank_span_finset_le_card _
    _ ≤ R.card := card_image_le

/-- The size bound only requires independence, with no spanning hypothesis on `F`. -/
theorem card_le_choose_of_boundary_linearIndependent {k : ℕ} (hk : 1 ≤ k)
    {A : Finset V} (hA : A.Nonempty) {F : Finset (Finset V)}
    (hF : ∀ B ∈ F, B ⊆ A ∧ B.card = k)
    (hind : LinearIndependent (ZMod 2) (fun B : ↥F => boundary k B.val)) :
    F.card ≤ Nat.choose (A.card - 1) (k - 1) := by
  obtain ⟨a, ha⟩ := hA
  have hspan : SpansBoundaries k ((A.powersetCard k).filter (a ∈ ·)) F :=
    fun B hB => spansBoundaries_through k ha B (mem_powersetCard.mpr (hF B hB))
  refine (hspan.card_le_of_linearIndependent hind).trans_eq ?_
  simpa only [singleton_subset_iff, card_singleton] using
    card_filter_powersetCard_subset {a} A k (singleton_subset_iff.mpr ha) (by simpa using hk)

/-- Choose indices in the original family, even if different sets have the same boundary. -/
theorem exists_boundaryBasis (k : ℕ) (F : Finset (Finset V)) :
    ∃ D, BoundaryBasis k D F := by
  obtain ⟨S, hSF, _, hspan, hind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) (boundary (V := V) k))
    (Set.empty_subset (F : Set (Finset V)))
  have hfin := F.finite_toSet.subset hSF
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact coe_subset.mp (by rw [hfin.coe_toFinset]; exact hSF)
  · change LinearIndepOn (ZMod 2) (boundary k) (hfin.toFinset : Set (Finset V))
    rwa [hfin.coe_toFinset]
  · intro B hB
    rw [hfin.coe_toFinset]
    exact hspan ⟨B, hB, rfl⟩

/-- The binomial bound holds for every choice of basis from the given family. -/
theorem BoundaryBasis.card_le_choose {k : ℕ} {D F : Finset (Finset V)}
    (hD : BoundaryBasis k D F) (hk : 1 ≤ k) {A : Finset V} (hA : A.Nonempty)
    (hF : ∀ B ∈ F, B ⊆ A ∧ B.card = k) :
    D.card ≤ Nat.choose (A.card - 1) (k - 1) :=
  card_le_choose_of_boundary_linearIndependent hk hA (fun B hB => hF B (hD.1 hB)) hD.2.1

theorem exists_boundaryBasis_card_le {k : ℕ} (hk : 1 ≤ k)
    {A : Finset V} (hA : A.Nonempty) {F : Finset (Finset V)}
    (hF : ∀ B ∈ F, B ⊆ A ∧ B.card = k) :
    ∃ D, BoundaryBasis k D F ∧ D.card ≤ Nat.choose (A.card - 1) (k - 1) := by
  obtain ⟨D, hD⟩ := exists_boundaryBasis k F
  exact ⟨D, hD, hD.card_le_choose hk hA hF⟩

/-- The linear algebra conclusion of Theorem 6.2 with the span and independence explicit. -/
theorem exists_linearIndependent_boundary_card_le {k : ℕ} (hk : 1 ≤ k)
    {A : Finset V} (hA : A.Nonempty) {F : Finset (Finset V)}
    (hF : ∀ B ∈ F, B ⊆ A ∧ B.card = k) :
    ∃ D ⊆ F, LinearIndependent (ZMod 2) (fun i : ↥D => boundary k (i : Finset V)) ∧
      (∀ B ∈ F, boundary k B ∈ Submodule.span (ZMod 2) ((boundary k) '' (D : Set (Finset V)))) ∧
      D.card ≤ Nat.choose (A.card - 1) (k - 1) := by
  obtain ⟨D, ⟨hDF, hind, hspan⟩, hcard⟩ := exists_boundaryBasis_card_le hk hA hF
  exact ⟨D, hDF, hind, hspan, hcard⟩

/-- Directly applicable to the size clause of `BasisClaim`. A nonempty basis
already witnesses that `A` contains a set of positive size. -/
theorem BoundaryBasis.card_le_choose_options {E : Type} [Fintype V] [Fintype E]
    {G : Net V E} {b : V → ℝ} {k : ℕ} {A : Finset V} {D : Finset (Finset V)}
    (hD : BoundaryBasis k D (G.options b k A)) (hk : 1 ≤ k) :
    D.card ≤ Nat.choose (A.card - 1) (k - 1) := by
  have hF : ∀ B ∈ G.options b k A, B ⊆ A ∧ B.card = k := by
    classical
    intro B hB
    unfold options at hB
    exact mem_powersetCard.mp (mem_filter.mp hB).1
  rcases D.eq_empty_or_nonempty with h | ⟨B, hB⟩
  · simp [h]
  obtain ⟨hBA, hBk⟩ := hF B (hD.1 hB)
  have hpos : 0 < B.card := by rw [hBk]; exact hk
  exact hD.card_le_choose hk (card_pos.mp (hpos.trans_le (card_le_card hBA))) hF

end Net
end Networks
