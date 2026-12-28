-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.CubeSections
import Mathlib.Tactic.Linarith

/-!
# Section 3: Blocks with a Common Value (Theorem 1.2)
-/

@[expose] public section

namespace SlabsIllumination

private def blockSet {m g : ℕ} (block : Fin m → Fin g) (j : Fin g) : Finset (Fin m) :=
  Finset.univ.filter (fun i => block i = j)

private lemma blockSet_nonempty {m g : ℕ} {block : Fin m → Fin g}
    (hblock : Function.Surjective block) (j : Fin g) :
    (blockSet block j).Nonempty := by
  obtain ⟨i, hi⟩ := hblock j
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma blockSum_eq {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    (j : Fin g) (x : Fin m → ℝ) :
    blockSum block a b j x = b j + ∑ i ∈ blockSet block j, a i * x i :=
  rfl

private lemma mul_div_self_cancel {x y : ℝ} (hx : x ≠ 0) : x * (y / x) = y := by
  calc
    x * (y / x) = y * (x / x) := by ring
    _ = y := by rw [div_self hx, mul_one]

private lemma mul_div_left_cancel {x y : ℝ} (hx : x ≠ 0) : (x * y) / x = y := by
  calc
    (x * y) / x = y * (x / x) := by ring
    _ = y := by rw [div_self hx, mul_one]

private lemma mul_div_two_self_cancel {x y : ℝ} (hx : x ≠ 0) :
    x * (y / (2 * x)) = y / 2 := by
  calc
    x * (y / (2 * x)) = (y / 2) * (x / x) := by ring
    _ = y / 2 := by rw [div_self hx, mul_one]

private lemma blockWeight_pos {m g : ℕ} {block : Fin m → Fin g}
    (hblock : Function.Surjective block) {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (j : Fin g) :
    0 < ∑ i ∈ blockSet block j, a i := by
  obtain ⟨i₀, hi₀⟩ := blockSet_nonempty hblock j
  exact lt_of_lt_of_le (ha i₀)
    (Finset.single_le_sum (fun i _ => le_of_lt (ha i)) hi₀)

private lemma continuous_blockSum {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ)
    (b : Fin g → ℝ) (j : Fin g) :
    Continuous (blockSum block a b j) := by
  unfold blockSum
  suffices h : ∀ s : Finset (Fin m), Continuous (fun x : Fin m → ℝ => ∑ i ∈ s, a i * x i) from
    continuous_const.add (h _)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous (fun _ : Fin m → ℝ => (0 : ℝ)))
  | @insert k s hk ih =>
    have heq : (fun x : Fin m → ℝ => ∑ i ∈ insert k s, a i * x i) =
        fun x => a k * x k + ∑ i ∈ s, a i * x i := by
      funext x
      exact Finset.sum_insert hk
    rw [heq]
    exact (continuous_const.mul (continuous_apply k)).add ih

private lemma exists_interior_point
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b)) :
    ∃ x₀ ∈ commonValueSection block a b, ∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hgm : g ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective block hblock
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have h2m_ne : (2 * (m : ℝ)) ≠ 0 := ne_of_gt h2m_pos
  let x0 : Fin m → (Fin m → ℝ) := fun k => Classical.choose (hEnd k).1
  have hx0 : ∀ k, x0 k ∈ commonValueSection block a b ∧ x0 k k = 0 :=
    fun k => Classical.choose_spec (hEnd k).1
  let x1 : Fin m → (Fin m → ℝ) := fun k => Classical.choose (hEnd k).2
  have hx1 : ∀ k, x1 k ∈ commonValueSection block a b ∧ x1 k k = 1 :=
    fun k => Classical.choose_spec (hEnd k).2
  let xAvg : Fin m → ℝ := fun i => (∑ k : Fin m, (x0 k i + x1 k i)) / (2 * (m : ℝ))
  have hIoo : ∀ i, xAvg i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    constructor
    · refine div_pos ?_ h2m_pos
      have hge : x0 i i + x1 i i ≤ ∑ k : Fin m, (x0 k i + x1 k i) :=
        Finset.single_le_sum
          (fun k _ => add_nonneg ((hx0 k).1.1 i).1 ((hx1 k).1.1 i).1)
          (Finset.mem_univ i)
      rw [(hx0 i).2, (hx1 i).2] at hge
      linarith
    · rw [div_lt_one h2m_pos]
      have hge : 2 - (x0 i i + x1 i i) ≤ ∑ k : Fin m, (2 - (x0 k i + x1 k i)) :=
        Finset.single_le_sum (f := fun k => 2 - (x0 k i + x1 k i))
          (fun k _ => by
            have h0 := ((hx0 k).1.1 i).2
            have h1 := ((hx1 k).1.1 i).2
            linarith)
          (Finset.mem_univ i)
      rw [(hx0 i).2, (hx1 i).2, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hge
      linarith
  have hbs : ∀ j : Fin g,
      blockSum block a b j xAvg =
        (∑ k : Fin m, (blockSum block a b j (x0 k) + blockSum block a b j (x1 k))) /
          (2 * (m : ℝ)) := by
    intro j
    have hsum_eq :
        ∑ k : Fin m, (blockSum block a b j (x0 k) + blockSum block a b j (x1 k)) =
          (2 * (m : ℝ)) * b j + ∑ i ∈ blockSet block j, a i * ∑ k : Fin m, (x0 k i + x1 k i) := by
      calc
        ∑ k : Fin m, (blockSum block a b j (x0 k) + blockSum block a b j (x1 k))
            = ∑ k : Fin m, ((2 * b j) + ∑ i ∈ blockSet block j, a i * (x0 k i + x1 k i)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [blockSum, blockSet, mul_add, Finset.sum_add_distrib]
              ring
        _ = (∑ _k : Fin m, (2 * b j)) +
              ∑ k : Fin m, ∑ i ∈ blockSet block j, a i * (x0 k i + x1 k i) :=
              Finset.sum_add_distrib
        _ = (2 * (m : ℝ)) * b j +
              ∑ i ∈ blockSet block j, ∑ k : Fin m, a i * (x0 k i + x1 k i) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Finset.sum_comm]
              ring
        _ = (2 * (m : ℝ)) * b j +
              ∑ i ∈ blockSet block j, a i * ∑ k : Fin m, (x0 k i + x1 k i) := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
    rw [hsum_eq, add_div, mul_div_left_cancel h2m_ne]
    simp only [blockSum_eq, xAvg]
    congr 1
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
    ring
  refine ⟨xAvg, ⟨fun i => ⟨le_of_lt (hIoo i).1, le_of_lt (hIoo i).2⟩, ?_⟩, hIoo⟩
  intro j₁ j₂
  rw [hbs j₁, hbs j₂]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hx0 k).1.2 j₁ j₂, (hx1 k).1.2 j₁ j₂]

private def blockDiffMap {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (a : Fin m → ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin (g - 1) → ℝ) where
  toFun v k :=
    (∑ i ∈ blockSet block ⟨k.1 + 1, by have := k.isLt; omega⟩, a i * v i) -
      (∑ i ∈ blockSet block ⟨0, hg⟩, a i * v i)
  map_add' v w := by
    ext k
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    ext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

private lemma blockDiffMap_surjective
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    Function.Surjective (blockDiffMap hg block a) := by
  intro y
  let rep : Fin g → Fin m := fun j => Classical.choose (hblock j)
  have hrep : ∀ j, block (rep j) = j := fun j => Classical.choose_spec (hblock j)
  refine ⟨fun i =>
    if h : 0 < (block i).1 ∧ i = rep (block i) then
      y ⟨(block i).1 - 1, by have := (block i).isLt; omega⟩ / a i
    else 0, ?_⟩
  ext k
  simp only [blockDiffMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum1 :
      ∑ i ∈ blockSet block ⟨k.1 + 1, by have := k.isLt; omega⟩,
        a i * (if h : 0 < (block i).1 ∧ i = rep (block i) then
          y ⟨(block i).1 - 1, by have := (block i).isLt; omega⟩ / a i
        else 0) = y k := by
    let jk : Fin g := ⟨k.1 + 1, by have := k.isLt; omega⟩
    have hmem : rep jk ∈ blockSet block jk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep jk⟩
    rw [Finset.sum_eq_single (rep jk)]
    · have hcond : 0 < (block (rep jk)).1 ∧ rep jk = rep (block (rep jk)) := by
        rw [hrep jk]
        exact ⟨Nat.succ_pos k.1, rfl⟩
      rw [dif_pos hcond]
      have hidx :
          (⟨(block (rep jk)).1 - 1, by have := (block (rep jk)).isLt; omega⟩ : Fin (g - 1)) = k := by
        apply Fin.ext
        simp [hrep jk, jk]
      rw [hidx, mul_div_self_cancel (ne_of_gt (ha _))]
    · intro i hi hne
      have hbi : block i = jk := (Finset.mem_filter.mp hi).2
      have hnot : ¬ (0 < (block i).1 ∧ i = rep (block i)) := by
        rintro ⟨_, heq⟩
        rw [hbi] at heq
        exact hne heq
      rw [dif_neg hnot, mul_zero]
    · intro hnot
      exact False.elim (hnot hmem)
  have hsum0 :
      ∑ i ∈ blockSet block ⟨0, hg⟩,
        a i * (if h : 0 < (block i).1 ∧ i = rep (block i) then
          y ⟨(block i).1 - 1, by have := (block i).isLt; omega⟩ / a i
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hbi : block i = ⟨0, hg⟩ := (Finset.mem_filter.mp hi).2
    have hnot : ¬ (0 < (block i).1 ∧ i = rep (block i)) := by
      rintro ⟨hpos, _⟩
      rw [hbi] at hpos
      exact Nat.lt_irrefl 0 hpos
    rw [dif_neg hnot, mul_zero]
  rw [hsum1, hsum0, sub_zero]

private def commonValueAffine {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g)
    (a : Fin m → ℝ) (x₀ : Fin m → ℝ) : AffineSubspace ℝ (Fin m → ℝ) :=
  AffineSubspace.mk' x₀ (LinearMap.ker (blockDiffMap hg block a))

private lemma mem_commonValueAffine_iff
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    {x₀ : Fin m → ℝ} (hx₀ : ∀ j₁ j₂, blockSum block a b j₁ x₀ = blockSum block a b j₂ x₀)
    (x : Fin m → ℝ) :
    x ∈ commonValueAffine hg block a x₀ ↔
      ∀ j₁ j₂, blockSum block a b j₁ x = blockSum block a b j₂ x := by
  simp only [commonValueAffine, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    map_sub, sub_eq_zero]
  constructor
  · intro h
    have h0 : ∀ j : Fin g, blockSum block a b j x = blockSum block a b ⟨0, hg⟩ x := by
      intro j
      by_cases hj : j.1 = 0
      · have : j = ⟨0, hg⟩ := Fin.ext hj
        rw [this]
      · let k : Fin (g - 1) := ⟨j.1 - 1, by have := j.isLt; omega⟩
        have hk := congrFun h k
        simp only [blockDiffMap, LinearMap.coe_mk, AddHom.coe_mk] at hk
        have hjk : (⟨k.1 + 1, by have := k.isLt; omega⟩ : Fin g) = j := by
          apply Fin.ext
          simp only [k]
          omega
        rw [hjk] at hk
        have hx0j := hx₀ j ⟨0, hg⟩
        simp only [blockSum_eq] at hx0j ⊢
        linarith
    intro j₁ j₂
    rw [h0 j₁, h0 j₂]
  · intro hx
    ext k
    simp only [blockDiffMap, LinearMap.coe_mk, AddHom.coe_mk]
    let jk : Fin g := ⟨k.1 + 1, by have := k.isLt; omega⟩
    have hxj := hx jk ⟨0, hg⟩
    have hx0j := hx₀ jk ⟨0, hg⟩
    simp only [blockSum_eq] at hxj hx0j
    linarith

private lemma commonValueSection_eq_inter
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    {x₀ : Fin m → ℝ} (hx₀ : ∀ j₁ j₂, blockSum block a b j₁ x₀ = blockSum block a b j₂ x₀) :
    commonValueSection block a b =
      unitCube m ∩ (commonValueAffine hg block a x₀ : Set (Fin m → ℝ)) := by
  ext x
  simp only [commonValueSection, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe,
    mem_commonValueAffine_iff hg block a b hx₀]

private lemma isConvexBody_and_affineDim
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b)) :
    IsConvexBody (commonValueSection block a b) ∧
      affineDim (commonValueSection block a b) = m - g + 1 := by
  obtain ⟨x₀, hx₀_mem, hx₀_open⟩ := exists_interior_point hg block hblock a b hEnd
  let A := commonValueAffine hg block a x₀
  have hK_eq : commonValueSection block a b = unitCube m ∩ (A : Set (Fin m → ℝ)) :=
    commonValueSection_eq_inter hg block a b hx₀_mem.2
  have hopen : ∃ x ∈ A, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨x₀, (mem_commonValueAffine_iff hg block a b hx₀_mem.2 x₀).mpr hx₀_mem.2, hx₀_open⟩
  have hA_closed : IsClosed (A : Set (Fin m → ℝ)) := by
    have hset : (A : Set (Fin m → ℝ)) =
        ⋂ (j₁ : Fin g), ⋂ (j₂ : Fin g), {x | blockSum block a b j₁ x = blockSum block a b j₂ x} := by
      ext x
      simp only [A, SetLike.mem_coe, Set.mem_iInter, Set.mem_setOf_eq,
        mem_commonValueAffine_iff hg block a b hx₀_mem.2]
    rw [hset]
    exact isClosed_iInter fun j₁ => isClosed_iInter fun j₂ =>
      isClosed_eq (continuous_blockSum block a b j₁) (continuous_blockSum block a b j₂)
  have hA_conv : Convex ℝ (A : Set (Fin m → ℝ)) := by
    intro x hx y hy c d _ _ hcd
    rw [SetLike.mem_coe, mem_commonValueAffine_iff hg block a b hx₀_mem.2] at hx hy ⊢
    intro j₁ j₂
    have hcomb : ∀ j : Fin g,
        blockSum block a b j (c • x + d • y) =
          c * blockSum block a b j x + d * blockSum block a b j y := by
      intro j
      simp only [blockSum_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsum :
          ∑ i ∈ blockSet block j, a i * (c * x i + d * y i) =
            c * (∑ i ∈ blockSet block j, a i * x i) + d * (∑ i ∈ blockSet block j, a i * y i) := by
        calc
          ∑ i ∈ blockSet block j, a i * (c * x i + d * y i)
              = ∑ i ∈ blockSet block j, (c * (a i * x i) + d * (a i * y i)) :=
                Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i ∈ blockSet block j, c * (a i * x i)) +
                (∑ i ∈ blockSet block j, d * (a i * y i)) := Finset.sum_add_distrib
          _ = c * (∑ i ∈ blockSet block j, a i * x i) +
                d * (∑ i ∈ blockSet block j, a i * y i) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum]
      calc
        b j + (c * (∑ i ∈ blockSet block j, a i * x i) +
              d * (∑ i ∈ blockSet block j, a i * y i))
            = (c + d) * b j + c * (∑ i ∈ blockSet block j, a i * x i) +
                d * (∑ i ∈ blockSet block j, a i * y i) := by rw [hcd, one_mul]; ring
        _ = c * (b j + ∑ i ∈ blockSet block j, a i * x i) +
              d * (b j + ∑ i ∈ blockSet block j, a i * y i) := by ring
    rw [hcomb j₁, hcomb j₂, hx j₁ j₂, hy j₁ j₂]
  have hbody : IsConvexBody (commonValueSection block a b) := by
    refine ⟨?_, ?_, ⟨x₀, hx₀_mem⟩⟩
    · rw [hK_eq]
      exact (isConvexBody_unitCube m).1.inter hA_conv
    · rw [hK_eq]
      exact (isConvexBody_unitCube m).2.1.inter_right hA_closed
  have hspan : affineSpan ℝ (commonValueSection block a b) = A := by
    rw [hK_eq]
    exact affineSpan_cubeSection A hopen
  have hvspan :
      vectorSpan ℝ (commonValueSection block a b) = LinearMap.ker (blockDiffMap hg block a) := by
    rw [← direction_affineSpan, hspan]
    simp only [A, commonValueAffine, AffineSubspace.direction_mk']
  have hgm : g ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective block hblock
  have hrange : LinearMap.range (blockDiffMap hg block a) = ⊤ :=
    LinearMap.range_eq_top.mpr (blockDiffMap_surjective hg block hblock a ha)
  have hrn := LinearMap.finrank_range_add_finrank_ker (blockDiffMap hg block a)
  rw [hrange, LinearEquiv.finrank_eq (Submodule.topEquiv (R := ℝ) (M := Fin (g - 1) → ℝ)),
      Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  have hdim : affineDim (commonValueSection block a b) = m - g + 1 := by
    rw [affineDim, hvspan]
    omega
  exact ⟨hbody, hdim⟩

private def MatchesBoundary {m : ℕ} (x : Fin m → ℝ) (v : Fin m → Bool) : Prop :=
  ∀ i, (x i = 0 → v i = false) ∧ (x i = 1 → v i = true)

private def zeroWeight {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ)
    (v : Fin m → Bool) (j : Fin g) : ℝ :=
  ∑ i ∈ (blockSet block j).filter (fun i => v i = false), a i

private def oneWeight {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ)
    (v : Fin m → Bool) (j : Fin g) : ℝ :=
  ∑ i ∈ (blockSet block j).filter (fun i => v i = true), a i

private lemma zeroWeight_nonneg {m g : ℕ} (block : Fin m → Fin g) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (v : Fin m → Bool) (j : Fin g) :
    0 ≤ zeroWeight block a v j :=
  Finset.sum_nonneg fun i _ => le_of_lt (ha i)

private lemma oneWeight_nonneg {m g : ℕ} (block : Fin m → Fin g) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (v : Fin m → Bool) (j : Fin g) :
    0 ≤ oneWeight block a v j :=
  Finset.sum_nonneg fun i _ => le_of_lt (ha i)

section ClassicalConstructions

open Classical in
private noncomputable def wordDir {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ)
    (v : Fin m → Bool) (r : ℝ) : Fin m → ℝ :=
  fun i =>
    let j := block i
    let s0 := zeroWeight block a v j
    let s1 := oneWeight block a v j
    let sTot := ∑ k ∈ blockSet block j, a k
    if 0 < s0 ∧ 0 < s1 then
      if v i = false then (|r| + 1 + r) / (2 * s0)
      else -((|r| + 1 - r) / (2 * s1))
    else
      r / sTot

private lemma blockSum_wordDir
    {m g : ℕ} (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (v : Fin m → Bool) (r : ℝ) (j : Fin g) :
    ∑ i ∈ blockSet block j, a i * wordDir block a v r i = r := by
  classical
  let s0 := zeroWeight block a v j
  let s1 := oneWeight block a v j
  let sTot := ∑ k ∈ blockSet block j, a k
  have hsTot_pos : 0 < sTot := blockWeight_pos hblock ha j
  by_cases hmix : 0 < s0 ∧ 0 < s1
  · have hsplit := (Finset.sum_filter_add_sum_filter_not (blockSet block j)
      (fun i => v i = false) (fun i => a i * wordDir block a v r i)).symm
    rw [hsplit]
    have hpart0 :
        ∑ i ∈ (blockSet block j).filter (fun i => v i = false),
          a i * wordDir block a v r i = (|r| + 1 + r) / 2 := by
      have hcongr :
          ∑ i ∈ (blockSet block j).filter (fun i => v i = false),
            a i * wordDir block a v r i =
          ∑ i ∈ (blockSet block j).filter (fun i => v i = false),
            a i * ((|r| + 1 + r) / (2 * s0)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_filter] at hi
        have hbi : block i = j := (Finset.mem_filter.mp hi.1).2
        have hw : wordDir block a v r i =
            if 0 < s0 ∧ 0 < s1 then
              if v i = false then (|r| + 1 + r) / (2 * s0)
              else -((|r| + 1 - r) / (2 * s1))
            else r / sTot := by
          dsimp only [wordDir]
          rw [hbi]
        rw [hw, if_pos hmix, if_pos hi.2]
      rw [hcongr, ← Finset.sum_mul]
      exact mul_div_two_self_cancel (ne_of_gt hmix.1)
    have hfilt :
        (blockSet block j).filter (fun i => ¬ (v i = false)) =
          (blockSet block j).filter (fun i => v i = true) := by
      ext i
      simp only [Finset.mem_filter]
      cases v i <;> simp
    have hpart1 :
        ∑ i ∈ (blockSet block j).filter (fun i => ¬ (v i = false)),
          a i * wordDir block a v r i = -((|r| + 1 - r) / 2) := by
      have hcongr :
          ∑ i ∈ (blockSet block j).filter (fun i => ¬ (v i = false)),
            a i * wordDir block a v r i =
          ∑ i ∈ (blockSet block j).filter (fun i => v i = true),
            a i * (-((|r| + 1 - r) / (2 * s1))) := by
        rw [hfilt]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_filter] at hi
        have hbi : block i = j := (Finset.mem_filter.mp hi.1).2
        have hvf : ¬ (v i = false) := by rw [hi.2]; simp
        have hw : wordDir block a v r i =
            if 0 < s0 ∧ 0 < s1 then
              if v i = false then (|r| + 1 + r) / (2 * s0)
              else -((|r| + 1 - r) / (2 * s1))
            else r / sTot := by
          dsimp only [wordDir]
          rw [hbi]
        rw [hw, if_pos hmix, if_neg hvf]
      rw [hcongr, ← Finset.sum_mul]
      calc
        s1 * -((|r| + 1 - r) / (2 * s1)) = -(s1 * ((|r| + 1 - r) / (2 * s1))) := by ring
        _ = -((|r| + 1 - r) / 2) := by rw [mul_div_two_self_cancel (ne_of_gt hmix.2)]
    rw [hpart0, hpart1]
    ring
  · have hcongr :
        ∑ i ∈ blockSet block j, a i * wordDir block a v r i =
          ∑ i ∈ blockSet block j, a i * (r / sTot) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hbi : block i = j := (Finset.mem_filter.mp hi).2
      have hw : wordDir block a v r i =
          if 0 < s0 ∧ 0 < s1 then
            if v i = false then (|r| + 1 + r) / (2 * s0)
            else -((|r| + 1 - r) / (2 * s1))
          else r / sTot := by
        dsimp only [wordDir]
        rw [hbi]
      rw [hw, if_neg hmix]
    rw [hcongr, ← Finset.sum_mul]
    exact mul_div_self_cancel (ne_of_gt hsTot_pos)

private lemma wordDir_pos
    {m g : ℕ} (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (v : Fin m → Bool) (r : ℝ)
    (h0 : ∀ j, (∀ i ∈ blockSet block j, v i = false) → 0 < r)
    {i : Fin m} (hv : v i = false) :
    0 < wordDir block a v r i := by
  classical
  let j := block i
  let s0 := zeroWeight block a v j
  let s1 := oneWeight block a v j
  let sTot := ∑ k ∈ blockSet block j, a k
  have hi_mem : i ∈ blockSet block j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hsTot_pos : 0 < sTot := blockWeight_pos hblock ha j
  have hw : wordDir block a v r i =
      if 0 < s0 ∧ 0 < s1 then
        if v i = false then (|r| + 1 + r) / (2 * s0)
        else -((|r| + 1 - r) / (2 * s1))
      else r / sTot := rfl
  rw [hw]
  by_cases hmix : 0 < s0 ∧ 0 < s1
  · rw [if_pos hmix, if_pos hv]
    have hnum : 0 < |r| + 1 + r := by
      have := neg_abs_le r
      linarith
    exact div_pos hnum (by linarith [hmix.1])
  · rw [if_neg hmix]
    have hs0_pos : 0 < s0 := by
      have hi0 : i ∈ (blockSet block j).filter (fun k => v k = false) :=
        Finset.mem_filter.mpr ⟨hi_mem, hv⟩
      exact lt_of_lt_of_le (ha i)
        (Finset.single_le_sum (fun k _ => le_of_lt (ha k)) hi0)
    have hs1_le : s1 ≤ 0 := by
      by_contra hlt
      exact hmix ⟨hs0_pos, not_le.mp hlt⟩
    have hall0 : ∀ k ∈ blockSet block j, v k = false := by
      intro k hk
      cases hvk : v k
      · rfl
      · exfalso
        have hk1 : k ∈ (blockSet block j).filter (fun l => v l = true) :=
          Finset.mem_filter.mpr ⟨hk, hvk⟩
        have hpos : 0 < s1 :=
          lt_of_lt_of_le (ha k) (Finset.single_le_sum (fun l _ => le_of_lt (ha l)) hk1)
        linarith
    exact div_pos (h0 j hall0) hsTot_pos

private lemma wordDir_neg
    {m g : ℕ} (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (v : Fin m → Bool) (r : ℝ)
    (h1 : ∀ j, (∀ i ∈ blockSet block j, v i = true) → r < 0)
    {i : Fin m} (hv : v i = true) :
    wordDir block a v r i < 0 := by
  classical
  let j := block i
  let s0 := zeroWeight block a v j
  let s1 := oneWeight block a v j
  let sTot := ∑ k ∈ blockSet block j, a k
  have hi_mem : i ∈ blockSet block j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hsTot_pos : 0 < sTot := blockWeight_pos hblock ha j
  have hw : wordDir block a v r i =
      if 0 < s0 ∧ 0 < s1 then
        if v i = false then (|r| + 1 + r) / (2 * s0)
        else -((|r| + 1 - r) / (2 * s1))
      else r / sTot := rfl
  rw [hw]
  by_cases hmix : 0 < s0 ∧ 0 < s1
  · have hvf : ¬ (v i = false) := by rw [hv]; simp
    rw [if_pos hmix, if_neg hvf]
    have hnum : 0 < |r| + 1 - r := by
      have := le_abs_self r
      linarith
    exact neg_lt_zero.mpr (div_pos hnum (by linarith [hmix.2]))
  · rw [if_neg hmix]
    have hs1_pos : 0 < s1 := by
      have hi1 : i ∈ (blockSet block j).filter (fun k => v k = true) :=
        Finset.mem_filter.mpr ⟨hi_mem, hv⟩
      exact lt_of_lt_of_le (ha i)
        (Finset.single_le_sum (fun k _ => le_of_lt (ha k)) hi1)
    have hs0_le : s0 ≤ 0 := by
      by_contra hlt
      exact hmix ⟨not_le.mp hlt, hs1_pos⟩
    have hall1 : ∀ k ∈ blockSet block j, v k = true := by
      intro k hk
      cases hvk : v k
      · exfalso
        have hk0 : k ∈ (blockSet block j).filter (fun l => v l = false) :=
          Finset.mem_filter.mpr ⟨hk, hvk⟩
        have hpos : 0 < s0 :=
          lt_of_lt_of_le (ha k) (Finset.single_le_sum (fun l _ => le_of_lt (ha l)) hk0)
        linarith
      · rfl
    exact div_neg_of_neg_of_pos (h1 j hall1) hsTot_pos

private lemma illuminationNumber_le_of_wordFamily
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b))
    {α : Type*} [DecidableEq α] (Param : Finset α)
    (word : α → Fin m → Bool) (deriv : α → ℝ)
    (hsign : ∀ p ∈ Param,
      (∀ j, (∀ i ∈ blockSet block j, word p i = false) → 0 < deriv p) ∧
      (∀ j, (∀ i ∈ blockSet block j, word p i = true) → deriv p < 0))
    (hcov : ∀ x ∈ commonValueSection block a b, ∃ p ∈ Param, MatchesBoundary x (word p)) :
    illuminationNumber (commonValueSection block a b) ≤ Param.card := by
  classical
  obtain ⟨hbody, hdim⟩ := isConvexBody_and_affineDim hg block hblock a ha b hEnd
  obtain ⟨x₀, hx₀_mem, hx₀_open⟩ := exists_interior_point hg block hblock a b hEnd
  let A := commonValueAffine hg block a x₀
  have hK_eq : commonValueSection block a b = unitCube m ∩ (A : Set (Fin m → ℝ)) :=
    commonValueSection_eq_inter hg block a b hx₀_mem.2
  have hopen : ∃ x ∈ A, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨x₀, (mem_commonValueAffine_iff hg block a b hx₀_mem.2 x₀).mpr hx₀_mem.2, hx₀_open⟩
  have hgm : g ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective block hblock
  have hfr_ne : (intrinsicFrontier ℝ (commonValueSection block a b)).Nonempty :=
    hbody.intrinsicFrontier_nonempty (by omega)
  let V : Finset (Fin m → ℝ) := Param.image (fun p => wordDir block a (word p) (deriv p))
  have hV : Illuminates (commonValueSection block a b) (V : Set (Fin m → ℝ)) := by
    intro x hx
    rw [intrinsicFrontier_eq_sdiff hbody.isClosed] at hx
    have hxK : x ∈ commonValueSection block a b := hx.1
    obtain ⟨p, hp, hmatch⟩ := hcov x hxK
    refine ⟨wordDir block a (word p) (deriv p), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp), ?_⟩
    rw [hK_eq]
    have hxA : x ∈ unitCube m ∩ (A : Set (Fin m → ℝ)) := hK_eq ▸ hxK
    have hwA : wordDir block a (word p) (deriv p) ∈ A.direction := by
      simp only [A, commonValueAffine, AffineSubspace.direction_mk', LinearMap.mem_ker]
      ext k
      simp only [blockDiffMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      rw [blockSum_wordDir block hblock a ha (word p) (deriv p),
          blockSum_wordDir block hblock a ha (word p) (deriv p), sub_self]
    refine illuminatesBy_cubeSection A hopen hxA hwA ?_ ?_
    · intro i hi0
      exact wordDir_pos block hblock a ha (word p) (deriv p) (hsign p hp).1 ((hmatch i).1 hi0)
    · intro i hi1
      exact wordDir_neg block hblock a ha (word p) (deriv p) (hsign p hp).2 ((hmatch i).2 hi1)
  exact le_trans (illuminationNumber_le_of_illuminates hfr_ne hV) Finset.card_image_le

private lemma rounding_chain
    {m : ℕ} (J : Finset (Fin m)) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    {δ : ℝ} (hδ : 0 < δ) (haδ : ∀ i ∈ J, a i ≤ δ)
    {x : Fin m → ℝ} (hx : x ∈ unitCube m) :
    ∃ v : Fin m → Bool,
      (∀ i ∈ J, (x i = 0 → v i = false) ∧ (x i = 1 → v i = true)) ∧
      (∑ i ∈ J, a i * (if v i then 1 else 0)) - δ < (∑ i ∈ J, a i * x i) ∧
      (∑ i ∈ J, a i * x i) ≤ ∑ i ∈ J, a i * (if v i then 1 else 0) := by
  classical
  let F : Finset (Fin m) := J.filter (fun i => 0 < x i ∧ x i < 1)
  let vOf : Finset (Fin m) → Fin m → Bool := fun S i => if x i = 1 ∨ i ∈ S then true else false
  let wt : Finset (Fin m) → ℝ := fun S => ∑ i ∈ J, a i * (if vOf S i then 1 else 0)
  let t : ℝ := ∑ i ∈ J, a i * x i
  let Good : Finset (Finset (Fin m)) := F.powerset.filter (fun S => t ≤ wt S)
  have hF_good : F ∈ Good := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.Subset.refl F, Finset.sum_le_sum fun i hi => ?_⟩
    have hxi := hx i
    have hai := le_of_lt (ha i)
    by_cases h0 : x i = 0
    · rw [h0, mul_zero]
      cases vOf F i <;> simp [hai]
    · have hpos : 0 < x i := lt_of_le_of_ne hxi.1 (Ne.symm h0)
      have htrue : x i = 1 ∨ i ∈ F := by
        by_cases h1 : x i = 1
        · exact Or.inl h1
        · exact Or.inr (Finset.mem_filter.mpr ⟨hi, hpos, lt_of_le_of_ne hxi.2 h1⟩)
      have hv1 : vOf F i = true := by simp [vOf, htrue]
      rw [hv1]
      simp only [↓reduceIte]
      exact mul_le_mul_of_nonneg_left hxi.2 hai
  obtain ⟨S₀, hS₀_mem, hS₀_min⟩ := Finset.exists_min_image Good Finset.card ⟨F, hF_good⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hS₀_mem
  obtain ⟨hS₀_sub, ht_le⟩ := hS₀_mem
  refine ⟨vOf S₀, ?_, ?_, ht_le⟩
  · intro i _
    constructor
    · intro h0
      have hnot : ¬ (x i = 1 ∨ i ∈ S₀) := by
        rintro (h1 | hin)
        · linarith
        · have := (Finset.mem_filter.mp (hS₀_sub hin)).2.1
          linarith
      simp only [vOf, if_neg hnot]
    · intro h1
      simp [vOf, h1]
  · by_cases hne : S₀.Nonempty
    · obtain ⟨k, hk⟩ := hne
      have hkF : k ∈ F := hS₀_sub hk
      rw [Finset.mem_filter] at hkF
      obtain ⟨hkJ, _, hk_lt1⟩ := hkF
      let S₁ := S₀.erase k
      have hS₁_lt : wt S₁ < t := by
        by_contra hge
        have hS₁_good : S₁ ∈ Good := by
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨(Finset.erase_subset k S₀).trans hS₀_sub, not_lt.mp hge⟩
        have hcard_le := hS₀_min S₁ hS₁_good
        have hcard_lt : S₁.card < S₀.card := Finset.card_erase_lt_of_mem hk
        omega
      have hwt_diff : wt S₀ = wt S₁ + a k := by
        simp only [wt]
        rw [← Finset.add_sum_erase J (fun i => a i * (if vOf S₀ i then 1 else 0)) hkJ,
            ← Finset.add_sum_erase J (fun i => a i * (if vOf S₁ i then 1 else 0)) hkJ]
        have hk0 : vOf S₀ k = true := by simp [vOf, hk]
        have hk1 : vOf S₁ k = false := by
          have hnot : ¬ (x k = 1 ∨ k ∈ S₁) := by
            rintro (h1 | hin)
            · linarith
            · exact (Finset.mem_erase.mp hin).1 rfl
          simp only [vOf, if_neg hnot]
        have hsum_eq :
            ∑ i ∈ J.erase k, a i * (if vOf S₀ i then 1 else 0) =
              ∑ i ∈ J.erase k, a i * (if vOf S₁ i then 1 else 0) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne_ik : i ≠ k := (Finset.mem_erase.mp hi).1
          have hiff : (x i = 1 ∨ i ∈ S₀) ↔ (x i = 1 ∨ i ∈ S₁) := by
            simp [S₁, Finset.mem_erase, hne_ik]
          simp [vOf, hiff]
        rw [hk0, hk1, hsum_eq]
        simp [add_comm]
      have hak_le : a k ≤ δ := haδ k hkJ
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hwt_le : wt ∅ ≤ t := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hxi := hx i
        have hai := le_of_lt (ha i)
        by_cases h1 : x i = 1
        · have hv1 : vOf ∅ i = true := by simp [vOf, h1]
          rw [hv1, h1]
          simp
        · have hv0 : vOf ∅ i = false := by simp [vOf, h1]
          rw [hv0]
          simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
          exact mul_nonneg hai hxi.1
      linarith

private def keepSet {m g : ℕ} (block : Fin m → Fin g) (iMax : Fin g → Fin m) (P : Fin g) :
    Finset (Fin m) :=
  Finset.univ.filter (fun i => block i = P ∨ i ≠ iMax (block i))

private lemma mem_keepSet_pivot {m g : ℕ} {block : Fin m → Fin g} {iMax : Fin g → Fin m}
    {P : Fin g} {i : Fin m} (hi : i ∈ blockSet block P) :
    i ∈ keepSet block iMax P :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl (Finset.mem_filter.mp hi).2⟩

private lemma mem_keepSet_erase {m g : ℕ} {block : Fin m → Fin g} {iMax : Fin g → Fin m}
    {P j : Fin g} {i : Fin m} (hi : i ∈ (blockSet block j).erase (iMax j)) :
    i ∈ keepSet block iMax P := by
  rw [Finset.mem_erase] at hi
  have hbi : block i = j := (Finset.mem_filter.mp hi.2).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr (by rw [hbi]; exact hi.1)⟩

private lemma iMax_notMem_keepSet {m g : ℕ} {block : Fin m → Fin g} {iMax : Fin g → Fin m}
    (hiMax : ∀ j, block (iMax j) = j) {P j : Fin g} (hj : j ≠ P) :
    iMax j ∉ keepSet block iMax P := by
  intro hmem
  rcases (Finset.mem_filter.mp hmem).2 with hP | hne
  · rw [hiMax j] at hP
    exact hj hP
  · rw [hiMax j] at hne
    exact hne rfl

private lemma eq_iMax_of_notMem_keepSet {m g : ℕ} {block : Fin m → Fin g} {iMax : Fin g → Fin m}
    {P : Fin g} {i : Fin m} (hi : i ∉ keepSet block iMax P) :
    block i ≠ P ∧ i = iMax (block i) := by
  have hnot : ¬ (block i = P ∨ i ≠ iMax (block i)) := fun h =>
    hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  push_neg at hnot
  exact hnot

private lemma card_keepSet {m g : ℕ} (hg : 1 ≤ g) {block : Fin m → Fin g}
    (hblock : Function.Surjective block) {iMax : Fin g → Fin m}
    (hiMax : ∀ j, block (iMax j) = j) (P : Fin g) :
    (keepSet block iMax P).card = m - g + 1 := by
  have hgm : g ≤ m := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective block hblock
  have hiMax_inj : Function.Injective iMax := by
    intro j₁ j₂ h
    have := congrArg block h
    rwa [hiMax j₁, hiMax j₂] at this
  let dropSet : Finset (Fin m) := (Finset.univ.erase P).image iMax
  have hdisj : Disjoint (keepSet block iMax P) dropSet := by
    rw [Finset.disjoint_left]
    intro i hiK hiD
    rw [Finset.mem_image] at hiD
    obtain ⟨j, hj, rfl⟩ := hiD
    exact iMax_notMem_keepSet hiMax (Finset.mem_erase.mp hj).1 hiK
  have hunion : keepSet block iMax P ∪ dropSet = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hi : i ∈ keepSet block iMax P
    · exact Or.inl hi
    · right
      obtain ⟨hneq, heq⟩ := eq_iMax_of_notMem_keepSet hi
      exact Finset.mem_image.mpr
        ⟨block i, Finset.mem_erase.mpr ⟨hneq, Finset.mem_univ _⟩, heq.symm⟩
  have hsum : (keepSet block iMax P).card + dropSet.card = m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hdrop : dropSet.card = g - 1 := by
    rw [Finset.card_image_of_injective _ hiMax_inj, Finset.card_erase_of_mem (Finset.mem_univ P),
        Finset.card_univ, Fintype.card_fin]
  omega

private def paramBit {m : ℕ} (K : Finset (Fin m)) (p : ↥K → Bool) (i : Fin m) : ℝ :=
  if hi : i ∈ K then (if p ⟨i, hi⟩ then 1 else 0) else 0

private def pivotHeight {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    (iMax : Fin g → Fin m) (P : Fin g) (p : ↥(keepSet block iMax P) → Bool) : ℝ :=
  b P + ∑ i ∈ blockSet block P, a i * paramBit (keepSet block iMax P) p i

private def partialHeight {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    (iMax : Fin g → Fin m) (P j : Fin g) (p : ↥(keepSet block iMax P) → Bool) : ℝ :=
  b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i * paramBit (keepSet block iMax P) p i

open Classical in
private noncomputable def fillWord {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ)
    (b : Fin g → ℝ) (iMax : Fin g → Fin m) (P : Fin g)
    (thresh : Fin g → (↥(keepSet block iMax P) → Bool) → ℝ)
    (p : ↥(keepSet block iMax P) → Bool) : Fin m → Bool :=
  fun i =>
    if hi : i ∈ keepSet block iMax P then p ⟨i, hi⟩
    else if partialHeight block a b iMax P (block i) p ≤ thresh (block i) p then true else false

private lemma matchesBoundary_nonpivot_standard
    {m g : ℕ} {block : Fin m → Fin g} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {b : Fin g → ℝ}
    {iMax : Fin g → Fin m} (hiMax_mem : ∀ j, iMax j ∈ blockSet block j)
    {P j : Fin g} (hj : j ≠ P)
    {δ u t : ℝ} (hδ_le : δ ≤ a (iMax j)) (hu_lo : u - δ < t) (hu_hi : t ≤ u)
    {x : Fin m → ℝ} (hx : x ∈ unitCube m) (ht : blockSum block a b j x = t)
    {p : ↥(keepSet block iMax P) → Bool}
    {thresh : Fin g → (↥(keepSet block iMax P) → Bool) → ℝ}
    (hthresh : thresh j p = u - δ)
    (hp_ret : ∀ k (hk : k ∈ (blockSet block j).erase (iMax j)),
      p ⟨k, mem_keepSet_erase hk⟩ =
        if x (iMax j) = 0 then (if 0 < x k then true else false)
        else (if x k = 1 then true else false)) :
    ∀ i ∈ blockSet block j,
      (x i = 0 → fillWord block a b iMax P thresh p i = false) ∧
      (x i = 1 → fillWord block a b iMax P thresh p i = true) := by
  classical
  have hiMax_block : ∀ l, block (iMax l) = l := fun l => (Finset.mem_filter.mp (hiMax_mem l)).2
  intro i hi
  by_cases hik : i = iMax j
  · subst hik
    have hnot : iMax j ∉ keepSet block iMax P := iMax_notMem_keepSet hiMax_block hj
    have hv_eq :
        fillWord block a b iMax P thresh p (iMax j) =
          if partialHeight block a b iMax P j p ≤ u - δ then true else false := by
      simp only [fillWord, dif_neg hnot, hiMax_block j, hthresh]
    rw [hv_eq]
    have ht_split :
        t = b j + a (iMax j) * x (iMax j) +
          ∑ k ∈ (blockSet block j).erase (iMax j), a k * x k := by
      rw [← ht, blockSum_eq, ← Finset.add_sum_erase (blockSet block j) (fun k => a k * x k) (hiMax_mem j)]
      ring
    constructor
    · intro h0
      have hle : t ≤ partialHeight block a b iMax P j p := by
        rw [ht_split, h0, mul_zero, add_zero, partialHeight]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
        have hkeep : k ∈ keepSet block iMax P := mem_keepSet_erase hk
        have hpk := hp_ret k hk
        rw [if_pos h0] at hpk
        have hbit : x k ≤ paramBit (keepSet block iMax P) p k := by
          simp only [paramBit, dif_pos hkeep, hpk]
          by_cases hpos : 0 < x k
          · simp [hpos, (hx k).2]
          · have hk0 : x k = 0 := le_antisymm (not_lt.mp hpos) (hx k).1
            simp [hpos, hk0]
        exact mul_le_mul_of_nonneg_left hbit (le_of_lt (ha k))
      have hnot_le : ¬ (partialHeight block a b iMax P j p ≤ u - δ) := by linarith
      simp [hnot_le]
    · intro h1
      have hne0 : x (iMax j) ≠ 0 := by linarith
      have hle : partialHeight block a b iMax P j p ≤ t - a (iMax j) := by
        have hsum_le :
            ∑ k ∈ (blockSet block j).erase (iMax j), a k * paramBit (keepSet block iMax P) p k ≤
              ∑ k ∈ (blockSet block j).erase (iMax j), a k * x k := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkeep : k ∈ keepSet block iMax P := mem_keepSet_erase hk
          have hpk := hp_ret k hk
          rw [if_neg hne0] at hpk
          have hbit : paramBit (keepSet block iMax P) p k ≤ x k := by
            simp only [paramBit, dif_pos hkeep, hpk]
            by_cases hk1 : x k = 1
            · simp [hk1]
            · simp [hk1, (hx k).1]
          exact mul_le_mul_of_nonneg_left hbit (le_of_lt (ha k))
        rw [partialHeight, ht_split, h1, mul_one]
        linarith
      have hle_thresh : partialHeight block a b iMax P j p ≤ u - δ := by linarith
      simp [hle_thresh]
  · have herase : i ∈ (blockSet block j).erase (iMax j) := Finset.mem_erase.mpr ⟨hik, hi⟩
    have hkeep : i ∈ keepSet block iMax P := mem_keepSet_erase herase
    have hv_eq : fillWord block a b iMax P thresh p i = p ⟨i, hkeep⟩ := by
      simp only [fillWord, dif_pos hkeep]
    rw [hv_eq, hp_ret i herase]
    by_cases h0 : x (iMax j) = 0
    · rw [if_pos h0]
      constructor <;> intro hxi <;> simp [hxi]
    · rw [if_neg h0]
      constructor <;> intro hxi <;> simp [hxi]

private lemma step4_sign_compat
    {m g : ℕ} {block : Fin m → Fin g} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {b : Fin g → ℝ}
    {iMax : Fin g → Fin m} (hiMax_mem : ∀ j, iMax j ∈ blockSet block j)
    {P : Fin g} {L : ℝ}
    (hb_le_L : ∀ j, b j ≤ L)
    (hL_le_bW : ∀ j, L ≤ b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i)
    (p : ↥(keepSet block iMax P) → Bool) :
    let thresh : Fin g → (↥(keepSet block iMax P) → Bool) → ℝ :=
      fun _ q => pivotHeight block a b iMax P q - a (iMax P)
    let v := fillWord block a b iMax P thresh p
    let r : ℝ := if pivotHeight block a b iMax P p - a (iMax P) < L then 1 else -1
    (∀ j, (∀ i ∈ blockSet block j, v i = false) → 0 < r) ∧
    (∀ j, (∀ i ∈ blockSet block j, v i = true) → r < 0) := by
  classical
  have hiMax_block : ∀ l, block (iMax l) = l := fun l => (Finset.mem_filter.mp (hiMax_mem l)).2
  intro thresh v r
  constructor
  · intro j hall0
    have hlt : pivotHeight block a b iMax P p - a (iMax P) < L := by
      by_cases hjP : j = P
      · subst j
        have hu : pivotHeight block a b iMax P p = b P := by
          rw [pivotHeight]
          have hz : ∑ i ∈ blockSet block P, a i * paramBit (keepSet block iMax P) p i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hi
            have hvf : p ⟨i, hkeep⟩ = false := by
              have := hall0 i hi
              simpa [v, fillWord, dif_pos hkeep] using this
            simp [paramBit, dif_pos hkeep, hvf]
          linarith
        linarith [ha (iMax P), hb_le_L P]
      · have hs : partialHeight block a b iMax P j p = b j := by
          rw [partialHeight]
          have hz : ∑ i ∈ (blockSet block j).erase (iMax j),
              a i * paramBit (keepSet block iMax P) p i = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hkeep : i ∈ keepSet block iMax P := mem_keepSet_erase hi
            have hiJ : i ∈ blockSet block j := (Finset.mem_erase.mp hi).2
            have hvf : p ⟨i, hkeep⟩ = false := by
              have := hall0 i hiJ
              simpa [v, fillWord, dif_pos hkeep] using this
            simp [paramBit, dif_pos hkeep, hvf]
          linarith
        have hnot : iMax j ∉ keepSet block iMax P := iMax_notMem_keepSet hiMax_block hjP
        have hmax0 : v (iMax j) = false := hall0 (iMax j) (hiMax_mem j)
        simp only [v, fillWord, dif_neg hnot, hiMax_block j, thresh] at hmax0
        have hnot_le : ¬ (partialHeight block a b iMax P j p ≤
            pivotHeight block a b iMax P p - a (iMax P)) := by
          intro hle
          rw [if_pos hle] at hmax0
          exact Bool.noConfusion hmax0
        linarith [hb_le_L j]
    simp [r, hlt]
  · intro j hall1
    have hge : L ≤ pivotHeight block a b iMax P p - a (iMax P) := by
      by_cases hjP : j = P
      · subst j
        have hu : pivotHeight block a b iMax P p = b P + ∑ i ∈ blockSet block P, a i := by
          rw [pivotHeight]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hi
          have hvt : p ⟨i, hkeep⟩ = true := by
            have := hall1 i hi
            simpa [v, fillWord, dif_pos hkeep] using this
          simp [paramBit, dif_pos hkeep, hvt]
        have hsplit := Finset.add_sum_erase (blockSet block P) a (hiMax_mem P)
        linarith [hL_le_bW P]
      · have hs :
            partialHeight block a b iMax P j p =
              b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i := by
          rw [partialHeight]
          congr 1
          refine Finset.sum_congr rfl fun i hi => ?_
          have hkeep : i ∈ keepSet block iMax P := mem_keepSet_erase hi
          have hiJ : i ∈ blockSet block j := (Finset.mem_erase.mp hi).2
          have hvt : p ⟨i, hkeep⟩ = true := by
            have := hall1 i hiJ
            simpa [v, fillWord, dif_pos hkeep] using this
          simp [paramBit, dif_pos hkeep, hvt]
        have hnot : iMax j ∉ keepSet block iMax P := iMax_notMem_keepSet hiMax_block hjP
        have hmax1 : v (iMax j) = true := hall1 (iMax j) (hiMax_mem j)
        simp only [v, fillWord, dif_neg hnot, hiMax_block j, thresh] at hmax1
        have hle : partialHeight block a b iMax P j p ≤
            pivotHeight block a b iMax P p - a (iMax P) := by
          by_contra hnot_le
          rw [if_neg hnot_le] at hmax1
          exact Bool.noConfusion hmax1
        linarith [hL_le_bW j]
    have hnot_lt : ¬ (pivotHeight block a b iMax P p - a (iMax P) < L) := not_lt.mpr hge
    simp [r, hnot_lt]

private lemma step4_param_of_point
    {m g : ℕ} {block : Fin m → Fin g} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {b : Fin g → ℝ}
    {iMax : Fin g → Fin m} (hiMax_mem : ∀ j, iMax j ∈ blockSet block j)
    (hiMax_max : ∀ j, ∀ i ∈ blockSet block j, a i ≤ a (iMax j))
    {P : Fin g} (hP_min : ∀ j, a (iMax P) ≤ a (iMax j))
    {x : Fin m → ℝ} (hx : x ∈ commonValueSection block a b) :
    let thresh : Fin g → (↥(keepSet block iMax P) → Bool) → ℝ :=
      fun _ q => pivotHeight block a b iMax P q - a (iMax P)
    ∃ p : ↥(keepSet block iMax P) → Bool,
      pivotHeight block a b iMax P p - a (iMax P) < blockSum block a b P x ∧
      blockSum block a b P x ≤ pivotHeight block a b iMax P p ∧
      MatchesBoundary x (fillWord block a b iMax P thresh p) := by
  classical
  intro thresh
  obtain ⟨vP, hvP_match, hvP_lo, hvP_hi⟩ :=
    rounding_chain (blockSet block P) a ha (ha (iMax P)) (hiMax_max P) hx.1
  let p : ↥(keepSet block iMax P) → Bool := fun u =>
    if block u.1 = P then vP u.1
    else if x (iMax (block u.1)) = 0 then (if 0 < x u.1 then true else false)
    else (if x u.1 = 1 then true else false)
  have hu_eq :
      pivotHeight block a b iMax P p =
        b P + ∑ i ∈ blockSet block P, a i * (if vP i then 1 else 0) := by
    rw [pivotHeight]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hi
    have hbi : block i = P := (Finset.mem_filter.mp hi).2
    simp [paramBit, dif_pos hkeep, p, hbi]
  have hu_lo : pivotHeight block a b iMax P p - a (iMax P) < blockSum block a b P x := by
    rw [hu_eq, blockSum_eq]
    linarith
  have hu_hi : blockSum block a b P x ≤ pivotHeight block a b iMax P p := by
    rw [hu_eq, blockSum_eq]
    linarith
  refine ⟨p, hu_lo, hu_hi, ?_⟩
  intro i
  by_cases hjP : block i = P
  · have hiP : i ∈ blockSet block P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjP⟩
    have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hiP
    have hfv : fillWord block a b iMax P thresh p i = vP i := by
      simp [fillWord, dif_pos hkeep, p, hjP]
    rw [hfv]
    exact hvP_match i hiP
  · let j := block i
    have hj_ne : j ≠ P := hjP
    have hiJ : i ∈ blockSet block j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    refine matchesBoundary_nonpivot_standard ha hiMax_mem hj_ne (hP_min j) hu_lo hu_hi hx.1
      (hx.2 j P) rfl ?_ i hiJ
    intro k hk
    have hbk : block k = j := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
    dsimp only [p]
    rw [hbk, if_neg hj_ne]

private lemma illuminationNumber_le_two_pow
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b))
    (iMax : Fin g → Fin m) (hiMax_mem : ∀ j, iMax j ∈ blockSet block j)
    (hiMax_max : ∀ j, ∀ i ∈ blockSet block j, a i ≤ a (iMax j))
    (P : Fin g) (hP_min : ∀ j, a (iMax P) ≤ a (iMax j))
    (L : ℝ) (hb_le_L : ∀ j, b j ≤ L)
    (hL_le_bW : ∀ j, L ≤ b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i) :
    illuminationNumber (commonValueSection block a b) ≤ 2 ^ (m - g + 1) := by
  classical
  have hiMax_block : ∀ l, block (iMax l) = l := fun l => (Finset.mem_filter.mp (hiMax_mem l)).2
  let Kset := keepSet block iMax P
  let thresh : Fin g → (↥Kset → Bool) → ℝ :=
    fun _ q => pivotHeight block a b iMax P q - a (iMax P)
  have hle := illuminationNumber_le_of_wordFamily hg block hblock a ha b hEnd
    (Finset.univ : Finset (↥Kset → Bool))
    (fun p => fillWord block a b iMax P thresh p)
    (fun p => if pivotHeight block a b iMax P p - a (iMax P) < L then 1 else -1)
    (fun p _ => step4_sign_compat ha hiMax_mem hb_le_L hL_le_bW p)
    (fun x hx => by
      obtain ⟨p, _, _, hmatch⟩ := step4_param_of_point ha hiMax_mem hiMax_max hP_min hx
      exact ⟨p, Finset.mem_univ p, hmatch⟩)
  have hcard : (Finset.univ : Finset (↥Kset → Bool)).card = 2 ^ (m - g + 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact congrArg (2 ^ ·) (card_keepSet hg hblock hiMax_block P)
  rwa [hcard] at hle

private lemma illuminationNumber_lt_case1
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b))
    (iMax : Fin g → Fin m) (hiMax_mem : ∀ j, iMax j ∈ blockSet block j)
    (hiMax_max : ∀ j, ∀ i ∈ blockSet block j, a i ≤ a (iMax j))
    (P : Fin g) (hP_min : ∀ j, a (iMax P) ≤ a (iMax j))
    (L : ℝ) (hL_le : ∀ x ∈ commonValueSection block a b, L ≤ blockSum block a b P x)
    (hb_le_L : ∀ j, b j ≤ L)
    (hL_le_bW : ∀ j, L ≤ b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i)
    (hbP_lt : b P < L) :
    illuminationNumber (commonValueSection block a b) < 2 ^ (m - g + 1) := by
  classical
  have hiMax_block : ∀ l, block (iMax l) = l := fun l => (Finset.mem_filter.mp (hiMax_mem l)).2
  let Kset := keepSet block iMax P
  let thresh : Fin g → (↥Kset → Bool) → ℝ :=
    fun _ q => pivotHeight block a b iMax P q - a (iMax P)
  let pZero : ↥Kset → Bool := fun _ => false
  have hpZero_ht : pivotHeight block a b iMax P pZero = b P := by
    rw [pivotHeight]
    have hz : ∑ i ∈ blockSet block P, a i * paramBit (keepSet block iMax P) pZero i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hi
      simp [paramBit, dif_pos hkeep, pZero]
    rw [hz, add_zero]
  let Param₁ : Finset (↥Kset → Bool) := Finset.univ.erase pZero
  have hle := illuminationNumber_le_of_wordFamily hg block hblock a ha b hEnd Param₁
    (fun p => fillWord block a b iMax P thresh p)
    (fun p => if pivotHeight block a b iMax P p - a (iMax P) < L then 1 else -1)
    (fun p _ => step4_sign_compat ha hiMax_mem hb_le_L hL_le_bW p)
    (fun x hx => by
      obtain ⟨p, _, hu_hi, hmatch⟩ := step4_param_of_point ha hiMax_mem hiMax_max hP_min hx
      have hne : p ≠ pZero := by
        intro heq
        rw [heq, hpZero_ht] at hu_hi
        linarith [hL_le x hx]
      exact ⟨p, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ p⟩, hmatch⟩)
  have huniv_card : (Finset.univ : Finset (↥Kset → Bool)).card = 2 ^ (m - g + 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact congrArg (2 ^ ·) (card_keepSet hg hblock hiMax_block P)
  have hcard_lt : Param₁.card < 2 ^ (m - g + 1) := by
    dsimp only [Param₁]
    rw [Finset.card_erase_of_mem (Finset.mem_univ pZero), huniv_card]
    have hpos : 0 < 2 ^ (m - g + 1) := Nat.pow_pos (by omega)
    omega
  exact lt_of_le_of_lt hle hcard_lt

private lemma illuminationNumber_lt_case3
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b))
    (iMax : Fin g → Fin m) (hiMax_mem : ∀ j, iMax j ∈ blockSet block j)
    (hiMax_max : ∀ j, ∀ i ∈ blockSet block j, a i ≤ a (iMax j))
    (P : Fin g) (hP_min : ∀ j, a (iMax P) ≤ a (iMax j))
    (L : ℝ) (hL_le : ∀ x ∈ commonValueSection block a b, L ≤ blockSum block a b P x)
    (hb_le_L : ∀ j, b j ≤ L)
    (hL_le_bW : ∀ j, L ≤ b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i)
    (hbP_eq : b P = L)
    {jstar : Fin g} (hjstar_ne : jstar ≠ P)
    (hjstar_lt : L < b jstar + ∑ i ∈ (blockSet block jstar).erase (iMax jstar), a i) :
    illuminationNumber (commonValueSection block a b) < 2 ^ (m - g + 1) := by
  classical
  have hiMax_block : ∀ l, block (iMax l) = l := fun l => (Finset.mem_filter.mp (hiMax_mem l)).2
  let Kset := keepSet block iMax P
  let isPivotZero : (↥Kset → Bool) → Prop :=
    fun p => ∀ i ∈ blockSet block P, paramBit (keepSet block iMax P) p i = 0
  let isJstarAllOne : (↥Kset → Bool) → Prop :=
    fun p => ∀ i ∈ (blockSet block jstar).erase (iMax jstar), paramBit (keepSet block iMax P) p i = 1
  let isBad : (↥Kset → Bool) → Prop := fun p => isPivotZero p ∧ isJstarAllOne p
  let thresh₃ : Fin g → (↥Kset → Bool) → ℝ := fun j p =>
    if j = jstar ∧ isPivotZero p then L - a (iMax jstar)
    else pivotHeight block a b iMax P p - a (iMax P)
  let r₃ : (↥Kset → Bool) → ℝ := fun p =>
    if pivotHeight block a b iMax P p - a (iMax P) < L then 1 else -1
  let Param₃ : Finset (↥Kset → Bool) := Finset.univ.filter (fun p => ¬ isBad p)
  have hSign : ∀ p ∈ Param₃,
      (∀ j, (∀ i ∈ blockSet block j, fillWord block a b iMax P thresh₃ p i = false) → 0 < r₃ p) ∧
      (∀ j, (∀ i ∈ blockSet block j, fillWord block a b iMax P thresh₃ p i = true) → r₃ p < 0) := by
    intro p hp
    have hnotBad : ¬ isBad p := (Finset.mem_filter.mp hp).2
    let threshStd : Fin g → (↥Kset → Bool) → ℝ :=
      fun _ q => pivotHeight block a b iMax P q - a (iMax P)
    have hstd := step4_sign_compat ha hiMax_mem hb_le_L hL_le_bW p
    have hsame_on : ∀ j, ¬ (j = jstar ∧ isPivotZero p) →
        ∀ i ∈ blockSet block j,
          fillWord block a b iMax P thresh₃ p i = fillWord block a b iMax P threshStd p i := by
      intro j hne i hi
      by_cases hk : i ∈ keepSet block iMax P
      · simp [fillWord, dif_pos hk]
      · have hbi : block i = j := (Finset.mem_filter.mp hi).2
        have hth : thresh₃ j p = threshStd j p := by
          dsimp only [thresh₃, threshStd]
          rw [if_neg hne]
        simp only [fillWord, dif_neg hk, hbi, hth]
    constructor
    · intro j hall0
      by_cases hspec : j = jstar ∧ isPivotZero p
      · have hu : pivotHeight block a b iMax P p = L := by
          rw [pivotHeight, hbP_eq]
          have hz : ∑ i ∈ blockSet block P, a i * paramBit (keepSet block iMax P) p i = 0 :=
            Finset.sum_eq_zero fun i hi => by rw [hspec.2 i hi, mul_zero]
          rw [hz, add_zero]
        have hlt : pivotHeight block a b iMax P p - a (iMax P) < L := by
          linarith [ha (iMax P)]
        simp [r₃, hlt]
      · refine hstd.1 j fun i hi => ?_
        change fillWord block a b iMax P threshStd p i = false
        rw [← hsame_on j hspec i hi]
        exact hall0 i hi
    · intro j hall1
      by_cases hspec : j = jstar ∧ isPivotZero p
      · exfalso
        apply hnotBad
        refine ⟨hspec.2, fun i hi => ?_⟩
        have hkeep : i ∈ keepSet block iMax P := mem_keepSet_erase hi
        have hiJ : i ∈ blockSet block jstar := (Finset.mem_erase.mp hi).2
        have hvt : p ⟨i, hkeep⟩ = true := by
          have := hall1 i (hspec.1.symm ▸ hiJ)
          simpa [fillWord, dif_pos hkeep] using this
        simp [paramBit, dif_pos hkeep, hvt]
      · refine hstd.2 j fun i hi => ?_
        change fillWord block a b iMax P threshStd p i = true
        rw [← hsame_on j hspec i hi]
        exact hall1 i hi
  have hCov : ∀ x ∈ commonValueSection block a b,
      ∃ p ∈ Param₃, MatchesBoundary x (fillWord block a b iMax P thresh₃ p) := by
    intro x hx
    obtain ⟨vP, hvP_match, hvP_lo, hvP_hi⟩ :=
      rounding_chain (blockSet block P) a ha (ha (iMax P)) (hiMax_max P) hx.1
    by_cases hallP0 : ∀ i ∈ blockSet block P, vP i = false
    · have ht_eq_L : blockSum block a b P x = L := by
        have hwt0 : ∑ i ∈ blockSet block P, a i * (if vP i then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hallP0 i hi]; simp
        have hle1 : blockSum block a b P x ≤ L := by
          rw [blockSum_eq, hbP_eq]
          linarith
        exact le_antisymm hle1 (hL_le x hx)
      let R := (blockSet block jstar).erase (iMax jstar)
      have hjstar_lt_R : L < b jstar + ∑ i ∈ R, a i := hjstar_lt
      -- Choose retained bits on block jstar avoiding all-one on R
      have hjstar_choice :
          ∃ q : Fin m → Bool,
            (∃ k ∈ R, q k = false) ∧
            (∀ i ∈ R, (x i = 0 → q i = false) ∧ (x i = 1 → q i = true)) ∧
            ((x (iMax jstar) = 0 →
              L - a (iMax jstar) < b jstar + ∑ i ∈ R, a i * (if q i then 1 else 0)) ∧
             (x (iMax jstar) = 1 →
              b jstar + ∑ i ∈ R, a i * (if q i then 1 else 0) ≤ L - a (iMax jstar))) := by
        have ht_jstar :
            b jstar + a (iMax jstar) * x (iMax jstar) + ∑ i ∈ R, a i * x i = L := by
          have h1 := hx.2 jstar P
          rw [ht_eq_L, blockSum_eq,
              ← Finset.add_sum_erase (blockSet block jstar) (fun i => a i * x i) (hiMax_mem jstar)] at h1
          change b jstar + (a (iMax jstar) * x (iMax jstar) + ∑ i ∈ R, a i * x i) = L at h1
          linarith
        by_cases hx0 : x (iMax jstar) = 0
        · by_cases hallPos : ∀ i ∈ R, 0 < x i
          · have hex_lt1 : ∃ k₀ ∈ R, x k₀ ≠ 1 := by
              by_contra hall1
              push_neg at hall1
              have hsum : ∑ i ∈ R, a i * x i = ∑ i ∈ R, a i :=
                Finset.sum_congr rfl fun i hi => by rw [hall1 i hi, mul_one]
              rw [hx0, mul_zero, add_zero, hsum] at ht_jstar
              linarith [hjstar_lt_R]
            obtain ⟨k₀, hk₀R, hk₀_ne1⟩ := hex_lt1
            let q : Fin m → Bool := fun i => if i = k₀ then false else true
            refine ⟨q, ⟨k₀, hk₀R, by simp [q]⟩, ?_, ?_, ?_⟩
            · intro i hi
              constructor
              · intro hi0
                linarith [hallPos i hi]
              · intro hi1
                have hne : i ≠ k₀ := fun h => hk₀_ne1 (h ▸ hi1)
                simp [q, hne]
            · intro _
              have hsum_q : ∑ i ∈ R, a i * (if q i then 1 else 0) = (∑ i ∈ R, a i) - a k₀ := by
                rw [← Finset.add_sum_erase R (fun i => a i * (if q i then 1 else 0)) hk₀R,
                    ← Finset.add_sum_erase R a hk₀R]
                have hq0 : q k₀ = false := by simp [q]
                have hrest :
                    ∑ i ∈ R.erase k₀, a i * (if q i then 1 else 0) = ∑ i ∈ R.erase k₀, a i := by
                  refine Finset.sum_congr rfl fun i hi => ?_
                  have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
                  simp [q, hne]
                rw [hq0, hrest]
                simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
                ring
              have hak₀ : a k₀ ≤ a (iMax jstar) :=
                hiMax_max jstar k₀ (Finset.mem_erase.mp hk₀R).2
              rw [hsum_q]
              linarith [hjstar_lt_R]
            · intro hx1
              linarith
          · push_neg at hallPos
            obtain ⟨k₀, hk₀R, hk₀_le0⟩ := hallPos
            let q : Fin m → Bool := fun i => if 0 < x i then true else false
            refine ⟨q, ⟨k₀, hk₀R, by simp [q, not_lt.mpr hk₀_le0]⟩, ?_, ?_, ?_⟩
            · intro i _
              constructor <;> intro hxi <;> simp [q, hxi]
            · intro _
              have hsum_ge : ∑ i ∈ R, a i * x i ≤ ∑ i ∈ R, a i * (if q i then 1 else 0) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hbit : x i ≤ if q i then 1 else 0 := by
                  by_cases hpos : 0 < x i
                  · simp [q, hpos, (hx.1 i).2]
                  · have hi0 : x i = 0 := le_antisymm (not_lt.mp hpos) (hx.1 i).1
                    simp [q, hpos, hi0]
                exact mul_le_mul_of_nonneg_left hbit (le_of_lt (ha i))
              rw [hx0, mul_zero, add_zero] at ht_jstar
              linarith [ha (iMax jstar)]
            · intro hx1
              linarith
        · let q : Fin m → Bool := fun i => if x i = 1 then true else false
          have hsum_le : ∑ i ∈ R, a i * (if q i then 1 else 0) ≤ ∑ i ∈ R, a i * x i := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hbit : (if q i then 1 else 0) ≤ x i := by
              by_cases h1 : x i = 1
              · simp [q, h1]
              · simp [q, h1, (hx.1 i).1]
            exact mul_le_mul_of_nonneg_left hbit (le_of_lt (ha i))
          have hnotAll1 : ∃ k ∈ R, q k = false := by
            by_contra hall1
            push_neg at hall1
            have hsum_eq : ∑ i ∈ R, a i * (if q i then 1 else 0) = ∑ i ∈ R, a i := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hqt : q i = true := by
                cases hqi : q i
                · exact False.elim (hall1 i hi hqi)
                · rfl
              simp [hqt]
            have hmax_nonneg : 0 ≤ a (iMax jstar) * x (iMax jstar) :=
              mul_nonneg (le_of_lt (ha (iMax jstar))) (hx.1 (iMax jstar)).1
            linarith [hjstar_lt_R]
          refine ⟨q, hnotAll1, ?_, ?_, ?_⟩
          · intro i _
            constructor <;> intro hxi <;> simp [q, hxi]
          · intro h0
            exact False.elim (hx0 h0)
          · intro hx1
            rw [hx1, mul_one] at ht_jstar
            linarith
      obtain ⟨q, ⟨kBad, hkBadR, hqBad⟩, hq_match, hq0, hq1⟩ := hjstar_choice
      let p : ↥Kset → Bool := fun u =>
        if block u.1 = P then false
        else if block u.1 = jstar then q u.1
        else if x (iMax (block u.1)) = 0 then (if 0 < x u.1 then true else false)
        else (if x u.1 = 1 then true else false)
      have hp_piv0 : isPivotZero p := by
        intro i hi
        have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hi
        have hbi : block i = P := (Finset.mem_filter.mp hi).2
        simp [paramBit, dif_pos hkeep, p, hbi]
      have hp_notBad : ¬ isBad p := by
        intro hbad
        have hkeep : kBad ∈ keepSet block iMax P := mem_keepSet_erase hkBadR
        have hbk : block kBad = jstar := (Finset.mem_filter.mp (Finset.mem_erase.mp hkBadR).2).2
        have h1 := hbad.2 kBad hkBadR
        have h0 : paramBit (keepSet block iMax P) p kBad = 0 := by
          simp [paramBit, dif_pos hkeep, p, hbk, hjstar_ne, hqBad]
        linarith
      have hu_eq : pivotHeight block a b iMax P p = L := by
        rw [pivotHeight, hbP_eq]
        have hz : ∑ i ∈ blockSet block P, a i * paramBit (keepSet block iMax P) p i = 0 :=
          Finset.sum_eq_zero fun i hi => by rw [hp_piv0 i hi, mul_zero]
        rw [hz, add_zero]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_notBad⟩, ?_⟩
      intro i
      by_cases hjP : block i = P
      · have hiP : i ∈ blockSet block P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjP⟩
        have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hiP
        have hfv : fillWord block a b iMax P thresh₃ p i = vP i := by
          rw [hallP0 i hiP]
          simp [fillWord, dif_pos hkeep, p, hjP]
        rw [hfv]
        exact hvP_match i hiP
      · by_cases hjs : block i = jstar
        · have hiJ : i ∈ blockSet block jstar := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjs⟩
          by_cases him : i = iMax jstar
          · subst him
            have hnot : iMax jstar ∉ keepSet block iMax P := iMax_notMem_keepSet hiMax_block hjstar_ne
            have hpart_eq :
                partialHeight block a b iMax P jstar p =
                  b jstar + ∑ k ∈ R, a k * (if q k then 1 else 0) := by
              rw [partialHeight]
              congr 1
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkeep : k ∈ keepSet block iMax P := mem_keepSet_erase hk
              have hbk : block k = jstar := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
              simp [paramBit, dif_pos hkeep, p, hbk, hjstar_ne]
            have hth : thresh₃ jstar p = L - a (iMax jstar) := by
              dsimp only [thresh₃]
              rw [if_pos ⟨rfl, hp_piv0⟩]
            have hfv :
                fillWord block a b iMax P thresh₃ p (iMax jstar) =
                  if b jstar + ∑ k ∈ R, a k * (if q k then 1 else 0) ≤ L - a (iMax jstar)
                  then true else false := by
              simp only [fillWord, dif_neg hnot, hiMax_block jstar, hpart_eq, hth]
            rw [hfv]
            constructor
            · intro hx0
              have hnot_le :
                  ¬ (b jstar + ∑ k ∈ R, a k * (if q k then 1 else 0) ≤ L - a (iMax jstar)) :=
                not_le.mpr (hq0 hx0)
              rw [if_neg hnot_le]
            · intro hx1
              rw [if_pos (hq1 hx1)]
          · have hiR : i ∈ R := Finset.mem_erase.mpr ⟨him, hiJ⟩
            have hkeep : i ∈ keepSet block iMax P := mem_keepSet_erase hiR
            have hfv : fillWord block a b iMax P thresh₃ p i = q i := by
              simp [fillWord, dif_pos hkeep, p, hjs, hjstar_ne]
            rw [hfv]
            exact hq_match i hiR
        · let j := block i
          have hj_ne : j ≠ P := hjP
          have hjs_ne : j ≠ jstar := hjs
          have hiJ : i ∈ blockSet block j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
          have hu_lo : pivotHeight block a b iMax P p - a (iMax P) < blockSum block a b P x := by
            rw [hu_eq, ht_eq_L]
            linarith [ha (iMax P)]
          have hu_hi : blockSum block a b P x ≤ pivotHeight block a b iMax P p :=
            le_of_eq (ht_eq_L.trans hu_eq.symm)
          have hth : thresh₃ j p = pivotHeight block a b iMax P p - a (iMax P) := by
            dsimp only [thresh₃]
            rw [if_neg (fun h => hjs_ne h.1)]
          refine matchesBoundary_nonpivot_standard ha hiMax_mem hj_ne (hP_min j) hu_lo hu_hi hx.1
            (hx.2 j P) hth ?_ i hiJ
          intro k hk
          have hbk : block k = j := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
          dsimp only [p]
          rw [hbk, if_neg hj_ne, if_neg hjs_ne]
    · push_neg at hallP0
      obtain ⟨i₁, hi₁P, hvP1_ne⟩ := hallP0
      have hvP1 : vP i₁ = true := by
        cases h : vP i₁
        · exact False.elim (hvP1_ne h)
        · rfl
      let p : ↥Kset → Bool := fun u =>
        if block u.1 = P then vP u.1
        else if x (iMax (block u.1)) = 0 then (if 0 < x u.1 then true else false)
        else (if x u.1 = 1 then true else false)
      have hp_notPiv0 : ¬ isPivotZero p := by
        intro hp0
        have hkeep : i₁ ∈ keepSet block iMax P := mem_keepSet_pivot hi₁P
        have hbi₁ : block i₁ = P := (Finset.mem_filter.mp hi₁P).2
        have h0 := hp0 i₁ hi₁P
        have h1 : paramBit (keepSet block iMax P) p i₁ = 1 := by
          simp [paramBit, dif_pos hkeep, p, hbi₁, hvP1]
        linarith
      have hu_eq :
          pivotHeight block a b iMax P p =
            b P + ∑ i ∈ blockSet block P, a i * (if vP i then 1 else 0) := by
        rw [pivotHeight]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hi
        have hbi : block i = P := (Finset.mem_filter.mp hi).2
        simp [paramBit, dif_pos hkeep, p, hbi]
      have hu_lo : pivotHeight block a b iMax P p - a (iMax P) < blockSum block a b P x := by
        rw [hu_eq, blockSum_eq]
        linarith
      have hu_hi : blockSum block a b P x ≤ pivotHeight block a b iMax P p := by
        rw [hu_eq, blockSum_eq]
        linarith
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, fun h => hp_notPiv0 h.1⟩, ?_⟩
      intro i
      by_cases hjP : block i = P
      · have hiP : i ∈ blockSet block P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hjP⟩
        have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hiP
        have hfv : fillWord block a b iMax P thresh₃ p i = vP i := by
          simp [fillWord, dif_pos hkeep, p, hjP]
        rw [hfv]
        exact hvP_match i hiP
      · let j := block i
        have hj_ne : j ≠ P := hjP
        have hiJ : i ∈ blockSet block j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
        have hth : thresh₃ j p = pivotHeight block a b iMax P p - a (iMax P) := by
          dsimp only [thresh₃]
          rw [if_neg (fun h => hp_notPiv0 h.2)]
        refine matchesBoundary_nonpivot_standard ha hiMax_mem hj_ne (hP_min j) hu_lo hu_hi hx.1
          (hx.2 j P) hth ?_ i hiJ
        intro k hk
        have hbk : block k = j := (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2
        dsimp only [p]
        rw [hbk, if_neg hj_ne]
  have hle := illuminationNumber_le_of_wordFamily hg block hblock a ha b hEnd Param₃
    (fun p => fillWord block a b iMax P thresh₃ p) r₃ hSign hCov
  let pBad : ↥Kset → Bool := fun u => if block u.1 = jstar then true else false
  have hpBad : isBad pBad := by
    refine ⟨?_, ?_⟩
    · intro i hi
      have hkeep : i ∈ keepSet block iMax P := mem_keepSet_pivot hi
      have hbi : block i = P := (Finset.mem_filter.mp hi).2
      have hne : P ≠ jstar := hjstar_ne.symm
      simp [paramBit, dif_pos hkeep, pBad, hbi, hne]
    · intro i hi
      have hkeep : i ∈ keepSet block iMax P := mem_keepSet_erase hi
      have hbi : block i = jstar := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      simp [paramBit, dif_pos hkeep, pBad, hbi]
  have hsub : Param₃ ⊆ Finset.univ.erase pBad := by
    intro p hp
    have hnotBad : ¬ isBad p := (Finset.mem_filter.mp hp).2
    exact Finset.mem_erase.mpr ⟨fun heq => hnotBad (heq ▸ hpBad), Finset.mem_univ p⟩
  have huniv_card : (Finset.univ : Finset (↥Kset → Bool)).card = 2 ^ (m - g + 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    exact congrArg (2 ^ ·) (card_keepSet hg hblock hiMax_block P)
  have hcard_lt : Param₃.card < 2 ^ (m - g + 1) := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ pBad), huniv_card] at h1
    have hpos : 0 < 2 ^ (m - g + 1) := Nat.pow_pos (by omega)
    omega
  exact lt_of_le_of_lt hle hcard_lt

private def revAffine (m : ℕ) : (Fin m → ℝ) →ᵃ[ℝ] (Fin m → ℝ) where
  toFun x i := 1 - x i
  linear := -LinearMap.id
  map_vadd' p v := by
    ext i
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.neg_apply, LinearMap.id_apply, Pi.neg_apply]
    ring

private lemma revAffine_involutive (m : ℕ) (x : Fin m → ℝ) :
    revAffine m (revAffine m x) = x := by
  ext i
  simp only [revAffine, AffineMap.coe_mk]
  ring

private lemma revAffine_injective (m : ℕ) : Function.Injective (revAffine m) := by
  intro x y h
  rw [← revAffine_involutive m x, ← revAffine_involutive m y, h]

private lemma blockSum_revAffine {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ)
    (b : Fin g → ℝ) (j : Fin g) (x : Fin m → ℝ) :
    blockSum block a (fun l => -(b l + ∑ i ∈ blockSet block l, a i)) j (revAffine m x) =
      -blockSum block a b j x := by
  simp only [blockSum_eq, revAffine, AffineMap.coe_mk, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

private lemma revAffine_image_commonValueSection
    {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ) :
    revAffine m '' commonValueSection block a b =
      commonValueSection block a (fun l => -(b l + ∑ i ∈ blockSet block l, a i)) := by
  let b' : Fin g → ℝ := fun l => -(b l + ∑ i ∈ blockSet block l, a i)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · intro i
      have hxi := hx.1 i
      simp only [revAffine, AffineMap.coe_mk, Set.mem_Icc]
      exact ⟨by linarith [hxi.2], by linarith [hxi.1]⟩
    · intro j₁ j₂
      rw [blockSum_revAffine, blockSum_revAffine, hx.2 j₁ j₂]
  · intro hy
    refine ⟨revAffine m y, ⟨?_, ?_⟩, revAffine_involutive m y⟩
    · intro i
      have hyi := hy.1 i
      simp only [revAffine, AffineMap.coe_mk, Set.mem_Icc]
      exact ⟨by linarith [hyi.2], by linarith [hyi.1]⟩
    · intro j₁ j₂
      have h1 := blockSum_revAffine block a b j₁ (revAffine m y)
      have h2 := blockSum_revAffine block a b j₂ (revAffine m y)
      rw [revAffine_involutive m y] at h1 h2
      have := hy.2 j₁ j₂
      linarith

private lemma attainsEndpoints_rev
    {m g : ℕ} (block : Fin m → Fin g) (a : Fin m → ℝ) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b)) :
    AttainsEndpoints (commonValueSection block a (fun l => -(b l + ∑ i ∈ blockSet block l, a i))) := by
  rw [← revAffine_image_commonValueSection]
  intro i
  constructor
  · obtain ⟨x1, hx1, hxi1⟩ := (hEnd i).2
    refine ⟨revAffine m x1, ⟨x1, hx1, rfl⟩, ?_⟩
    simp [revAffine, hxi1]
  · obtain ⟨x0, hx0, hxi0⟩ := (hEnd i).1
    refine ⟨revAffine m x0, ⟨x0, hx0, rfl⟩, ?_⟩
    simp [revAffine, hxi0]

private lemma isParallelotope_case5
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (iMax : Fin g → Fin m) (hiMax_mem : ∀ j, iMax j ∈ blockSet block j)
    (P : Fin g) (L U : ℝ)
    (hbP : b P = L)
    (hUP : b P + ∑ i ∈ blockSet block P, a i = U)
    (hother : ∀ j, j ≠ P →
      L = b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i ∧ U = b j + a (iMax j)) :
    IsParallelotope (commonValueSection block a b) := by
  have hiMax_block : ∀ l, block (iMax l) = l := fun l => (Finset.mem_filter.mp (hiMax_mem l)).2
  let Kset := keepSet block iMax P
  have hKcard : Kset.card = m - g + 1 := card_keepSet hg hblock hiMax_block P
  let σ : ↥Kset ≃ Fin (m - g + 1) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hKcard)
  let evalKeep : (Fin (m - g + 1) → ℝ) → Fin m → ℝ :=
    fun z i => if hi : i ∈ Kset then z (σ ⟨i, hi⟩) else 0
  have heval_add : ∀ z₁ z₂ i, evalKeep (z₁ + z₂) i = evalKeep z₁ i + evalKeep z₂ i := by
    intro z₁ z₂ i
    by_cases hi : i ∈ Kset <;> simp [evalKeep, hi]
  have heval_smul : ∀ (r : ℝ) z i, evalKeep (r • z) i = r * evalKeep z i := by
    intro r z i
    by_cases hi : i ∈ Kset <;> simp [evalKeep, hi]
  let linMap : (Fin (m - g + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z i =>
        if hi : i ∈ Kset then z (σ ⟨i, hi⟩)
        else
          ((∑ k ∈ blockSet block P, a k * evalKeep z k) -
           (∑ k ∈ (blockSet block (block i)).erase (iMax (block i)), a k * evalKeep z k)) /
            a (iMax (block i))
      map_add' := fun z₁ z₂ => by
        ext i
        by_cases hi : i ∈ Kset
        · simp [dif_pos hi]
        · simp only [dif_neg hi, Pi.add_apply, heval_add, mul_add, Finset.sum_add_distrib]
          ring
      map_smul' := fun r z => by
        ext i
        by_cases hi : i ∈ Kset
        · simp [dif_pos hi]
        · simp only [dif_neg hi, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, heval_smul]
          have h1 :
              ∑ k ∈ blockSet block P, a k * (r * evalKeep z k) =
                r * ∑ k ∈ blockSet block P, a k * evalKeep z k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          have h2 :
              ∑ k ∈ (blockSet block (block i)).erase (iMax (block i)), a k * (r * evalKeep z k) =
                r * ∑ k ∈ (blockSet block (block i)).erase (iMax (block i)), a k * evalKeep z k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
          rw [h1, h2]
          ring }
  let shift : Fin m → ℝ := fun i =>
    if i ∈ Kset then 0 else (b P - b (block i)) / a (iMax (block i))
  let e : (Fin (m - g + 1) → ℝ) →ᵃ[ℝ] (Fin m → ℝ) :=
    { toFun := fun z => linMap z + shift
      linear := linMap
      map_vadd' := fun p v => by
        ext i
        simp only [vadd_eq_add, map_add, Pi.add_apply]
        ring }
  have he_mem : ∀ z {i : Fin m} (hi : i ∈ Kset), e z i = z (σ ⟨i, hi⟩) := by
    intro z i hi
    simp [e, linMap, shift, dif_pos hi, hi]
  have he_notMem : ∀ z {i : Fin m} (hi : i ∉ Kset),
      e z i =
        ((b P + ∑ k ∈ blockSet block P, a k * evalKeep z k) -
         (b (block i) +
           ∑ k ∈ (blockSet block (block i)).erase (iMax (block i)), a k * evalKeep z k)) /
          a (iMax (block i)) := by
    intro z i hi
    simp only [e, AffineMap.coe_mk, Pi.add_apply, linMap, LinearMap.coe_mk, AddHom.coe_mk, shift,
      dif_neg hi, if_neg hi]
    ring
  have he_inj : Function.Injective e := by
    intro z₁ z₂ h
    ext k
    have h1 := congrFun h (σ.symm k).1
    rw [he_mem z₁ (σ.symm k).2, he_mem z₂ (σ.symm k).2] at h1
    simpa using h1
  have he_img : e '' unitCube (m - g + 1) = commonValueSection block a b := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      let t := b P + ∑ k ∈ blockSet block P, a k * evalKeep z k
      have heval_Icc : ∀ k ∈ Kset, evalKeep z k ∈ Set.Icc (0 : ℝ) 1 := by
        intro k hk
        simpa [evalKeep, dif_pos hk] using hz (σ ⟨k, hk⟩)
      have ht_lo : L ≤ t := by
        dsimp only [t]
        rw [← hbP]
        have hnn : 0 ≤ ∑ k ∈ blockSet block P, a k * evalKeep z k :=
          Finset.sum_nonneg fun k hk =>
            mul_nonneg (le_of_lt (ha k)) (heval_Icc k (mem_keepSet_pivot hk)).1
        linarith
      have ht_hi : t ≤ U := by
        dsimp only [t]
        rw [← hUP]
        have hle : ∑ k ∈ blockSet block P, a k * evalKeep z k ≤ ∑ k ∈ blockSet block P, a k :=
          Finset.sum_le_sum fun k hk => by
            have := mul_le_mul_of_nonneg_left (heval_Icc k (mem_keepSet_pivot hk)).2
              (le_of_lt (ha k))
            simpa [mul_one] using this
        linarith
      refine ⟨?_, ?_⟩
      · intro i
        by_cases hi : i ∈ Kset
        · rw [he_mem z hi]
          exact hz (σ ⟨i, hi⟩)
        · obtain ⟨hjP, _⟩ := eq_iMax_of_notMem_keepSet hi
          let j := block i
          let s := b j + ∑ k ∈ (blockSet block j).erase (iMax j), a k * evalKeep z k
          have hs_lo : b j ≤ s := by
            dsimp only [s]
            have hnn : 0 ≤ ∑ k ∈ (blockSet block j).erase (iMax j), a k * evalKeep z k :=
              Finset.sum_nonneg fun k hk =>
                mul_nonneg (le_of_lt (ha k)) (heval_Icc k (mem_keepSet_erase hk)).1
            linarith
          have hs_hi : s ≤ L := by
            dsimp only [s]
            rw [(hother j hjP).1]
            have hle :
                ∑ k ∈ (blockSet block j).erase (iMax j), a k * evalKeep z k ≤
                  ∑ k ∈ (blockSet block j).erase (iMax j), a k :=
              Finset.sum_le_sum fun k hk => by
                have := mul_le_mul_of_nonneg_left (heval_Icc k (mem_keepSet_erase hk)).2
                  (le_of_lt (ha k))
                simpa [mul_one] using this
            linarith
          have he_eq : e z i = (t - s) / a (iMax j) := he_notMem z hi
          rw [he_eq]
          constructor
          · exact div_nonneg (by linarith) (le_of_lt (ha (iMax j)))
          · rw [div_le_one (ha (iMax j))]
            have hUj := (hother j hjP).2
            linarith
      · have hblock_eq : ∀ j : Fin g, blockSum block a b j (e z) = t := by
          intro j
          by_cases hjP : j = P
          · subst j
            dsimp only [t]
            rw [blockSum_eq]
            congr 1
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkeep : k ∈ Kset := mem_keepSet_pivot hk
            rw [he_mem z hkeep]
            simp [evalKeep, dif_pos hkeep]
          · dsimp only [t]
            rw [blockSum_eq,
                ← Finset.add_sum_erase (blockSet block j) (fun k => a k * e z k) (hiMax_mem j)]
            have hnot : iMax j ∉ Kset := iMax_notMem_keepSet hiMax_block hjP
            have hrest :
                ∑ k ∈ (blockSet block j).erase (iMax j), a k * e z k =
                  ∑ k ∈ (blockSet block j).erase (iMax j), a k * evalKeep z k := by
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkeep : k ∈ Kset := mem_keepSet_erase hk
              rw [he_mem z hkeep]
              simp [evalKeep, dif_pos hkeep]
            rw [hrest, he_notMem z hnot, hiMax_block j, mul_div_self_cancel (ne_of_gt (ha (iMax j)))]
            ring
        intro j₁ j₂
        rw [hblock_eq j₁, hblock_eq j₂]
    · intro hx
      let z : Fin (m - g + 1) → ℝ := fun k => x (σ.symm k).1
      have hz : z ∈ unitCube (m - g + 1) := fun k => hx.1 (σ.symm k).1
      have heval_eq : ∀ k ∈ Kset, evalKeep z k = x k := by
        intro k hk
        simp [evalKeep, dif_pos hk, z]
      refine ⟨z, hz, ?_⟩
      ext i
      by_cases hi : i ∈ Kset
      · rw [he_mem z hi]
        simp [z]
      · obtain ⟨hjP, hi_eq⟩ := eq_iMax_of_notMem_keepSet hi
        let j := block i
        rw [he_notMem z hi]
        have hsumP :
            ∑ k ∈ blockSet block P, a k * evalKeep z k = ∑ k ∈ blockSet block P, a k * x k :=
          Finset.sum_congr rfl fun k hk => by rw [heval_eq k (mem_keepSet_pivot hk)]
        have hsumR :
            ∑ k ∈ (blockSet block j).erase (iMax j), a k * evalKeep z k =
              ∑ k ∈ (blockSet block j).erase (iMax j), a k * x k :=
          Finset.sum_congr rfl fun k hk => by rw [heval_eq k (mem_keepSet_erase hk)]
        change ((b P + ∑ k ∈ blockSet block P, a k * evalKeep z k) -
          (b j + ∑ k ∈ (blockSet block j).erase (iMax j), a k * evalKeep z k)) / a (iMax j) = x i
        rw [hsumP, hsumR, div_eq_iff (ne_of_gt (ha (iMax j)))]
        have hbal := hx.2 j P
        rw [blockSum_eq, blockSum_eq,
            ← Finset.add_sum_erase (blockSet block j) (fun k => a k * x k) (hiMax_mem j)] at hbal
        have hxi : x i = x (iMax j) := congrArg x hi_eq
        rw [hxi, mul_comm (x (iMax j)) (a (iMax j))]
        linarith
  rw [← he_img]
  exact (isParallelotope_image_of_injOn e he_inj.injOn).mpr (isParallelotope_unitCube (m - g + 1))

end ClassicalConstructions

/-- Proof of Theorem 1.2 (`\label{blocks}`): for a common-value disjoint-block cube section
on `g ≥ 1` nonempty blocks with positive weights where every coordinate attains both `0` and `1`,
`affineDim K = m - g + 1` and `I(K) ≤ 2^(m - g + 1)`, with equality iff `K` is a parallelotope. -/
theorem theorem_1_2_proof
    {m g : ℕ} (hg : 1 ≤ g) (block : Fin m → Fin g) (hblock : Function.Surjective block)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (b : Fin g → ℝ)
    (hEnd : AttainsEndpoints (commonValueSection block a b)) :
    affineDim (commonValueSection block a b) = m - g + 1 ∧
      illuminationNumber (commonValueSection block a b) ≤ 2 ^ (m - g + 1) ∧
      (illuminationNumber (commonValueSection block a b) = 2 ^ (m - g + 1) ↔
        IsParallelotope (commonValueSection block a b)) := by
  classical
  obtain ⟨hbody, hdim⟩ := isConvexBody_and_affineDim hg block hblock a ha b hEnd
  let j₀ : Fin g := ⟨0, hg⟩
  -- Pick maximum-weight index iMax j in each block j
  let iMax : Fin g → Fin m := fun j =>
    Classical.choose (Finset.exists_max_image (blockSet block j) a (blockSet_nonempty hblock j))
  have hiMax_spec : ∀ j, iMax j ∈ blockSet block j ∧ ∀ i ∈ blockSet block j, a i ≤ a (iMax j) :=
    fun j => Classical.choose_spec
      (Finset.exists_max_image (blockSet block j) a (blockSet_nonempty hblock j))
  have hiMax_mem : ∀ j, iMax j ∈ blockSet block j := fun j => (hiMax_spec j).1
  have hiMax_max : ∀ j, ∀ i ∈ blockSet block j, a i ≤ a (iMax j) := fun j => (hiMax_spec j).2
  -- Pick pivot block P minimizing M_j = a (iMax j)
  obtain ⟨P, _, hP_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin g)) (fun j => a (iMax j))
      ⟨j₀, Finset.mem_univ j₀⟩
  have hP_min' : ∀ j, a (iMax P) ≤ a (iMax j) := fun j => hP_min j (Finset.mem_univ j)
  -- Common feasible interval [L, U]
  obtain ⟨xL, hxL_mem, hxL_min⟩ :=
    hbody.2.1.exists_isMinOn hbody.2.2 (continuous_blockSum block a b P).continuousOn
  obtain ⟨xU, hxU_mem, hxU_max⟩ :=
    hbody.2.1.exists_isMaxOn hbody.2.2 (continuous_blockSum block a b P).continuousOn
  let L : ℝ := blockSum block a b P xL
  let U : ℝ := blockSum block a b P xU
  have hL_le : ∀ x ∈ commonValueSection block a b, L ≤ blockSum block a b P x :=
    fun x hx => hxL_min hx
  have hU_ge : ∀ x ∈ commonValueSection block a b, blockSum block a b P x ≤ U :=
    fun x hx => hxU_max hx
  -- Endpoint inequalities for every block j
  have hb_le_L : ∀ j, b j ≤ L := by
    intro j
    have hEq : L = blockSum block a b j xL := hxL_mem.2 P j
    rw [hEq, blockSum_eq]
    have hnn : 0 ≤ ∑ i ∈ blockSet block j, a i * xL i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (ha i)) (hxL_mem.1 i).1
    linarith
  have hL_le_bW : ∀ j, L ≤ b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i := by
    intro j
    obtain ⟨x0, hx0_mem, hx0_eq⟩ := (hEnd (iMax j)).1
    have h1 : L ≤ blockSum block a b j x0 := by
      rw [hx0_mem.2 j P]
      exact hL_le x0 hx0_mem
    rw [blockSum_eq,
        ← Finset.add_sum_erase (blockSet block j) (fun i => a i * x0 i) (hiMax_mem j),
        hx0_eq, mul_zero, zero_add] at h1
    have hle :
        ∑ i ∈ (blockSet block j).erase (iMax j), a i * x0 i ≤
          ∑ i ∈ (blockSet block j).erase (iMax j), a i :=
      Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (hx0_mem.1 i).2 (le_of_lt (ha i))
        simpa [mul_one] using this
    linarith
  have hbM_le_U : ∀ j, b j + a (iMax j) ≤ U := by
    intro j
    obtain ⟨x1, hx1_mem, hx1_eq⟩ := (hEnd (iMax j)).2
    have h1 : blockSum block a b j x1 ≤ U := by
      rw [hx1_mem.2 j P]
      exact hU_ge x1 hx1_mem
    rw [blockSum_eq,
        ← Finset.add_sum_erase (blockSet block j) (fun i => a i * x1 i) (hiMax_mem j),
        hx1_eq, mul_one] at h1
    have hnn : 0 ≤ ∑ i ∈ (blockSet block j).erase (iMax j), a i * x1 i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (ha i)) (hx1_mem.1 i).1
    linarith
  have hU_le_bS : ∀ j, U ≤ b j + ∑ i ∈ blockSet block j, a i := by
    intro j
    have hEq : U = blockSum block a b j xU := hxU_mem.2 P j
    rw [hEq, blockSum_eq]
    have hle : ∑ i ∈ blockSet block j, a i * xU i ≤ ∑ i ∈ blockSet block j, a i :=
      Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (hxU_mem.1 i).2 (le_of_lt (ha i))
        simpa [mul_one] using this
    linarith
  -- Step 4: upper bound I(K) ≤ 2^(m - g + 1)
  have hle : illuminationNumber (commonValueSection block a b) ≤ 2 ^ (m - g + 1) :=
    illuminationNumber_le_two_pow hg block hblock a ha b hEnd iMax hiMax_mem hiMax_max P hP_min'
      L hb_le_L hL_le_bW
  refine ⟨hdim, hle, ?_⟩
  constructor
  · intro heq
    by_contra hnotPar
    have hlt : illuminationNumber (commonValueSection block a b) < 2 ^ (m - g + 1) := by
      -- Reflected data for Cases 2 and 4
      let b' : Fin g → ℝ := fun j => -(b j + ∑ i ∈ blockSet block j, a i)
      have hEnd' : AttainsEndpoints (commonValueSection block a b') :=
        attainsEndpoints_rev block a b hEnd
      have hillum_rev :
          illuminationNumber (commonValueSection block a b') =
            illuminationNumber (commonValueSection block a b) := by
        rw [← revAffine_image_commonValueSection]
        exact illuminationNumber_image_of_injOn (revAffine m) (revAffine_injective m).injOn
      have hL'_le : ∀ y ∈ commonValueSection block a b', -U ≤ blockSum block a b' P y := by
        intro y hy
        rw [← revAffine_image_commonValueSection] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        rw [blockSum_revAffine]
        linarith [hU_ge x hx]
      have hb'_le_L' : ∀ j, b' j ≤ -U := fun j => by
        simp only [b']
        linarith [hU_le_bS j]
      have hL'_le_b'W : ∀ j, -U ≤ b' j + ∑ i ∈ (blockSet block j).erase (iMax j), a i := by
        intro j
        simp only [b']
        have hsplit := Finset.add_sum_erase (blockSet block j) a (hiMax_mem j)
        linarith [hbM_le_U j]
      by_cases h1 : b P < L
      · exact illuminationNumber_lt_case1 hg block hblock a ha b hEnd iMax hiMax_mem hiMax_max
          P hP_min' L hL_le hb_le_L hL_le_bW h1
      · by_cases h2 : U < b P + ∑ i ∈ blockSet block P, a i
        · rw [← hillum_rev]
          exact illuminationNumber_lt_case1 hg block hblock a ha b' hEnd' iMax hiMax_mem hiMax_max
            P hP_min' (-U) hL'_le hb'_le_L' hL'_le_b'W (by simp only [b']; linarith)
        · have hbP : b P = L := le_antisymm (hb_le_L P) (not_lt.mp h1)
          have hUP : b P + ∑ i ∈ blockSet block P, a i = U :=
            le_antisymm (not_lt.mp h2) (hU_le_bS P)
          by_cases h3 : ∃ j, j ≠ P ∧ L < b j + ∑ i ∈ (blockSet block j).erase (iMax j), a i
          · obtain ⟨jstar, hjstar_ne, hjstar_lt⟩ := h3
            exact illuminationNumber_lt_case3 hg block hblock a ha b hEnd iMax hiMax_mem hiMax_max
              P hP_min' L hL_le hb_le_L hL_le_bW hbP hjstar_ne hjstar_lt
          · by_cases h4 : ∃ j, j ≠ P ∧ b j + a (iMax j) < U
            · obtain ⟨jstar, hjstar_ne, hjstar_lt⟩ := h4
              rw [← hillum_rev]
              have hb'P : b' P = -U := by simp only [b']; linarith
              have hjstar_lt' :
                  -U < b' jstar + ∑ i ∈ (blockSet block jstar).erase (iMax jstar), a i := by
                simp only [b']
                have hsplit := Finset.add_sum_erase (blockSet block jstar) a (hiMax_mem jstar)
                linarith
              exact illuminationNumber_lt_case3 hg block hblock a ha b' hEnd' iMax hiMax_mem
                hiMax_max P hP_min' (-U) hL'_le hb'_le_L' hL'_le_b'W hb'P hjstar_ne hjstar_lt'
            · exfalso
              apply hnotPar
              refine isParallelotope_case5 hg block hblock a ha b iMax hiMax_mem P L U hbP hUP ?_
              intro j hj
              constructor
              · refine le_antisymm (hL_le_bW j) ?_
                by_contra hlt
                exact h3 ⟨j, hj, not_le.mp hlt⟩
              · refine le_antisymm ?_ (hbM_le_U j)
                by_contra hlt
                exact h4 ⟨j, hj, not_le.mp hlt⟩
    omega
  · intro hPar
    rw [illuminationNumber_of_isParallelotope hPar, hdim]

end SlabsIllumination
