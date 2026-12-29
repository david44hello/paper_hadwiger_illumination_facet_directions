-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.CubeSections

/-!
# Section 5: A Convex Set of Admissible Sums (Theorem 1.5)
-/

@[expose] public section

namespace SlabsIllumination

private def blockWeight {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) (j : Fin g) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i

private lemma one_le_blockWeight {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a) (j : Fin g) :
    1 ≤ blockWeight block a j := by
  obtain ⟨i₀, hi₀b, hi₀a⟩ := (ha.2 j).1
  rw [← hi₀a]
  exact Finset.single_le_sum (fun i _ => (ha.1 i).le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀b⟩)

private lemma blockWeight_pos {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a) (j : Fin g) :
    0 < blockWeight block a j :=
  lt_of_lt_of_le zero_lt_one (one_le_blockWeight ha j)

private lemma blockSumMap_div_blockWeight {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a) (y : Fin g → ℝ) :
    blockSumMap block a (fun i => y (block i) / blockWeight block a (block i)) = y := by
  ext j
  change ∑ i ∈ Finset.univ.filter (fun i => block i = j),
      a i * (y (block i) / blockWeight block a (block i)) = y j
  have hcongr :
      ∑ i ∈ Finset.univ.filter (fun i => block i = j),
        a i * (y (block i) / blockWeight block a (block i)) =
      ∑ i ∈ Finset.univ.filter (fun i => block i = j),
        a i * (y j / blockWeight block a j) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  have hWne : blockWeight block a j ≠ 0 := ne_of_gt (blockWeight_pos ha j)
  rw [hcongr, ← Finset.sum_mul]
  change blockWeight block a j * (y j / blockWeight block a j) = y j
  rw [show blockWeight block a j * (y j / blockWeight block a j) =
      y j * (blockWeight block a j / blockWeight block a j) by ring,
    div_self hWne, mul_one]

private lemma blockSumBox_eq_pi {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a) :
    blockSumBox block a = Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (blockWeight block a j)) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ j _
    refine ⟨?_, ?_⟩
    · change 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ha.1 i).le (hx i).1
    · change ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i ≤
        ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : a i * x i ≤ a i * 1 := mul_le_mul_of_nonneg_left (hx i).2 (ha.1 i).le
      linarith
  · intro hy
    refine ⟨fun i => y (block i) / blockWeight block a (block i), ?_,
      blockSumMap_div_blockWeight ha y⟩
    intro i
    have hWpos := blockWeight_pos ha (block i)
    have hyi := hy (block i) (Set.mem_univ _)
    exact ⟨div_nonneg hyi.1 hWpos.le, (div_le_one hWpos).mpr hyi.2⟩

private lemma continuous_blockSumMap {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) :
    Continuous (blockSumMap block a) :=
  LinearMap.continuous_of_finiteDimensional (blockSumMap block a)

private lemma exists_center_properties {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {Y : Set (Fin g → ℝ)} (hYQ : Y ⊆ blockSumBox block a)
    (hYcube : ContainsUnitCubeTranslate Y) :
    ∃ c : Fin g → ℝ,
      (∀ j, 1 / 2 ≤ c j ∧ c j ≤ blockWeight block a j - 1 / 2) ∧
      {y : Fin g → ℝ | ∀ j, |y j - c j| < 1 / 2} ⊆ interior Y := by
  obtain ⟨t₀, ht₀⟩ := hYcube
  refine ⟨fun j => t₀ j + 1 / 2, ?_, ?_⟩
  · intro j
    have ht₀_mem : t₀ ∈ blockSumBox block a := by
      apply hYQ
      apply ht₀
      refine ⟨0, fun i => ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp
    have ht₁_mem : t₀ + (fun _ => (1 : ℝ)) ∈ blockSumBox block a := by
      apply hYQ
      apply ht₀
      exact ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, rfl⟩
    rw [blockSumBox_eq_pi ha] at ht₀_mem ht₁_mem
    have h0 := (ht₀_mem j (Set.mem_univ j)).1
    have h1 := (ht₁_mem j (Set.mem_univ j)).2
    simp only [Pi.add_apply] at h1
    constructor <;> linarith
  · have hopen : IsOpen {y : Fin g → ℝ | ∀ j, |y j - (t₀ j + 1 / 2)| < 1 / 2} := by
      have heq : {y : Fin g → ℝ | ∀ j, |y j - (t₀ j + 1 / 2)| < 1 / 2} =
          ⋂ j : Fin g, {y : Fin g → ℝ | |y j - (t₀ j + 1 / 2)| < 1 / 2} := by
        ext y; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun j =>
        isOpen_lt (continuous_abs.comp ((continuous_apply j).sub continuous_const)) continuous_const
    refine interior_maximal (fun y hy => ?_) hopen
    apply ht₀
    refine ⟨y - t₀, fun j => ?_, by ext j; simp⟩
    have hj := abs_lt.mp (hy j)
    simp only [Pi.sub_apply]
    constructor <;> linarith

private lemma openCube_inter_preimage_subset_interior {d g : ℕ}
    (block : Fin d → Fin g) (a : Fin d → ℝ) (Y : Set (Fin g → ℝ)) :
    {x : Fin d → ℝ | ∀ i, 0 < x i ∧ x i < 1} ∩ (blockSumMap block a) ⁻¹' (interior Y) ⊆
      interior (convexBlockSection block a Y) := by
  have hopen1 : IsOpen {x : Fin d → ℝ | ∀ i, 0 < x i ∧ x i < 1} := by
    have heq : {x : Fin d → ℝ | ∀ i, 0 < x i ∧ x i < 1} =
        ⋂ i : Fin d, {x : Fin d → ℝ | 0 < x i} ∩ {x : Fin d → ℝ | x i < 1} := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  have hopen2 : IsOpen ((blockSumMap block a) ⁻¹' (interior Y)) :=
    isOpen_interior.preimage (continuous_blockSumMap block a)
  refine interior_maximal ?_ (hopen1.inter hopen2)
  rintro x ⟨hx1, hx2⟩
  exact ⟨fun i => ⟨(hx1 i).1.le, (hx1 i).2.le⟩,
    show blockSumMap block a x ∈ Y from interior_subset hx2⟩

private lemma vectorSpan_eq_top_of_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ interior K) :
    vectorSpan ℝ K = ⊤ := by
  have hnhds : K ∈ nhds x₀ := mem_interior_iff_mem_nhds.mp hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  rw [eq_top_iff]
  intro v _
  by_cases hv : v = 0
  · subst hv; exact Submodule.zero_mem _
  · have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set r : ℝ := ε / (2 * ‖v‖)
    have hrpos : 0 < r := div_pos hε (mul_pos two_pos hvnorm)
    have hmem1 : x₀ ∈ K := interior_subset hx₀
    have hmem2 : x₀ + r • v ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : x₀ + r • v - x₀ = r • v := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hrpos.le]
      have hcalc : r * ‖v‖ = ε / 2 := by
        dsimp only [r]
        have hne : ‖v‖ ≠ 0 := ne_of_gt hvnorm
        rw [show ε / (2 * ‖v‖) * ‖v‖ = (ε / 2) * (‖v‖ / ‖v‖) by ring,
          div_self hne, mul_one]
      linarith
    have hrv : r • v ∈ vectorSpan ℝ K := by
      have h1 : (x₀ + r • v) -ᵥ x₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hmem2 hmem1
      rw [vsub_eq_sub, add_sub_cancel_left] at h1
      exact h1
    have h2 := (vectorSpan ℝ K).smul_mem r⁻¹ hrv
    rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hrpos), one_smul] at h2

private lemma affineSpan_eq_top_of_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ interior K) :
    affineSpan ℝ K = ⊤ := by
  have hvs := vectorSpan_eq_top_of_mem_interior hx₀
  rw [eq_top_iff]
  intro y _
  have hp : x₀ ∈ affineSpan ℝ K := subset_affineSpan ℝ K (interior_subset hx₀)
  have hv : y - x₀ ∈ vectorSpan ℝ K := by rw [hvs]; trivial
  have h1 := add_mem_affineSpan_of_mem_vectorSpan hp hv
  have heq : x₀ + (y - x₀) = y := by abel
  rwa [heq] at h1

private lemma affineDim_eq_of_mem_interior {d : ℕ} {K : Set (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} (hx₀ : x₀ ∈ interior K) :
    affineDim K = d := by
  rw [affineDim, vectorSpan_eq_top_of_mem_interior hx₀, ← vectorSpan_unitCube d]
  exact affineDim_unitCube d

private lemma convexBlockSection_geom {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {Y : Set (Fin g → ℝ)} (hYQ : Y ⊆ blockSumBox block a)
    (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYcube : ContainsUnitCubeTranslate Y) :
    IsConvexBody (convexBlockSection block a Y) ∧
      affineDim (convexBlockSection block a Y) = d ∧
      intrinsicInterior ℝ (convexBlockSection block a Y) =
        interior (convexBlockSection block a Y) := by
  obtain ⟨c, hc, hc_int⟩ := exists_center_properties ha hYQ hYcube
  let xc : Fin d → ℝ := fun i => c (block i) / blockWeight block a (block i)
  have hxc_open : ∀ i, 0 < xc i ∧ xc i < 1 := by
    intro i
    have hWpos := blockWeight_pos ha (block i)
    have hci := hc (block i)
    refine ⟨div_pos (by linarith [hci.1]) hWpos, (div_lt_one hWpos).mpr (by linarith [hci.2])⟩
  have hc_mem_int : c ∈ interior Y := by
    apply hc_int
    intro j
    simp only [sub_self, abs_zero]
    norm_num
  have hxc_int : xc ∈ interior (convexBlockSection block a Y) := by
    apply openCube_inter_preimage_subset_interior block a Y
    refine ⟨hxc_open, ?_⟩
    change blockSumMap block a xc ∈ interior Y
    rw [blockSumMap_div_blockWeight ha c]
    exact hc_mem_int
  have hKconv : Convex ℝ (convexBlockSection block a Y) := by
    refine (isConvexBody_unitCube d).1.inter ?_
    intro x hx y hy s t hs ht hst
    change blockSumMap block a (s • x + t • y) ∈ Y
    rw [map_add, map_smul, map_smul]
    exact hYconv hx hy hs ht hst
  have hKcomp : IsCompact (convexBlockSection block a Y) :=
    (isConvexBody_unitCube d).2.1.inter_right
      (hYcomp.isClosed.preimage (continuous_blockSumMap block a))
  have hKne : (convexBlockSection block a Y).Nonempty := ⟨xc, interior_subset hxc_int⟩
  refine ⟨⟨hKconv, hKcomp, hKne⟩, affineDim_eq_of_mem_interior hxc_int,
    intrinsicInterior_eq_interior_of_top (affineSpan_eq_top_of_mem_interior hxc_int)⟩

private lemma mem_interior_convex_comb {g : ℕ} {Y : Set (Fin g → ℝ)}
    (hYconv : Convex ℝ Y) {y₁ y₂ : Fin g → ℝ}
    (hy₁ : y₁ ∈ Y) (hy₂ : y₂ ∈ interior Y) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) • y₁ + s • y₂ ∈ interior Y := by
  obtain ⟨U, hUY, hUopen, hy₂U⟩ := mem_interior.mp hy₂
  let gs : (Fin g → ℝ) → (Fin g → ℝ) := fun u => s⁻¹ • (u - (1 - s) • y₁)
  have hgs_cont : Continuous gs :=
    (continuous_const_smul s⁻¹).comp (continuous_sub_right ((1 - s) • y₁))
  refine mem_interior.mpr ⟨gs ⁻¹' U, ?_, hUopen.preimage hgs_cont, ?_⟩
  · intro u hu
    have hgu : gs u ∈ Y := hUY hu
    have hu_eq : (1 - s) • y₁ + s • gs u = u := by
      dsimp only [gs]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hs0), one_smul]
      abel
    rw [← hu_eq]
    exact hYconv hy₁ hgu (by linarith) hs0.le (by ring)
  · show gs ((1 - s) • y₁ + s • y₂) ∈ U
    have hcalc : gs ((1 - s) • y₁ + s • y₂) = y₂ := by
      dsimp only [gs]
      have hsub : (1 - s) • y₁ + s • y₂ - (1 - s) • y₁ = s • y₂ := by abel
      rw [hsub, smul_smul, inv_mul_cancel₀ (ne_of_gt hs0), one_smul]
    rwa [hcalc]

private lemma exists_pos_lt_forall {α : Type*} [Fintype α] (δ : α → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ i, s < δ i := by
  classical
  have hind : ∀ S : Finset α, ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ i ∈ S, s < δ i := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_pos, le_rfl, fun _ h => by simp at h⟩
    | @insert a S _ ih =>
      obtain ⟨s, hs0, hs1, hsS⟩ := ih
      refine ⟨min s (δ a / 2), lt_min hs0 (half_pos (hδ a)), (min_le_left _ _).trans hs1, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact (min_le_right _ _).trans_lt (half_lt_self (hδ i))
      · exact (min_le_left _ _).trans_lt (hsS i hiS)
  obtain ⟨s, hs0, hs1, hs⟩ := hind Finset.univ
  exact ⟨s, hs0, hs1, fun i => hs i (Finset.mem_univ i)⟩

private lemma exists_pos_step_openCube {d : ℕ} {x w : Fin d → ℝ} {v : Fin d → Bool}
    (hx : x ∈ unitCube d)
    (hcompat : ∀ i, (x i = 0 → v i = false) ∧ (x i = 1 → v i = true))
    (hinw : IsStrictlyInwardAtCorner v w) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ i, 0 < (x + s • w) i ∧ (x + s • w) i < 1 := by
  have hcoord : ∀ i : Fin d, ∃ δ : ℝ, 0 < δ ∧
      ∀ s : ℝ, 0 < s → s < δ → 0 < x i + s * w i ∧ x i + s * w i < 1 := by
    intro i
    have hxi := hx i
    by_cases h0 : x i = 0
    · have hvf : v i = false := (hcompat i).1 h0
      have hwpos : 0 < w i := by simpa [hvf] using hinw i
      refine ⟨1 / w i, div_pos one_pos hwpos, fun s hs0 hsδ => ?_⟩
      have hsw : s * w i < 1 := (lt_div_iff₀ hwpos).mp hsδ
      have hpos : 0 < s * w i := mul_pos hs0 hwpos
      rw [h0]
      exact ⟨by linarith, by linarith⟩
    · by_cases h1 : x i = 1
      · have hvt : v i = true := (hcompat i).2 h1
        have hwneg : w i < 0 := by simpa [hvt] using hinw i
        have hnwpos : 0 < -w i := neg_pos.mpr hwneg
        refine ⟨1 / (-w i), div_pos one_pos hnwpos, fun s hs0 hsδ => ?_⟩
        have hsw : s * (-w i) < 1 := (lt_div_iff₀ hnwpos).mp hsδ
        have hneg : s * w i < 0 := mul_neg_of_pos_of_neg hs0 hwneg
        rw [h1]
        exact ⟨by linarith, by linarith⟩
      · have hx0 : 0 < x i := lt_of_le_of_ne hxi.1 (Ne.symm h0)
        have hx1 : x i < 1 := lt_of_le_of_ne hxi.2 h1
        have hmpos : 0 < min (x i) (1 - x i) := lt_min hx0 (by linarith)
        have hdpos : 0 < |w i| + 1 := by linarith [abs_nonneg (w i)]
        refine ⟨min (x i) (1 - x i) / (|w i| + 1), div_pos hmpos hdpos, fun s hs0 hsδ => ?_⟩
        have hsm : s * (|w i| + 1) < min (x i) (1 - x i) := (lt_div_iff₀ hdpos).mp hsδ
        have hsabs : s * |w i| < min (x i) (1 - x i) := by
          have : s * |w i| ≤ s * (|w i| + 1) := mul_le_mul_of_nonneg_left (by linarith) hs0.le
          linarith
        have h1' : s * |w i| < x i := lt_of_lt_of_le hsabs (min_le_left _ _)
        have h2' : s * |w i| < 1 - x i := lt_of_lt_of_le hsabs (min_le_right _ _)
        have hw1 : -(s * |w i|) ≤ s * w i := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (w i)) hs0.le
          linarith
        have hw2 : s * w i ≤ s * |w i| := mul_le_mul_of_nonneg_left (le_abs_self (w i)) hs0.le
        exact ⟨by linarith, by linarith⟩
  choose δ hδpos hδ using hcoord
  obtain ⟨s, hs0, hs1, hsδ⟩ := exists_pos_lt_forall δ hδpos
  refine ⟨s, hs0, hs1, fun i => ?_⟩
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hδ i s hs0 (hsδ i)

private def boxCorner {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (b : Fin g → Bool) : Fin g → ℝ :=
  fun j => if b j then blockWeight block a j else 0

private lemma exists_boxCorner_not_mem {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {Y : Set (Fin g → ℝ)} (hYQ : Y ⊆ blockSumBox block a)
    (hYconv : Convex ℝ Y) (hYne : Y ≠ blockSumBox block a) :
    ∃ b : Fin g → Bool, boxCorner block a b ∉ Y := by
  classical
  by_contra hall
  push_neg at hall
  apply hYne
  refine Set.Subset.antisymm hYQ ?_
  rw [blockSumBox_eq_pi ha]
  have hind : ∀ n : ℕ, ∀ y : Fin g → ℝ,
      (∀ j, y j ∈ Set.Icc (0 : ℝ) (blockWeight block a j)) →
      (∀ j : Fin g, n ≤ j.1 → y j = 0 ∨ y j = blockWeight block a j) →
      y ∈ Y := by
    intro n
    induction n with
    | zero =>
      intro y _ hbin
      let b : Fin g → Bool := fun j => decide (y j = blockWeight block a j)
      have hyb : y = boxCorner block a b := by
        ext j
        dsimp only [boxCorner, b]
        rcases hbin j (Nat.zero_le _) with h0 | hW
        · have hne : y j ≠ blockWeight block a j := by
            linarith [blockWeight_pos ha j]
          simp [hne, h0]
        · simp [hW]
      rw [hyb]
      exact hall b
    | succ n ih =>
      intro y hy hbin
      by_cases hng : n < g
      · let j₀ : Fin g := ⟨n, hng⟩
        let y₀ : Fin g → ℝ := Function.update y j₀ 0
        let y₁ : Fin g → ℝ := Function.update y j₀ (blockWeight block a j₀)
        have hWpos := blockWeight_pos ha j₀
        have hy₀ : y₀ ∈ Y := by
          refine ih y₀ (fun j => ?_) (fun j hj => ?_)
          · by_cases hjj : j = j₀
            · subst hjj; simp [y₀, hWpos.le]
            · simp [y₀, hjj, hy j]
          · by_cases hjj : j = j₀
            · subst hjj; left; simp [y₀]
            · have hgt : n + 1 ≤ j.1 := by
                have : j.1 ≠ n := fun h => hjj (Fin.ext h)
                omega
              simpa [y₀, hjj] using hbin j hgt
        have hy₁ : y₁ ∈ Y := by
          refine ih y₁ (fun j => ?_) (fun j hj => ?_)
          · by_cases hjj : j = j₀
            · subst hjj; simp [y₁, hWpos.le]
            · simp [y₁, hjj, hy j]
          · by_cases hjj : j = j₀
            · subst hjj; right; simp [y₁]
            · have hgt : n + 1 ≤ j.1 := by
                have : j.1 ≠ n := fun h => hjj (Fin.ext h)
                omega
              simpa [y₁, hjj] using hbin j hgt
        set t : ℝ := y j₀ / blockWeight block a j₀
        have ht0 : 0 ≤ t := div_nonneg (hy j₀).1 hWpos.le
        have ht1 : t ≤ 1 := (div_le_one hWpos).mpr (hy j₀).2
        have hcomb : (1 - t) • y₀ + t • y₁ = y := by
          ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hjj : j = j₀
          · subst hjj
            simp [y₀, y₁]
            dsimp only [t]
            exact div_mul_cancel₀ (y j₀) (ne_of_gt hWpos)
          · simp [y₀, y₁, hjj]
            ring
        rw [← hcomb]
        exact hYconv hy₀ hy₁ (by linarith) ht0 (by ring)
      · refine ih y hy (fun j hj => ?_)
        have := j.isLt
        exact hbin j (by omega)
  intro y hy
  exact hind g y (fun j => hy j (Set.mem_univ j)) (fun j hj => by have := j.isLt; omega)

private def reflectXLinear {d g : ℕ} (block : Fin d → Fin g) (flip : Fin g → Bool) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun v i := if flip (block i) then -v i else v i
  map_add' u v := by
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' r v := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private def reflectX {d g : ℕ} (block : Fin d → Fin g) (flip : Fin g → Bool) :
    (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) where
  toFun x i := if flip (block i) then 1 - x i else x i
  linear := reflectXLinear block flip
  map_vadd' p v := by
    ext i
    simp only [vadd_eq_add, Pi.add_apply, reflectXLinear, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> ring

private lemma reflectX_involutive {d g : ℕ} (block : Fin d → Fin g) (flip : Fin g → Bool)
    (x : Fin d → ℝ) :
    reflectX block flip (reflectX block flip x) = x := by
  ext i
  change (if flip (block i) then 1 - (if flip (block i) then 1 - x i else x i)
    else (if flip (block i) then 1 - x i else x i)) = x i
  split_ifs <;> ring

private lemma reflectX_injective {d g : ℕ} (block : Fin d → Fin g) (flip : Fin g → Bool) :
    Function.Injective (reflectX block flip) :=
  Function.LeftInverse.injective (reflectX_involutive block flip)

private def reflectY {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ) (flip : Fin g → Bool)
    (y : Fin g → ℝ) : Fin g → ℝ :=
  fun j => if flip j then blockWeight block a j - y j else y j

private lemma reflectY_involutive {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (flip : Fin g → Bool) (y : Fin g → ℝ) :
    reflectY block a flip (reflectY block a flip y) = y := by
  ext j
  dsimp only [reflectY]
  split_ifs <;> ring

private lemma continuous_reflectY {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (flip : Fin g → Bool) :
    Continuous (reflectY block a flip) := by
  refine continuous_pi fun j => ?_
  by_cases hfj : flip j = true
  · have heq : (fun y : Fin g → ℝ => reflectY block a flip y j) =
        fun y => blockWeight block a j - y j := by
      ext y
      simp [reflectY, hfj]
    rw [heq]
    exact Continuous.sub continuous_const (continuous_apply j)
  · have heq : (fun y : Fin g → ℝ => reflectY block a flip y j) =
        fun y => y j := by
      ext y
      simp [reflectY, hfj]
    rw [heq]
    exact continuous_apply j

private lemma convex_image_reflectY {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (flip : Fin g → Bool) {Y : Set (Fin g → ℝ)} (hYconv : Convex ℝ Y) :
    Convex ℝ (reflectY block a flip '' Y) := by
  rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ s t hs ht hst
  refine ⟨s • y₁ + t • y₂, hYconv hy₁ hy₂ hs ht hst, ?_⟩
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, reflectY]
  split_ifs
  · rw [show blockWeight block a j - (s * y₁ j + t * y₂ j) =
        (s + t) * blockWeight block a j - (s * y₁ j + t * y₂ j) by rw [hst, one_mul]]
    ring
  · rfl

private lemma blockSumMap_reflectX {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (flip : Fin g → Bool) (x : Fin d → ℝ) :
    blockSumMap block a (reflectX block flip x) =
      reflectY block a flip (blockSumMap block a x) := by
  ext j
  change (∑ i ∈ Finset.univ.filter (fun i => block i = j),
      a i * (if flip (block i) then 1 - x i else x i)) =
    if flip j then blockWeight block a j -
      ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i
    else ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * x i
  split_ifs with hfj
  · have hcongr :
      ∑ i ∈ Finset.univ.filter (fun i => block i = j),
        a i * (if flip (block i) then 1 - x i else x i) =
      ∑ i ∈ Finset.univ.filter (fun i => block i = j), (a i - a i * x i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, if_pos hfj]
      ring
    rw [hcongr, Finset.sum_sub_distrib, blockWeight]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2, if_neg hfj]

private lemma reflectX_image_convexBlockSection {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (flip : Fin g → Bool) (Y : Set (Fin g → ℝ)) :
    reflectX block flip '' convexBlockSection block a (reflectY block a flip '' Y) =
      convexBlockSection block a Y := by
  ext x
  constructor
  · rintro ⟨x', ⟨hx'cube, hx'Y⟩, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · change (if flip (block i) then 1 - x' i else x' i) ∈ Set.Icc (0 : ℝ) 1
      have hi := hx'cube i
      split_ifs <;> constructor <;> linarith [hi.1, hi.2]
    · change blockSumMap block a (reflectX block flip x') ∈ Y
      rw [blockSumMap_reflectX]
      rcases hx'Y with ⟨y, hy, hy_eq⟩
      rw [← hy_eq, reflectY_involutive]
      exact hy
  · rintro ⟨hxcube, hxY⟩
    refine ⟨reflectX block flip x, ⟨fun i => ?_, ?_⟩, reflectX_involutive block flip x⟩
    · change (if flip (block i) then 1 - x i else x i) ∈ Set.Icc (0 : ℝ) 1
      have hi := hxcube i
      split_ifs <;> constructor <;> linarith [hi.1, hi.2]
    · change blockSumMap block a (reflectX block flip x) ∈ reflectY block a flip '' Y
      rw [blockSumMap_reflectX]
      exact ⟨blockSumMap block a x, hxY, rfl⟩

private lemma exists_gap_of_blockWeight_not_mem {d g : ℕ} (hg : 1 ≤ g)
    {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {Y : Set (Fin g → ℝ)} (hYQ : Y ⊆ blockSumBox block a)
    (hYcomp : IsCompact Y) (hYne : Y.Nonempty)
    (hWnot : blockWeight block a ∉ Y) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ Y, ∃ j : Fin g, y j ≤ blockWeight block a j - ρ := by
  let φ : (Fin g → ℝ) → ℝ := fun y => ∑ j : Fin g, (blockWeight block a j - y j)
  let L : (Fin g → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => ∑ j : Fin g, y j
      map_add' := fun u v => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
  have hφ_eq : φ = fun y => (∑ j : Fin g, blockWeight block a j) - L y := by
    ext y
    change ∑ j : Fin g, (blockWeight block a j - y j) =
      (∑ j : Fin g, blockWeight block a j) - ∑ j : Fin g, y j
    rw [Finset.sum_sub_distrib]
  have hφ_cont : Continuous φ := by
    rw [hφ_eq]
    exact Continuous.sub continuous_const (LinearMap.continuous_of_finiteDimensional L)
  obtain ⟨ymin, hymin, hmin⟩ := hYcomp.exists_isMinOn hYne hφ_cont.continuousOn
  have hymin_box : ymin ∈ Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (blockWeight block a j)) := by
    rw [← blockSumBox_eq_pi ha]
    exact hYQ hymin
  have hφ_pos : 0 < φ ymin := by
    have hne : ymin ≠ blockWeight block a := fun h => hWnot (h ▸ hymin)
    have hex : ∃ j : Fin g, ymin j ≠ blockWeight block a j := by
      by_contra hall
      push_neg at hall
      exact hne (funext hall)
    obtain ⟨j₁, hj₁⟩ := hex
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin g)), 0 ≤ blockWeight block a j - ymin j :=
      fun j _ => sub_nonneg.mpr (hymin_box j (Set.mem_univ j)).2
    have hlt : 0 < blockWeight block a j₁ - ymin j₁ := by
      have := (hymin_box j₁ (Set.mem_univ j₁)).2
      exact sub_pos.mpr (lt_of_le_of_ne this hj₁)
    exact Finset.sum_pos' hle ⟨j₁, Finset.mem_univ j₁, hlt⟩
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hg)
  refine ⟨φ ymin / (g : ℝ), div_pos hφ_pos hg_pos, fun y hy => ?_⟩
  by_contra hall
  push_neg at hall
  have hlt_sum : φ y < ∑ _j : Fin g, (φ ymin / (g : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hg⟩, Finset.mem_univ _⟩ fun j _ => ?_
    linarith [hall j]
  have hsum_const : ∑ _j : Fin g, (φ ymin / (g : ℝ)) = φ ymin := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hgne : (g : ℝ) ≠ 0 := ne_of_gt hg_pos
    rw [show (g : ℝ) * (φ ymin / (g : ℝ)) = φ ymin * ((g : ℝ) / (g : ℝ)) by ring,
      div_self hgne, mul_one]
  have hle_min : φ ymin ≤ φ y := hmin hy
  linarith

private noncomputable def dirVecAt {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (c : Fin g → ℝ) (ε : ℝ) (v : Fin d → Bool) (j : Fin g) (b : Bool) : ℝ :=
  let Bj := Finset.univ.filter (fun k : Fin d => block k = j)
  let B0 := Bj.filter (fun k => v k = false)
  let B1 := Bj.filter (fun k => v k = true)
  let S0 := ∑ k ∈ B0, a k
  let S1 := ∑ k ∈ B1, a k
  let u := blockSumMap block a (cornerVec v) j
  let r := c j - (u + 1 / 2 - ε * (1 + u))
  if B0 = ∅ then r / blockWeight block a j
  else if B1 = ∅ then r / blockWeight block a j
  else cond b ((r - (max r 0 + 1)) / S1) ((max r 0 + 1) / S0)

private noncomputable def dirVec {d g : ℕ} (block : Fin d → Fin g) (a : Fin d → ℝ)
    (c : Fin g → ℝ) (ε : ℝ) (v : Fin d → Bool) (i : Fin d) : ℝ :=
  dirVecAt block a c ε v (block i) (v i)

private lemma dirVec_isStrictlyInward {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {c : Fin g → ℝ} (hc : ∀ j, 1 / 2 ≤ c j ∧ c j ≤ blockWeight block a j - 1 / 2)
    {ε : ℝ} (hε0 : 0 < ε) (hεW : ∀ j, ε * (1 + blockWeight block a j) < 1 / 2)
    (v : Fin d → Bool) :
    IsStrictlyInwardAtCorner v (dirVec block a c ε v) := by
  intro i
  set j := block i
  let Bj := Finset.univ.filter (fun k : Fin d => block k = j)
  let B0 := Bj.filter (fun k => v k = false)
  let B1 := Bj.filter (fun k => v k = true)
  have hiBj : i ∈ Bj := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hWpos := blockWeight_pos ha j
  cases hvi : v i
  · have hiB0 : i ∈ B0 := Finset.mem_filter.mpr ⟨hiBj, hvi⟩
    have hB0ne : B0 ≠ ∅ := Finset.ne_empty_of_mem hiB0
    have hgoal : 0 < dirVecAt block a c ε v j false := by
      by_cases hB1 : B1 = ∅
      · have hval : dirVecAt block a c ε v j false =
            (c j - (blockSumMap block a (cornerVec v) j + 1 / 2 -
              ε * (1 + blockSumMap block a (cornerVec v) j))) / blockWeight block a j := by
          dsimp only [dirVecAt]
          exact (if_neg hB0ne).trans (if_pos hB1)
        rw [hval]
        have hu0 : blockSumMap block a (cornerVec v) j = 0 := by
          change ∑ k ∈ Bj, a k * (if v k then 1 else 0) = 0
          refine Finset.sum_eq_zero fun k hk => ?_
          have hvk : v k = false := by
            cases h : v k
            · rfl
            · exfalso
              have hkB1 : k ∈ B1 := Finset.mem_filter.mpr ⟨hk, h⟩
              simp [hB1] at hkB1
          simp [hvk]
        rw [hu0]
        exact div_pos (by linarith [(hc j).1, hε0]) hWpos
      · let r := c j - (blockSumMap block a (cornerVec v) j + 1 / 2 -
          ε * (1 + blockSumMap block a (cornerVec v) j))
        have hval : dirVecAt block a c ε v j false =
            (max r 0 + 1) / (∑ k ∈ B0, a k) := by
          dsimp only [dirVecAt]
          exact (if_neg hB0ne).trans (if_neg hB1)
        rw [hval]
        have hS0pos : 0 < ∑ k ∈ B0, a k := Finset.sum_pos (fun k _ => ha.1 k) ⟨i, hiB0⟩
        have hr : (0 : ℝ) ≤ max r 0 := le_max_right r 0
        exact div_pos (by linarith) hS0pos
    simpa [dirVec, j, hvi] using hgoal
  · have hiB1 : i ∈ B1 := Finset.mem_filter.mpr ⟨hiBj, hvi⟩
    have hB1ne : B1 ≠ ∅ := Finset.ne_empty_of_mem hiB1
    have hgoal : dirVecAt block a c ε v j true < 0 := by
      by_cases hB0 : B0 = ∅
      · have hval : dirVecAt block a c ε v j true =
            (c j - (blockSumMap block a (cornerVec v) j + 1 / 2 -
              ε * (1 + blockSumMap block a (cornerVec v) j))) / blockWeight block a j := by
          dsimp only [dirVecAt]
          exact if_pos hB0
        rw [hval]
        have huW : blockSumMap block a (cornerVec v) j = blockWeight block a j := by
          change ∑ k ∈ Bj, a k * (if v k then 1 else 0) = ∑ k ∈ Bj, a k
          refine Finset.sum_congr rfl fun k hk => ?_
          have hvk : v k = true := by
            cases h : v k
            · exfalso
              have hkB0 : k ∈ B0 := Finset.mem_filter.mpr ⟨hk, h⟩
              simp [hB0] at hkB0
            · rfl
          simp [hvk]
        rw [huW]
        exact (div_lt_iff₀ hWpos).mpr (by linarith [(hc j).2, hεW j])
      · let r := c j - (blockSumMap block a (cornerVec v) j + 1 / 2 -
          ε * (1 + blockSumMap block a (cornerVec v) j))
        have hval : dirVecAt block a c ε v j true =
            (r - (max r 0 + 1)) / (∑ k ∈ B1, a k) := by
          dsimp only [dirVecAt]
          exact (if_neg hB0).trans (if_neg hB1ne)
        rw [hval]
        have hS1pos : 0 < ∑ k ∈ B1, a k := Finset.sum_pos (fun k _ => ha.1 k) ⟨i, hiB1⟩
        have hr : r ≤ max r 0 := le_max_left r 0
        exact (div_lt_iff₀ hS1pos).mpr (by linarith)
    simpa [dirVec, j, hvi] using hgoal

private lemma blockSumMap_dirVec {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    (c : Fin g → ℝ) (ε : ℝ) (v : Fin d → Bool) (j : Fin g) :
    blockSumMap block a (dirVec block a c ε v) j =
      c j - (blockSumMap block a (cornerVec v) j + 1 / 2 -
        ε * (1 + blockSumMap block a (cornerVec v) j)) := by
  let Bj := Finset.univ.filter (fun k : Fin d => block k = j)
  let B0 := Bj.filter (fun k => v k = false)
  let B1 := Bj.filter (fun k => v k = true)
  let S0 := ∑ k ∈ B0, a k
  let S1 := ∑ k ∈ B1, a k
  let u := blockSumMap block a (cornerVec v) j
  let r := c j - (u + 1 / 2 - ε * (1 + u))
  have hsum_eq : blockSumMap block a (dirVec block a c ε v) j =
      ∑ k ∈ Bj, a k * dirVecAt block a c ε v j (v k) := by
    change ∑ k ∈ Bj, a k * dirVec block a c ε v k =
      ∑ k ∈ Bj, a k * dirVecAt block a c ε v j (v k)
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [dirVec, (Finset.mem_filter.mp hk).2]
  rw [hsum_eq]
  change ∑ k ∈ Bj, a k * dirVecAt block a c ε v j (v k) = r
  have hWne : blockWeight block a j ≠ 0 := ne_of_gt (blockWeight_pos ha j)
  by_cases hB0 : B0 = ∅
  · have hcongr : ∑ k ∈ Bj, a k * dirVecAt block a c ε v j (v k) =
        ∑ k ∈ Bj, a k * (r / blockWeight block a j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      dsimp only [dirVecAt]
      exact if_pos hB0
    rw [hcongr, ← Finset.sum_mul]
    change blockWeight block a j * (r / blockWeight block a j) = r
    rw [show blockWeight block a j * (r / blockWeight block a j) =
        r * (blockWeight block a j / blockWeight block a j) by ring, div_self hWne, mul_one]
  · by_cases hB1 : B1 = ∅
    · have hcongr : ∑ k ∈ Bj, a k * dirVecAt block a c ε v j (v k) =
          ∑ k ∈ Bj, a k * (r / blockWeight block a j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        dsimp only [dirVecAt]
        exact (if_neg hB0).trans (if_pos hB1)
      rw [hcongr, ← Finset.sum_mul]
      change blockWeight block a j * (r / blockWeight block a j) = r
      rw [show blockWeight block a j * (r / blockWeight block a j) =
          r * (blockWeight block a j / blockWeight block a j) by ring, div_self hWne, mul_one]
    · have hS0pos : 0 < S0 :=
        Finset.sum_pos (fun k _ => ha.1 k) (Finset.nonempty_iff_ne_empty.mpr hB0)
      have hS1pos : 0 < S1 :=
        Finset.sum_pos (fun k _ => ha.1 k) (Finset.nonempty_iff_ne_empty.mpr hB1)
      have hS0ne : S0 ≠ 0 := ne_of_gt hS0pos
      have hS1ne : S1 ≠ 0 := ne_of_gt hS1pos
      rw [← Finset.sum_filter_add_sum_filter_not Bj (fun k => v k = true)]
      have hnot_eq : Bj.filter (fun k => ¬v k = true) = B0 := by
        ext k; simp [B0]
      rw [hnot_eq]
      have hsum1 : ∑ k ∈ B1, a k * dirVecAt block a c ε v j (v k) =
          ∑ k ∈ B1, a k * ((r - (max r 0 + 1)) / S1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hvk : v k = true := (Finset.mem_filter.mp hk).2
        congr 1
        rw [hvk]
        dsimp only [dirVecAt]
        exact (if_neg hB0).trans (if_neg hB1)
      have hsum0 : ∑ k ∈ B0, a k * dirVecAt block a c ε v j (v k) =
          ∑ k ∈ B0, a k * ((max r 0 + 1) / S0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hvk : v k = false := (Finset.mem_filter.mp hk).2
        congr 1
        rw [hvk]
        dsimp only [dirVecAt]
        exact (if_neg hB0).trans (if_neg hB1)
      rw [hsum1, hsum0, ← Finset.sum_mul, ← Finset.sum_mul]
      change S1 * ((r - (max r 0 + 1)) / S1) + S0 * ((max r 0 + 1) / S0) = r
      have h1 : S1 * ((r - (max r 0 + 1)) / S1) = r - (max r 0 + 1) := by
        rw [show S1 * ((r - (max r 0 + 1)) / S1) = (r - (max r 0 + 1)) * (S1 / S1) by ring,
          div_self hS1ne, mul_one]
      have h0 : S0 * ((max r 0 + 1) / S0) = max r 0 + 1 := by
        rw [show S0 * ((max r 0 + 1) / S0) = (max r 0 + 1) * (S0 / S0) by ring,
          div_self hS0ne, mul_one]
      rw [h1, h0]
      ring

private lemma exists_block_word_approx {d g : ℕ} {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {ε : ℝ} (hε0 : 0 < ε) (hεW : ∀ j, ε * (1 + blockWeight block a j) < 1 / 2)
    {x : Fin d → ℝ} (hx : x ∈ unitCube d) (j : Fin g) :
    ∃ vj : Fin d → Bool,
      (∀ i, block i = j → (x i = 0 → vj i = false) ∧ (x i = 1 → vj i = true)) ∧
      let u := blockSumMap block a (cornerVec vj) j
      (u + 1 / 2 - ε * (1 + u)) - 1 / 2 < blockSumMap block a x j ∧
      blockSumMap block a x j < (u + 1 / 2 - ε * (1 + u)) + 1 / 2 := by
  classical
  let Bj : Finset (Fin d) := Finset.univ.filter (fun i => block i = j)
  let Fixed1 : Finset (Fin d) := Bj.filter (fun i => x i = 1)
  let Frac : Finset (Fin d) := Bj.filter (fun i => 0 < x i ∧ x i < 1)
  let wt : Finset (Fin d) → ℝ := fun S => ∑ i ∈ Fixed1, a i + ∑ i ∈ S, a i
  let h : ℝ → ℝ := fun u => u + 1 / 2 - ε * (1 + u)
  let t : ℝ := blockSumMap block a x j
  have hdisj : Disjoint Fixed1 Frac := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : x i = 1 := (Finset.mem_filter.mp hi1).2
    have h2 : x i < 1 := (Finset.mem_filter.mp hi2).2.2
    linarith
  have hwt_nonneg : ∀ S : Finset (Fin d), 0 ≤ wt S := fun S =>
    add_nonneg (Finset.sum_nonneg fun i _ => (ha.1 i).le)
      (Finset.sum_nonneg fun i _ => (ha.1 i).le)
  have hwt_le_W : ∀ S : Finset (Fin d), S ⊆ Frac → wt S ≤ blockWeight block a j := by
    intro S hS
    have hdisjS : Disjoint Fixed1 S := hdisj.mono_right hS
    have hsub : Fixed1 ∪ S ⊆ Bj := Finset.union_subset (Finset.filter_subset _ _)
      (hS.trans (Finset.filter_subset _ _))
    dsimp only [wt, blockWeight]
    rw [← Finset.sum_union hdisjS]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (ha.1 i).le
  have hwt_empty_le : wt ∅ ≤ t := by
    dsimp only [wt, t]
    simp only [Finset.sum_empty, add_zero]
    have h1 : ∑ i ∈ Fixed1, a i = ∑ i ∈ Fixed1, a i * x i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2, mul_one]
    rw [h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => mul_nonneg (ha.1 i).le (hx i).1
  have ht_le_wt_Frac : t ≤ wt Frac := by
    dsimp only [wt, t]
    rw [← Finset.sum_union hdisj]
    have hsub : Fixed1 ∪ Frac ⊆ Bj := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    have heq : ∑ i ∈ Bj, a i * x i = ∑ i ∈ Fixed1 ∪ Frac, a i * x i := by
      symm
      refine Finset.sum_subset hsub fun i hiBj hiNot => ?_
      have hxi := hx i
      have h0 : x i = 0 := by
        by_contra hne0
        have hpos : 0 < x i := lt_of_le_of_ne hxi.1 (Ne.symm hne0)
        by_cases h1 : x i = 1
        · exact hiNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiBj, h1⟩))
        · have hlt1 : x i < 1 := lt_of_le_of_ne hxi.2 h1
          exact hiNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiBj, hpos, hlt1⟩))
      rw [h0, mul_zero]
    change ∑ i ∈ Bj, a i * x i ≤ ∑ i ∈ Fixed1 ∪ Frac, a i
    rw [heq]
    refine Finset.sum_le_sum fun i _ => ?_
    have := mul_le_mul_of_nonneg_left (hx i).2 (ha.1 i).le
    linarith
  let A : Finset (Finset (Fin d)) := Frac.powerset.filter (fun S => h (wt S) - 1 / 2 < t)
  have hEmpty_mem : ∅ ∈ A := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, ?_⟩
    have hpos : 0 < ε * (1 + wt ∅) := mul_pos hε0 (by linarith [hwt_nonneg ∅])
    dsimp only [h]
    linarith [hwt_empty_le]
  obtain ⟨S, hSA, hSmax⟩ := Finset.exists_max_image A Finset.card ⟨∅, hEmpty_mem⟩
  have hSsub : S ⊆ Frac := Finset.mem_powerset.mp (Finset.mem_filter.mp hSA).1
  have hSlow : h (wt S) - 1 / 2 < t := (Finset.mem_filter.mp hSA).2
  have hShigh : t < h (wt S) + 1 / 2 := by
    by_cases hSeq : S = Frac
    · subst hSeq
      have hεS : ε * (1 + wt Frac) < 1 / 2 := by
        have h1 : ε * (1 + wt Frac) ≤ ε * (1 + blockWeight block a j) :=
          mul_le_mul_of_nonneg_left (by linarith [hwt_le_W Frac Finset.Subset.rfl]) hε0.le
        linarith [hεW j]
      dsimp only [h]
      linarith [ht_le_wt_Frac]
    · have hex : ∃ k ∈ Frac, k ∉ S := by
        by_contra hall
        push_neg at hall
        exact hSeq (Finset.Subset.antisymm hSsub hall)
      obtain ⟨k, hkFrac, hkNotS⟩ := hex
      let S' : Finset (Fin d) := insert k S
      have hS'sub : S' ⊆ Frac := Finset.insert_subset_iff.mpr ⟨hkFrac, hSsub⟩
      have hS'notA : S' ∉ A := by
        intro hS'A
        have hle := hSmax S' hS'A
        have hcard : S'.card = S.card + 1 := by simp [S', hkNotS]
        omega
      have hS'ge : t ≤ h (wt S') - 1 / 2 := by
        by_contra hlt
        push_neg at hlt
        exact hS'notA (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS'sub, hlt⟩)
      have hwt' : wt S' = wt S + a k := by
        dsimp only [wt, S']
        rw [Finset.sum_insert hkNotS]
        ring
      have hkblock : block k = j := (Finset.mem_filter.mp (Finset.mem_filter.mp hkFrac).1).2
      have hak_le : a k ≤ 1 := (ha.2 j).2 k hkblock
      have hε_lt_one : ε < 1 := by
        have h1 : ε * 2 ≤ ε * (1 + blockWeight block a j) :=
          mul_le_mul_of_nonneg_left (by linarith [one_le_blockWeight ha j]) hε0.le
        linarith [hεW j]
      have hdiff_eq : h (wt S') - h (wt S) = (1 - ε) * a k := by
        dsimp only [h]
        rw [hwt']
        ring
      have hdiff_le : (1 - ε) * a k ≤ (1 - ε) * 1 :=
        mul_le_mul_of_nonneg_left hak_le (by linarith)
      linarith
  let vj : Fin d → Bool := fun i => decide (x i = 1 ∨ i ∈ S)
  have hu_eq : blockSumMap block a (cornerVec vj) j = wt S := by
    change ∑ i ∈ Bj, a i * (if vj i then 1 else 0) = wt S
    have h1 : ∑ i ∈ Bj, a i * (if vj i then 1 else 0) =
        ∑ i ∈ Bj.filter (fun i => vj i = true), a i := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases vj i <;> simp
    rw [h1]
    have hfilter : Bj.filter (fun i => vj i = true) = Fixed1 ∪ S := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union, Fixed1, vj]
      constructor
      · rintro ⟨hiBj, hvi⟩
        rcases decide_eq_true_eq.mp hvi with h1 | h2
        · left; exact ⟨hiBj, h1⟩
        · right; exact h2
      · rintro (⟨hiBj, h1⟩ | hiS)
        · exact ⟨hiBj, decide_eq_true (Or.inl h1)⟩
        · exact ⟨(Finset.mem_filter.mp (hSsub hiS)).1, decide_eq_true (Or.inr hiS)⟩
    rw [hfilter, Finset.sum_union (hdisj.mono_right hSsub)]
  refine ⟨vj, fun i _ => ⟨fun hx0 => ?_, fun hx1 => ?_⟩, ?_, ?_⟩
  · dsimp only [vj]
    rw [decide_eq_false_iff_not]
    rintro (h1 | hiS)
    · linarith
    · have hpos : 0 < x i := (Finset.mem_filter.mp (hSsub hiS)).2.1
      linarith
  · dsimp only [vj]
    exact decide_eq_true (Or.inl hx1)
  · rw [hu_eq]; exact hSlow
  · rw [hu_eq]; exact hShigh

private lemma illuminates_of_blockWeight_not_mem
    {d g : ℕ} (hg : 1 ≤ g)
    {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {Y : Set (Fin g → ℝ)} (hYQ : Y ⊆ blockSumBox block a)
    (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYcube : ContainsUnitCubeTranslate Y)
    (hWnot : blockWeight block a ∉ Y) :
    ∃ w : {v : Fin d → Bool // v ≠ fun _ => true} → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      Illuminates (convexBlockSection block a Y) (Set.range w) := by
  obtain ⟨c, hc, hc_int⟩ := exists_center_properties ha hYQ hYcube
  obtain ⟨hKbody, _, hKint⟩ := convexBlockSection_geom ha hYQ hYcomp hYconv hYcube
  have hYne : Y.Nonempty := by
    refine ⟨c, interior_subset (hc_int fun j => ?_)⟩
    simp only [sub_self, abs_zero]
    norm_num
  obtain ⟨ρ, hρpos, hρ⟩ := exists_gap_of_blockWeight_not_mem hg ha hYQ hYcomp hYne hWnot
  let Wsum : ℝ := ∑ j : Fin g, blockWeight block a j
  have hW_le_sum : ∀ j : Fin g, blockWeight block a j ≤ Wsum := fun j =>
    Finset.single_le_sum (fun k _ => (blockWeight_pos ha k).le) (Finset.mem_univ j)
  have hWsum_nonneg : 0 ≤ Wsum := Finset.sum_nonneg fun k _ => (blockWeight_pos ha k).le
  set m : ℝ := min ρ (1 / 2)
  have hmpos : 0 < m := lt_min hρpos (by norm_num)
  set ε : ℝ := m / (2 * (1 + Wsum))
  have hε0 : 0 < ε := div_pos hmpos (by linarith)
  have hε_bound : ε * (1 + Wsum) < m := by
    have hne : 1 + Wsum ≠ 0 := by linarith
    have hcalc : ε * (1 + Wsum) = m / 2 := by
      dsimp only [ε]
      have h2W : 2 * (1 + Wsum) ≠ 0 := by linarith
      apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
      calc m / (2 * (1 + Wsum)) * (1 + Wsum) * 2
          = m / (2 * (1 + Wsum)) * (2 * (1 + Wsum)) := by ring
        _ = m := div_mul_cancel₀ m h2W
        _ = m / 2 * 2 := (div_mul_cancel₀ m (by norm_num)).symm
    linarith
  have hεW_half : ∀ j : Fin g, ε * (1 + blockWeight block a j) < 1 / 2 := by
    intro j
    have h1 : ε * (1 + blockWeight block a j) ≤ ε * (1 + Wsum) :=
      mul_le_mul_of_nonneg_left (by linarith [hW_le_sum j]) hε0.le
    have h2 : m ≤ 1 / 2 := min_le_right _ _
    linarith
  have hεW_rho : ∀ j : Fin g, ε * (1 + blockWeight block a j) < ρ := by
    intro j
    have h1 : ε * (1 + blockWeight block a j) ≤ ε * (1 + Wsum) :=
      mul_le_mul_of_nonneg_left (by linarith [hW_le_sum j]) hε0.le
    have h2 : m ≤ ρ := min_le_left _ _
    linarith
  let w : {v : Fin d → Bool // v ≠ fun _ => true} → (Fin d → ℝ) :=
    fun v => dirVec block a c ε v.1
  refine ⟨w, fun v => dirVec_isStrictlyInward ha hc hε0 hεW_half v.1, ?_⟩
  intro x hxfront
  rw [intrinsicFrontier_eq_sdiff hKbody.isClosed] at hxfront
  have hxK : x ∈ convexBlockSection block a Y := hxfront.1
  have hx_cube : x ∈ unitCube d := hxK.1
  have hx_Y : blockSumMap block a x ∈ Y := hxK.2
  obtain ⟨jstar, hjstar⟩ := hρ (blockSumMap block a x) hx_Y
  choose vj hvj_compat hvj_approx using fun j =>
    exists_block_word_approx ha hε0 hεW_half hx_cube j
  let v : Fin d → Bool := fun i => vj (block i) i
  have hblock_eq : ∀ j : Fin g,
      blockSumMap block a (cornerVec v) j = blockSumMap block a (cornerVec (vj j)) j := by
    intro j
    change ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * (if v i then 1 else 0) =
      ∑ i ∈ Finset.univ.filter (fun i => block i = j), a i * (if vj j i then 1 else 0)
    refine Finset.sum_congr rfl fun i hi => ?_
    have hvi : v i = vj j i := by
      dsimp only [v]
      rw [(Finset.mem_filter.mp hi).2]
    simp only [hvi]
  have hv_ne : v ≠ fun _ => true := by
    intro hv_all
    have hu : blockSumMap block a (cornerVec v) jstar = blockWeight block a jstar := by
      change ∑ i ∈ Finset.univ.filter (fun i => block i = jstar), a i * (if v i then 1 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i => block i = jstar), a i
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv_all]
      simp
    have hlow := (hvj_approx jstar).1
    rw [← hblock_eq jstar, hu] at hlow
    linarith [hεW_rho jstar, hjstar]
  have hv_compat : ∀ i, (x i = 0 → v i = false) ∧ (x i = 1 → v i = true) :=
    fun i => hvj_compat (block i) i rfl
  let wv : Fin d → ℝ := dirVec block a c ε v
  have hTxw_int : blockSumMap block a (x + wv) ∈ interior Y := by
    apply hc_int
    intro j
    rw [map_add, Pi.add_apply, blockSumMap_dirVec ha c ε v j]
    have hlow := (hvj_approx j).1
    have hhigh := (hvj_approx j).2
    rw [← hblock_eq j] at hlow hhigh
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨s, hs0, hs1, hs_open⟩ :=
    exists_pos_step_openCube hx_cube hv_compat (dirVec_isStrictlyInward ha hc hε0 hεW_half v)
  have hTxs_int : blockSumMap block a (x + s • wv) ∈ interior Y := by
    have hTxs : blockSumMap block a (x + s • wv) =
        (1 - s) • blockSumMap block a x + s • blockSumMap block a (x + wv) := by
      rw [map_add, map_smul, map_add]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hTxs]
    exact mem_interior_convex_comb hYconv hx_Y hTxw_int hs0 hs1
  refine ⟨wv, ⟨⟨v, hv_ne⟩, rfl⟩, s, hs0, ?_⟩
  rw [hKint]
  exact openCube_inter_preimage_subset_interior block a Y ⟨hs_open, hTxs_int⟩

private lemma exists_lights_of_ne_box
    {d g : ℕ} (hg : 1 ≤ g)
    {block : Fin d → Fin g} {a : Fin d → ℝ}
    (ha : HasNormalizedBlockWeights block a)
    {Y : Set (Fin g → ℝ)} (hYQ : Y ⊆ blockSumBox block a)
    (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y) (hYcube : ContainsUnitCubeTranslate Y)
    (hYne : Y ≠ blockSumBox block a) :
    ∃ (v₀ : Fin d → Bool) (w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ)),
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      Illuminates (convexBlockSection block a Y) (Set.range w) := by
  obtain ⟨bstar, hbstar⟩ := exists_boxCorner_not_mem ha hYQ hYconv hYne
  let flip : Fin g → Bool := fun j => !bstar j
  let Y' : Set (Fin g → ℝ) := reflectY block a flip '' Y
  have hY'Q : Y' ⊆ blockSumBox block a := by
    rw [blockSumBox_eq_pi ha]
    rintro _ ⟨y, hy, rfl⟩ j _
    have hyQ : y ∈ Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (blockWeight block a j)) := by
      rw [← blockSumBox_eq_pi ha]
      exact hYQ hy
    have hyj := hyQ j (Set.mem_univ j)
    dsimp only [reflectY]
    split_ifs <;> constructor <;> linarith [hyj.1, hyj.2]
  have hY'comp : IsCompact Y' := hYcomp.image (continuous_reflectY block a flip)
  have hY'conv : Convex ℝ Y' := convex_image_reflectY block a flip hYconv
  have hY'cube : ContainsUnitCubeTranslate Y' := by
    obtain ⟨t₀, ht₀⟩ := hYcube
    refine ⟨fun j => if flip j then blockWeight block a j - t₀ j - 1 else t₀ j, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    let u' : Fin g → ℝ := fun j => if flip j then 1 - u j else u j
    have hu' : u' ∈ unitCube g := by
      intro j
      dsimp only [u']
      have huj := hu j
      split_ifs <;> constructor <;> linarith [huj.1, huj.2]
    refine ⟨t₀ + u', ht₀ ⟨u', hu', rfl⟩, ?_⟩
    ext j
    dsimp only [reflectY, u']
    simp only [Pi.add_apply]
    split_ifs <;> ring
  have hWnot' : blockWeight block a ∉ Y' := by
    rintro ⟨y, hy, hyeq⟩
    have hy_corner : y = boxCorner block a bstar := by
      calc y = reflectY block a flip (reflectY block a flip y) :=
            (reflectY_involutive block a flip y).symm
        _ = reflectY block a flip (blockWeight block a) := congrArg _ hyeq
        _ = boxCorner block a bstar := by
            ext j
            rcases Bool.eq_false_or_eq_true (bstar j) with hb | hb <;>
              simp [reflectY, boxCorner, flip, hb]
    exact hbstar (hy_corner ▸ hy)
  obtain ⟨w', hw'_inw, hw'_ill⟩ :=
    illuminates_of_blockWeight_not_mem hg ha hY'Q hY'comp hY'conv hY'cube hWnot'
  let flipBool : (Fin d → Bool) → (Fin d → Bool) :=
    fun v i => if flip (block i) then !v i else v i
  have hflipBool_inv : ∀ v, flipBool (flipBool v) = v := by
    intro v
    ext i
    rcases Bool.eq_false_or_eq_true (flip (block i)) with hfb | hfb <;>
      rcases Bool.eq_false_or_eq_true (v i) with hvi | hvi <;>
      simp [flipBool, hfb, hvi]
  let v₀' : Fin d → Bool := fun _ => true
  let v₀ : Fin d → Bool := flipBool v₀'
  have hflip_ne : ∀ v : Fin d → Bool, v ≠ v₀ → flipBool v ≠ v₀' := by
    intro v hv heq
    apply hv
    calc v = flipBool (flipBool v) := (hflipBool_inv v).symm
      _ = flipBool v₀' := congrArg flipBool heq
      _ = v₀ := rfl
  refine ⟨v₀, fun v => (reflectX block flip).linear (w' ⟨flipBool v.1, hflip_ne v.1 v.2⟩), ?_, ?_⟩
  · intro v i
    have h1 := hw'_inw ⟨flipBool v.1, hflip_ne v.1 v.2⟩ i
    let u := w' ⟨flipBool v.1, hflip_ne v.1 v.2⟩ i
    change if flipBool v.1 i then u < 0 else 0 < u at h1
    change if v.1 i then (if flip (block i) then -u else u) < 0
      else 0 < (if flip (block i) then -u else u)
    rcases Bool.eq_false_or_eq_true (flip (block i)) with hfb | hfb <;>
      rcases Bool.eq_false_or_eq_true (v.1 i) with hvi | hvi <;>
      (simp [flipBool, hfb, hvi] at h1 ⊢; linarith)
  · intro x hx
    have hKeq : reflectX block flip '' convexBlockSection block a Y' =
        convexBlockSection block a Y :=
      reflectX_image_convexBlockSection block a flip Y
    have hinj : Set.InjOn (reflectX block flip)
        (affineSpan ℝ (convexBlockSection block a Y')) :=
      (reflectX_injective block flip).injOn
    rw [← hKeq, intrinsicFrontier_image_of_injOn (reflectX block flip) hinj] at hx
    rcases hx with ⟨x', hx', rfl⟩
    obtain ⟨_, ⟨v', rfl⟩, hill⟩ := hw'_ill x' hx'
    have hne_pull : flipBool v'.1 ≠ v₀ := by
      intro heq
      apply v'.2
      calc v'.1 = flipBool (flipBool v'.1) := (hflipBool_inv v'.1).symm
        _ = flipBool v₀ := congrArg flipBool heq
        _ = v₀' := hflipBool_inv v₀'
    refine ⟨(reflectX block flip).linear (w' v'), ?_, ?_⟩
    · refine ⟨⟨flipBool v'.1, hne_pull⟩, ?_⟩
      have heq_sub :
          (⟨flipBool (flipBool v'.1), hflip_ne (flipBool v'.1) hne_pull⟩ :
            {v : Fin d → Bool // v ≠ v₀'}) = v' :=
        Subtype.ext (hflipBool_inv v'.1)
      exact congrArg (fun u => (reflectX block flip).linear (w' u)) heq_sub
    · rw [← hKeq]
      exact illuminatesBy_image_of_injOn_forward (reflectX block flip) hinj hill

/-- Proof of Theorem 1.5 (`\label{curves}`): for `d ≥ 1` coordinates partitioned into `g ≥ 1`
nonempty blocks with positive weights normalized to `max_{i ∈ J} a_i = 1`, compact convex
`Y ⊆ Q = T([0, 1]^d)` containing a translate of `[0, 1]^g`, `K = [0, 1]^d ∩ T⁻¹(Y)` is a
`d`-dimensional convex body with `I(K) ≤ 2^d`, equality iff `Y = Q`, and `2^d - 1` strictly
inward open-orthant lights when `Y ≠ Q`. -/
theorem theorem_1_5_proof
    {d g : ℕ} (hd : 1 ≤ d) (hg : 1 ≤ g)
    (block : Fin d → Fin g) (hblock : Function.Surjective block)
    (a : Fin d → ℝ) (ha : HasNormalizedBlockWeights block a)
    (Y : Set (Fin g → ℝ)) (hYQ : Y ⊆ blockSumBox block a)
    (hYcomp : IsCompact Y) (hYconv : Convex ℝ Y)
    (hYcube : ContainsUnitCubeTranslate Y) :
    IsConvexBody (convexBlockSection block a Y) ∧
      affineDim (convexBlockSection block a Y) = d ∧
      illuminationNumber (convexBlockSection block a Y) ≤ 2 ^ d ∧
      (illuminationNumber (convexBlockSection block a Y) = 2 ^ d ↔ Y = blockSumBox block a) ∧
      (Y ≠ blockSumBox block a →
        ∃ (v₀ : Fin d → Bool) (w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ)),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates (convexBlockSection block a Y) (Set.range w)) := by
  have _ := hblock
  obtain ⟨hKbody, hKdim, _⟩ := convexBlockSection_geom ha hYQ hYcomp hYconv hYcube
  have hKfront : (intrinsicFrontier ℝ (convexBlockSection block a Y)).Nonempty :=
    hKbody.intrinsicFrontier_nonempty (by omega)
  have h_ne : Y ≠ blockSumBox block a →
      ∃ (v₀ : Fin d → Bool) (w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ)),
        (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
        Illuminates (convexBlockSection block a Y) (Set.range w) :=
    exists_lights_of_ne_box hg ha hYQ hYcomp hYconv hYcube
  have hYeq_eq : Y = blockSumBox block a →
      illuminationNumber (convexBlockSection block a Y) = 2 ^ d := by
    intro hYeq
    have hKeq : convexBlockSection block a Y = unitCube d := by
      ext x
      simp only [convexBlockSection, Set.mem_inter_iff, Set.mem_preimage, hYeq, blockSumBox,
        and_iff_left_iff_imp]
      intro hx
      exact ⟨x, hx, rfl⟩
    rw [hKeq]
    exact illuminationNumber_unitCube d
  have hYne_lt : Y ≠ blockSumBox block a →
      illuminationNumber (convexBlockSection block a Y) < 2 ^ d := by
    classical
    intro hYne
    obtain ⟨v₀, w, _, hIll⟩ := h_ne hYne
    let V : Finset (Fin d → ℝ) := Finset.univ.image w
    have hVrange : (V : Set (Fin d → ℝ)) = Set.range w := by
      ext z
      simp [V]
    have hle : illuminationNumber (convexBlockSection block a Y) ≤ V.card :=
      illuminationNumber_le_of_illuminates hKfront (by rwa [hVrange])
    have hcard_le : V.card ≤ Fintype.card {v : Fin d → Bool // v ≠ v₀} := by
      rw [← Finset.card_univ]
      dsimp only [V]
      exact Finset.card_image_le
    have hcard_sub : Fintype.card {v : Fin d → Bool // v ≠ v₀} ≤ (Finset.univ.erase v₀).card := by
      have hinj : Function.Injective (fun v : {v : Fin d → Bool // v ≠ v₀} => v.1) :=
        Subtype.val_injective
      calc Fintype.card {v : Fin d → Bool // v ≠ v₀}
          = (Finset.univ.image (fun v : {v : Fin d → Bool // v ≠ v₀} => v.1)).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        _ ≤ (Finset.univ.erase v₀).card := by
            refine Finset.card_le_card fun u hu => ?_
            rcases Finset.mem_image.mp hu with ⟨⟨u, hu_ne⟩, _, rfl⟩
            exact Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ _⟩
    have herase : (Finset.univ.erase v₀).card < (Finset.univ : Finset (Fin d → Bool)).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_univ v₀)
    have htot : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  refine ⟨hKbody, hKdim, ?_, ?_, h_ne⟩
  · by_cases hYeq : Y = blockSumBox block a
    · exact (hYeq_eq hYeq).le
    · exact (hYne_lt hYeq).le
  · constructor
    · intro hill
      by_contra hYne
      have hlt := hYne_lt hYne
      omega
    · exact hYeq_eq

end SlabsIllumination
