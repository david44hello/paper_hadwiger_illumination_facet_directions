-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.CubeSections

/-!
# Section 4 (Part 1): A Hyperplane Section and Products (Theorem 1.3)
-/

@[expose] public section

namespace SlabsIllumination

section Helpers

private def weightLin {m : ℕ} (a : Fin m → ℝ) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, a i * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

private def coordProj {m : ℕ} (k : Fin m) : (Fin m → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma a_le_c_of_attainsEndpoints {m : ℕ} {a : Fin m → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (hEnd : AttainsEndpoints (hyperplaneSection a c)) (i : Fin m) :
    a i ≤ c := by
  obtain ⟨x, hx, hxi⟩ := (hEnd i).2
  have hle : a i * x i ≤ ∑ j, a j * x j :=
    Finset.single_le_sum (f := fun j => a j * x j)
      (fun j _ => mul_nonneg (ha j).le (hx.1 j).1) (Finset.mem_univ i)
  rw [hxi, mul_one, hx.2] at hle
  exact hle

private lemma a_add_c_le_sum_of_attainsEndpoints {m : ℕ} {a : Fin m → ℝ} {c : ℝ}
    (ha : ∀ i, 0 < a i) (hEnd : AttainsEndpoints (hyperplaneSection a c)) (i : Fin m) :
    a i + c ≤ ∑ j, a j := by
  obtain ⟨x, hx, hxi⟩ := (hEnd i).1
  have hsum_x : c = ∑ j ∈ Finset.univ.erase i, a j * x j := by
    have h := hx.2.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hxi, mul_zero, zero_add] at h
    exact h
  have hsum_a : ∑ j, a j = a i + ∑ j ∈ Finset.univ.erase i, a j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hle : ∑ j ∈ Finset.univ.erase i, a j * x j ≤ ∑ j ∈ Finset.univ.erase i, a j := by
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [ha j, (hx.1 j).2]
  linarith

private lemma exists_strict_interior_point {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ} {c : ℝ}
    (hEnd : AttainsEndpoints (hyperplaneSection a c)) :
    ∃ x₀ ∈ hyperplaneSection a c, ∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1 := by
  let xlo : Fin m → Fin m → ℝ := fun i => (hEnd i).1.choose
  let xhi : Fin m → Fin m → ℝ := fun i => (hEnd i).2.choose
  have hxlo_mem : ∀ i, xlo i ∈ hyperplaneSection a c := fun i => (hEnd i).1.choose_spec.1
  have hxlo_eq : ∀ i, xlo i i = 0 := fun i => (hEnd i).1.choose_spec.2
  have hxhi_mem : ∀ i, xhi i ∈ hyperplaneSection a c := fun i => (hEnd i).2.choose_spec.1
  have hxhi_eq : ∀ i, xhi i i = 1 := fun i => (hEnd i).2.choose_spec.2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  let x₀ : Fin m → ℝ := fun j => (∑ i : Fin m, (xlo i j + xhi i j)) / (2 * (m : ℝ))
  have hx₀_open : ∀ j, x₀ j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    constructor
    · refine div_pos ?_ h2m_pos
      have hterm : xlo j j + xhi j j ≤ ∑ i : Fin m, (xlo i j + xhi i j) :=
        Finset.single_le_sum (f := fun i => xlo i j + xhi i j)
          (fun i _ => add_nonneg ((hxlo_mem i).1 j).1 ((hxhi_mem i).1 j).1) (Finset.mem_univ j)
      rw [hxlo_eq j, hxhi_eq j] at hterm
      linarith
    · rw [div_lt_one h2m_pos]
      have hdiff : 2 - (xlo j j + xhi j j) ≤ ∑ i : Fin m, (2 - (xlo i j + xhi i j)) :=
        Finset.single_le_sum (f := fun i => 2 - (xlo i j + xhi i j))
          (fun i _ => by linarith [((hxlo_mem i).1 j).2, ((hxhi_mem i).1 j).2])
          (Finset.mem_univ j)
      have hsum2 : ∑ i : Fin m, (2 - (xlo i j + xhi i j)) =
          2 * (m : ℝ) - ∑ i : Fin m, (xlo i j + xhi i j) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      rw [hxlo_eq j, hxhi_eq j] at hdiff
      linarith
  refine ⟨x₀, ⟨?_, ?_⟩, hx₀_open⟩
  · intro j
    exact ⟨(hx₀_open j).1.le, (hx₀_open j).2.le⟩
  · have hcalc : ∑ j, a j * x₀ j =
        (∑ i : Fin m, ((∑ j, a j * xlo i j) + (∑ j, a j * xhi i j))) / (2 * (m : ℝ)) := by
      simp only [x₀]
      have h1 : ∀ j, a j * ((∑ i : Fin m, (xlo i j + xhi i j)) / (2 * (m : ℝ))) =
          (∑ i : Fin m, a j * (xlo i j + xhi i j)) / (2 * (m : ℝ)) := by
        intro j
        rw [mul_div_assoc', Finset.mul_sum]
      simp_rw [h1, div_eq_mul_inv]
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hcalc]
    have h2 : ∑ i : Fin m, ((∑ j, a j * xlo i j) + (∑ j, a j * xhi i j)) =
        (m : ℝ) * (c + c) := by
      have : ∀ i : Fin m, (∑ j, a j * xlo i j) + (∑ j, a j * xhi i j) = c + c := fun i => by
        rw [(hxlo_mem i).2, (hxhi_mem i).2]
      simp_rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h2]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
    ring

private lemma hyperplaneSection_eq_inter_affineSubspace {m : ℕ} {a : Fin m → ℝ} {c : ℝ}
    {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ hyperplaneSection a c) :
    hyperplaneSection a c =
      unitCube m ∩ (AffineSubspace.mk' x₀ (LinearMap.ker (weightLin a)) : Set (Fin m → ℝ)) := by
  ext x
  simp only [hyperplaneSection, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe,
    AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
  change (x ∈ unitCube m ∧ ∑ i, a i * x i = c) ↔
    (x ∈ unitCube m ∧ ∑ i, a i * x i = ∑ i, a i * x₀ i)
  rw [hx₀.2]

private lemma isConvexBody_hyperplaneSection {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℝ)
    (c : ℝ) (hEnd : AttainsEndpoints (hyperplaneSection a c)) :
    IsConvexBody (hyperplaneSection a c) := by
  obtain ⟨x₀, hx₀, _⟩ := exists_strict_interior_point hm hEnd
  refine ⟨?_, ?_, ⟨x₀, hx₀⟩⟩
  · have hconv_hp : Convex ℝ {x : Fin m → ℝ | ∑ i, a i * x i = c} := by
      intro x hx y hy s t _ _ hst
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      calc ∑ i, a i * (s * x i + t * y i)
          = s * (∑ i, a i * x i) + t * (∑ i, a i * y i) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = s * c + t * c := by rw [hx, hy]
        _ = c := by rw [← add_mul, hst, one_mul]
    exact (isConvexBody_unitCube m).1.inter hconv_hp
  · have hcont : Continuous (fun x : Fin m → ℝ => ∑ i, a i * x i) := by
      have hsum : ∀ s : Finset (Fin m), Continuous (fun x : Fin m → ℝ => ∑ i ∈ s, a i * x i) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · simp only [Finset.sum_empty]
          exact continuous_const
        · intro i s hi ih
          have hstep : (fun x : Fin m → ℝ => ∑ j ∈ insert i s, a j * x j) =
              fun x => a i * x i + ∑ j ∈ s, a j * x j :=
            funext fun x => Finset.sum_insert hi
          rw [hstep]
          exact (continuous_const.mul (continuous_apply i)).add ih
      exact hsum Finset.univ
    have hclosed : IsClosed {x : Fin m → ℝ | ∑ i, a i * x i = c} :=
      isClosed_eq hcont continuous_const
    exact (isConvexBody_unitCube m).2.1.inter_right hclosed

private lemma one_le_affineDim_hyperplaneSection {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) {c : ℝ} (hEnd : AttainsEndpoints (hyperplaneSection a c)) :
    1 ≤ affineDim (hyperplaneSection a c) := by
  obtain ⟨x₀, hx₀, hx₀_open⟩ := exists_strict_interior_point hm hEnd
  let A : AffineSubspace ℝ (Fin m → ℝ) := AffineSubspace.mk' x₀ (LinearMap.ker (weightLin a))
  have hKA : hyperplaneSection a c = unitCube m ∩ (A : Set (Fin m → ℝ)) :=
    hyperplaneSection_eq_inter_affineSubspace hx₀
  have hopen : ∃ x ∈ A, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨x₀, ?_, hx₀_open⟩
    rw [AffineSubspace.mem_mk', vsub_self]
    exact Submodule.zero_mem _
  have hspan : affineSpan ℝ (hyperplaneSection a c) = A := by
    rw [hKA]
    exact affineSpan_cubeSection A hopen
  have hvspan : vectorSpan ℝ (hyperplaneSection a c) = LinearMap.ker (weightLin a) := by
    rw [← direction_affineSpan ℝ (hyperplaneSection a c), hspan, AffineSubspace.direction_mk']
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let v : Fin m → ℝ := fun k => if k = i₀ then a i₁ else if k = i₁ then -a i₀ else 0
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : v i₀ = 0 := congrFun h i₀
    simp only [v, ite_true] at h0
    exact (ha i₁).ne' h0
  have hv_mem : v ∈ vectorSpan ℝ (hyperplaneSection a c) := by
    rw [hvspan, LinearMap.mem_ker]
    change ∑ k, a k * v k = 0
    have hsplit : ∀ k : Fin m, a k * v k =
        (if k = i₀ then a i₀ * a i₁ else 0) + (if k = i₁ then -(a i₁ * a i₀) else 0) := by
      intro k
      by_cases hk0 : k = i₀
      · subst hk0; simp [v, hi01]
      · by_cases hk1 : k = i₁
        · subst hk1; simp [v, Ne.symm hi01]
        · simp [v, hk0, hk1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
    ring
  haveI : Nontrivial (vectorSpan ℝ (hyperplaneSection a c)) :=
    ⟨⟨⟨v, hv_mem⟩, 0, fun h => hv_ne (congrArg Subtype.val h)⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

private def IsMixedWord {m : ℕ} (w : Fin m → Bool) : Prop :=
  (∃ i, w i = false) ∧ (∃ j, w j = true)

private lemma cubeCornerWeight_update_true {m : ℕ} (a : Fin m → ℝ) (u : Fin m → Bool)
    {i : Fin m} (hui : u i = false) :
    cubeCornerWeight a (Function.update u i true) = cubeCornerWeight a u + a i := by
  unfold cubeCornerWeight
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : a i * (if Function.update u i true i then (1 : ℝ) else 0) = a i := by simp
  have h2 : a i * (if u i then (1 : ℝ) else 0) = 0 := by simp [hui]
  have h3 : ∑ k ∈ Finset.univ.erase i, a k * (if Function.update u i true k then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.univ.erase i, a k * (if u k then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp [hki]
  rw [h1, h2, h3]
  ring

private lemma isMixedWord_of_binaryPointsOn {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) {c : ℝ} (hEnd : AttainsEndpoints (hyperplaneSection a c))
    {w : Fin m → Bool} (hw : w ∈ binaryPointsOn a c) :
    IsMixedWord w := by
  have hi0 : Fin m := ⟨0, by omega⟩
  constructor
  · by_contra h
    push_neg at h
    have htrue : ∀ i, w i = true := fun i => Bool.eq_true_of_not_eq_false (h i)
    have hsum : cubeCornerWeight a w = ∑ i, a i := by
      unfold cubeCornerWeight
      refine Finset.sum_congr rfl fun i _ => by simp [htrue i]
    have hle := a_add_c_le_sum_of_attainsEndpoints ha hEnd hi0
    have hwc : cubeCornerWeight a w = c := hw
    linarith [ha hi0]
  · by_contra h
    push_neg at h
    have hfalse : ∀ i, w i = false := fun i => Bool.eq_false_of_not_eq_true (h i)
    have hsum : cubeCornerWeight a w = 0 := by
      unfold cubeCornerWeight
      refine Finset.sum_eq_zero fun i _ => by simp [hfalse i]
    have hle := a_le_c_of_attainsEndpoints ha hEnd hi0
    have hwc : cubeCornerWeight a w = c := hw
    linarith [ha hi0]

private lemma isMixedWord_of_crossingEdge {m : ℕ} {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) {c : ℝ} (hEnd : AttainsEndpoints (hyperplaneSection a c))
    {u v : Fin m → Bool} (he : IsCrossingEdge a c u v) :
    IsMixedWord u ∧ IsMixedWord v := by
  obtain ⟨⟨i, hui, rfl⟩, hlt_u, hlt_v⟩ := he
  constructor
  · refine ⟨⟨i, hui⟩, ?_⟩
    by_contra h
    push_neg at h
    have hfalse : ∀ k, u k = false := fun k => Bool.eq_false_of_not_eq_true (h k)
    have hu0 : cubeCornerWeight a u = 0 := by
      unfold cubeCornerWeight
      refine Finset.sum_eq_zero fun k _ => by simp [hfalse k]
    have hv_eq : cubeCornerWeight a (Function.update u i true) = a i := by
      rw [cubeCornerWeight_update_true a u hui, hu0, zero_add]
    have hle := a_le_c_of_attainsEndpoints ha hEnd i
    linarith
  · refine ⟨?_, ⟨i, by simp⟩⟩
    by_contra h
    push_neg at h
    have htrue : ∀ k, Function.update u i true k = true :=
      fun k => Bool.eq_true_of_not_eq_false (h k)
    have hv_sum : cubeCornerWeight a (Function.update u i true) = ∑ k, a k := by
      unfold cubeCornerWeight
      refine Finset.sum_congr rfl fun k _ => by simp [htrue k]
    have hu_eq : cubeCornerWeight a u + a i = ∑ k, a k := by
      rw [← cubeCornerWeight_update_true a u hui, hv_sum]
    have hle := a_add_c_le_sum_of_attainsEndpoints ha hEnd i
    linarith

private lemma crossingCoord_unique {m : ℕ} {u v : Fin m → Bool} {i j : Fin m}
    (hi : u i = false ∧ v = Function.update u i true)
    (hj : u j = false ∧ v = Function.update u j true) : i = j := by
  by_contra hij
  have h1 : v j = true := by rw [hj.2]; simp
  have h2 : v j = false := by rw [hi.2]; simp [Ne.symm hij, hj.1]
  rw [h1] at h2
  exact Bool.noConfusion h2

private noncomputable def edgePoint {m : ℕ} (a : Fin m → ℝ) (c : ℝ)
    (u v : Fin m → Bool) : Fin m → ℝ :=
  open Classical in
  if h : ∃ i : Fin m, u i = false ∧ v = Function.update u i true then
    Function.update (cornerVec u) h.choose ((c - cubeCornerWeight a u) / a h.choose)
  else
    cornerVec u

private lemma edgePoint_eq {m : ℕ} (a : Fin m → ℝ) (c : ℝ) {u v : Fin m → Bool} {i : Fin m}
    (hi : u i = false ∧ v = Function.update u i true) :
    edgePoint a c u v =
      Function.update (cornerVec u) i ((c - cubeCornerWeight a u) / a i) := by
  classical
  unfold edgePoint
  have hex : ∃ j : Fin m, u j = false ∧ v = Function.update u j true := ⟨i, hi⟩
  rw [dif_pos hex]
  have hch : hex.choose = i := crossingCoord_unique hex.choose_spec hi
  rw [hch]

private lemma edgePoint_coord_mem_Ioo {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {c : ℝ}
    {u v : Fin m → Bool} {i : Fin m} (he : IsCrossingEdge a c u v)
    (hi : u i = false ∧ v = Function.update u i true) :
    edgePoint a c u v i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [edgePoint_eq a c hi]
  simp only [Function.update_self]
  have hv_w : cubeCornerWeight a v = cubeCornerWeight a u + a i := by
    rw [hi.2]
    exact cubeCornerWeight_update_true a u hi.1
  constructor
  · exact div_pos (by linarith [he.2.1]) (ha i)
  · rw [div_lt_one (ha i)]
    linarith [he.2.2, hv_w]

private lemma edgePoint_coord_ne {m : ℕ} (a : Fin m → ℝ) (c : ℝ) {u v : Fin m → Bool}
    {i k : Fin m} (hi : u i = false ∧ v = Function.update u i true) (hki : k ≠ i) :
    edgePoint a c u v k = cornerVec u k ∧ cornerVec u k = cornerVec v k := by
  rw [edgePoint_eq a c hi]
  constructor
  · simp [hki]
  · simp [cornerVec, hi.2, hki]

private lemma edgePoint_mem_hyperplaneSection {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    {c : ℝ} {u v : Fin m → Bool} (he : IsCrossingEdge a c u v) :
    edgePoint a c u v ∈ hyperplaneSection a c := by
  obtain ⟨i, hui, hvu⟩ := he.1
  have hi : u i = false ∧ v = Function.update u i true := ⟨hui, hvu⟩
  have hioo := edgePoint_coord_mem_Ioo ha he hi
  constructor
  · intro k
    by_cases hki : k = i
    · subst hki; exact ⟨hioo.1.le, hioo.2.le⟩
    · rw [(edgePoint_coord_ne a c hi hki).1]
      exact cornerVec_mem_unitCube u k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : edgePoint a c u v i = (c - cubeCornerWeight a u) / a i := by
      rw [edgePoint_eq a c hi]; simp
    have h2 : ∑ k ∈ Finset.univ.erase i, a k * edgePoint a c u v k = cubeCornerWeight a u := by
      rw [cubeCornerWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hui0 : a i * (if u i then (1 : ℝ) else 0) = 0 := by simp [hui]
      rw [hui0, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [(edgePoint_coord_ne a c hi hki).1]
      rfl
    rw [h1, h2, mul_div_cancel₀ _ (ha i).ne']
    ring

private lemma openSegment_coord_eq_zero_or_one {m : ℕ} {x x₁ x₂ : Fin m → ℝ}
    (hx₁ : x₁ ∈ unitCube m) (hx₂ : x₂ ∈ unitCube m)
    (hseg : x ∈ openSegment ℝ x₁ x₂) (k : Fin m) :
    (x k = 0 → x₁ k = 0 ∧ x₂ k = 0) ∧ (x k = 1 → x₁ k = 1 ∧ x₂ k = 1) := by
  rcases hseg with ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
  have hk : t₁ * x₁ k + t₂ * x₂ k = x k := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb k
  have hx₁k := hx₁ k
  have hx₂k := hx₂ k
  constructor
  · intro h0
    constructor <;> nlinarith [hx₁k.1, hx₂k.1]
  · intro h1
    constructor <;> nlinarith [hx₁k.2, hx₂k.2]

private lemma cornerVec_isVertex {m : ℕ} {a : Fin m → ℝ} {c : ℝ}
    {v : Fin m → Bool} (hv : v ∈ binaryPointsOn a c) :
    IsVertex (hyperplaneSection a c) (cornerVec v) := by
  refine ⟨⟨cornerVec_mem_unitCube v, hv⟩, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  have hcoord : ∀ k, x₁ k = cornerVec v k ∧ x₂ k = cornerVec v k := by
    intro k
    have h01 := openSegment_coord_eq_zero_or_one hx₁.1 hx₂.1 hseg k
    cases hvk : v k
    · have hc : cornerVec v k = 0 := by simp [cornerVec, hvk]
      rw [hc]
      exact h01.1 hc
    · have hc : cornerVec v k = 1 := by simp [cornerVec, hvk]
      rw [hc]
      exact h01.2 hc
  exact funext fun k => (hcoord k).1

private lemma edgePoint_isVertex {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {c : ℝ}
    {u v : Fin m → Bool} (he : IsCrossingEdge a c u v) :
    IsVertex (hyperplaneSection a c) (edgePoint a c u v) := by
  have hx_mem := edgePoint_mem_hyperplaneSection ha he
  obtain ⟨i, hui, hvu⟩ := he.1
  have hi : u i = false ∧ v = Function.update u i true := ⟨hui, hvu⟩
  refine ⟨hx_mem, ?_⟩
  intro x₁ hx₁ x₂ hx₂ hseg
  have hne_i : ∀ k, k ≠ i → x₁ k = edgePoint a c u v k ∧ x₂ k = edgePoint a c u v k := by
    intro k hki
    have h01 := openSegment_coord_eq_zero_or_one hx₁.1 hx₂.1 hseg k
    have hkeq : edgePoint a c u v k = cornerVec u k := (edgePoint_coord_ne a c hi hki).1
    cases huk : u k
    · have hc : edgePoint a c u v k = 0 := by rw [hkeq]; simp [cornerVec, huk]
      rw [hc]; exact h01.1 hc
    · have hc : edgePoint a c u v k = 1 := by rw [hkeq]; simp [cornerVec, huk]
      rw [hc]; exact h01.2 hc
  have heq_at_i : ∀ y ∈ hyperplaneSection a c,
      (∀ k, k ≠ i → y k = edgePoint a c u v k) → y = edgePoint a c u v := by
    intro y hy hy_ne
    have hsum : ∑ k, a k * y k = ∑ k, a k * edgePoint a c u v k := by
      rw [hy.2, hx_mem.2]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
    have her : ∑ k ∈ Finset.univ.erase i, a k * y k =
        ∑ k ∈ Finset.univ.erase i, a k * edgePoint a c u v k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hy_ne k (Finset.mem_erase.mp hk).1]
    have hai : a i * y i = a i * edgePoint a c u v i := by linarith
    have hyi : y i = edgePoint a c u v i := mul_left_cancel₀ (ha i).ne' hai
    ext k
    by_cases hki : k = i
    · subst hki; exact hyi
    · exact hy_ne k hki
  exact heq_at_i x₁ hx₁ (fun k hki => (hne_i k hki).1)

private lemma vertex_classification {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {c : ℝ}
    {x : Fin m → ℝ} (hx : IsVertex (hyperplaneSection a c) x) :
    (∃ v ∈ binaryPointsOn a c, x = cornerVec v) ∨
      (∃ u v, IsCrossingEdge a c u v ∧ x = edgePoint a c u v) := by
  classical
  let F : Finset (Fin m) := Finset.univ.filter (fun i => 0 < x i ∧ x i < 1)
  have hnotF : ∀ k, k ∉ F → x k = 0 ∨ x k = 1 := by
    intro k hk
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hk
    have hxk := hx.1.1 k
    rcases hk with h0 | h1
    · exact Or.inl (le_antisymm h0 hxk.1)
    · exact Or.inr (le_antisymm hxk.2 h1)
  by_cases h0 : F.card = 0
  · left
    have hF_empty : F = ∅ := Finset.card_eq_zero.mp h0
    let w : Fin m → Bool := fun k => if x k = 1 then true else false
    have hxw : x = cornerVec w := by
      ext k
      have hk : x k = 0 ∨ x k = 1 := hnotF k (by rw [hF_empty]; simp)
      rcases hk with hxk | hxk
      · simp [cornerVec, w, hxk]
      · simp [cornerVec, w, hxk]
    refine ⟨w, ?_, hxw⟩
    change cubeCornerWeight a w = c
    have : ∑ k, a k * cornerVec w k = c := by rw [← hxw]; exact hx.1.2
    exact this
  · by_cases h1 : F.card = 1
    · right
      obtain ⟨i, hFi⟩ := Finset.card_eq_one.mp h1
      have hiF : 0 < x i ∧ x i < 1 := by
        have : i ∈ F := by rw [hFi]; simp
        simpa [F] using this
      let u : Fin m → Bool := fun k => if k = i then false else if x k = 1 then true else false
      let v : Fin m → Bool := Function.update u i true
      have hui : u i = false := by simp [u]
      have hu_eq : ∀ k, k ≠ i → cornerVec u k = x k := by
        intro k hki
        have hk : x k = 0 ∨ x k = 1 := hnotF k (by rw [hFi]; simp [hki])
        rcases hk with hxk | hxk
        · simp [cornerVec, u, hki, hxk]
        · simp [cornerVec, u, hki, hxk]
      have hx_sum : cubeCornerWeight a u + a i * x i = c := by
        have hsum : ∑ k, a k * x k = c := hx.1.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        rw [cubeCornerWeight, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hui0 : a i * (if u i then (1 : ℝ) else 0) = 0 := by simp [hui]
        have her : ∑ k ∈ Finset.univ.erase i, a k * (if u k then (1 : ℝ) else 0) =
            ∑ k ∈ Finset.univ.erase i, a k * x k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          rw [show (if u k then (1 : ℝ) else 0) = cornerVec u k from rfl, hu_eq k hki]
        rw [hui0, zero_add, her]
        linarith
      have hlt_u : cubeCornerWeight a u < c := by
        nlinarith [ha i, hiF.1]
      have hlt_v : c < cubeCornerWeight a v := by
        have hv_w : cubeCornerWeight a v = cubeCornerWeight a u + a i :=
          cubeCornerWeight_update_true a u hui
        nlinarith [ha i, hiF.2]
      have he : IsCrossingEdge a c u v := ⟨⟨i, hui, rfl⟩, hlt_u, hlt_v⟩
      refine ⟨u, v, he, ?_⟩
      rw [edgePoint_eq a c ⟨hui, rfl⟩]
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [Function.update_self]
        have hai_ne : a k ≠ 0 := (ha k).ne'
        have hnum : c - cubeCornerWeight a u = a k * x k := by linarith
        rw [hnum, mul_div_cancel_left₀ _ hai_ne]
      · simp [hki, hu_eq k hki]
    · exfalso
      have hgt : 1 < F.card := by omega
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hgt
      have hiF : 0 < x i ∧ x i < 1 := by simpa [F] using hi
      have hjF : 0 < x j ∧ x j < 1 := by simpa [F] using hj
      let d : Fin m → ℝ := fun k => if k = i then a j else if k = j then -a i else 0
      let δ : ℝ := min (min (x i) (1 - x i)) (min (x j) (1 - x j))
      have hδ_pos : 0 < δ := by
        simp only [δ, lt_min_iff]
        exact ⟨⟨hiF.1, by linarith [hiF.2]⟩, ⟨hjF.1, by linarith [hjF.2]⟩⟩
      let ε : ℝ := δ / (2 * (a i + a j))
      have hdenom_pos : 0 < 2 * (a i + a j) := by linarith [ha i, ha j]
      have hε_pos : 0 < ε := div_pos hδ_pos hdenom_pos
      have hε_mul : ε * (2 * (a i + a j)) = δ := div_mul_cancel₀ δ hdenom_pos.ne'
      have hε_aj : ε * a j ≤ δ := by nlinarith [ha i, ha j, hε_pos, hε_mul]
      have hε_ai : ε * a i ≤ δ := by nlinarith [ha i, ha j, hε_pos, hε_mul]
      have hδ_xi : δ ≤ x i := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ_1xi : δ ≤ 1 - x i := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ_xj : δ ≤ x j := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_1xj : δ ≤ 1 - x j := le_trans (min_le_right _ _) (min_le_right _ _)
      have hd_sum : ∑ k, a k * d k = 0 := by
        have hsplit : ∀ k : Fin m, a k * d k =
            (if k = i then a i * a j else 0) + (if k = j then -(a j * a i) else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki; simp [d, hij]
          · by_cases hkj : k = j
            · subst hkj; simp [d, Ne.symm hij]
            · simp [d, hki, hkj]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
        ring
      have hplus : x + ε • d ∈ hyperplaneSection a c := by
        refine ⟨?_, ?_⟩
        · intro k
          by_cases hki : k = i
          · subst hki
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, ite_true]
            exact ⟨by linarith [mul_pos hε_pos (ha j)], by linarith⟩
          · by_cases hkj : k = j
            · subst hkj
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, hki, ite_false, ite_true]
              exact ⟨by linarith, by linarith [mul_pos hε_pos (ha i)]⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, hki, hkj, ite_false,
                mul_zero, add_zero]
              exact hx.1.1 k
        · calc ∑ k, a k * (x + ε • d) k
              = (∑ k, a k * x k) + ε * (∑ k, a k * d k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun k _ => by
                  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            _ = c := by rw [hx.1.2, hd_sum, mul_zero, add_zero]
      have hminus : x - ε • d ∈ hyperplaneSection a c := by
        refine ⟨?_, ?_⟩
        · intro k
          by_cases hki : k = i
          · subst hki
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d, ite_true]
            exact ⟨by linarith, by linarith [mul_pos hε_pos (ha j)]⟩
          · by_cases hkj : k = j
            · subst hkj
              simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d, hki, ite_false, ite_true]
              exact ⟨by linarith [mul_pos hε_pos (ha i)], by linarith⟩
            · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, d, hki, hkj, ite_false,
                mul_zero, sub_zero]
              exact hx.1.1 k
        · calc ∑ k, a k * (x - ε • d) k
              = (∑ k, a k * x k) - ε * (∑ k, a k * d k) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ => by
                  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
            _ = c := by rw [hx.1.2, hd_sum, mul_zero, sub_zero]
      have hseg : x ∈ openSegment ℝ (x + ε • d) (x - ε • d) := by
        refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
        ext k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have heq := hx.2 hplus hminus hseg
      have hi_eq := congrFun heq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, ite_true] at hi_eq
      linarith [mul_pos hε_pos (ha j)]

private lemma isPolytope_hyperplaneSection {m : ℕ} (hm : 2 ≤ m) {a : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) {c : ℝ} (hEnd : AttainsEndpoints (hyperplaneSection a c)) :
    IsPolytope (hyperplaneSection a c) := by
  classical
  let K := hyperplaneSection a c
  have hbody : IsConvexBody K := isConvexBody_hyperplaneSection hm a c hEnd
  let Sbin : Finset (Fin m → ℝ) :=
    (Finset.univ.filter (fun v : Fin m → Bool => v ∈ binaryPointsOn a c)).image cornerVec
  let Sedge : Finset (Fin m → ℝ) :=
    (Finset.univ.filter (fun e : (Fin m → Bool) × (Fin m → Bool) =>
      IsCrossingEdge a c e.1 e.2)).image (fun e => edgePoint a c e.1 e.2)
  let S : Finset (Fin m → ℝ) := Sbin ∪ Sedge
  have hext : Set.extremePoints ℝ K = (S : Set (Fin m → ℝ)) := by
    ext x
    constructor
    · intro hx
      rcases vertex_classification ha hx with ⟨v, hv, rfl⟩ | ⟨u, v, he, rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left Sedge
          (Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩))
      · exact Finset.mem_coe.mpr (Finset.mem_union_right Sbin
          (Finset.mem_image.mpr ⟨(u, v), by simp [he], rfl⟩))
    · intro hx
      have hx' := Finset.mem_coe.mp hx
      rcases Finset.mem_union.mp hx' with hbin | hedge
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hbin
        exact cornerVec_isVertex (by simpa using hv)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hedge
        exact edgePoint_isVertex ha (by simpa using he)
  refine ⟨S, ?_⟩
  have hcl : closure (convexHull ℝ (Set.extremePoints ℝ K)) = K :=
    closure_convexHull_extremePoints hbody.2.1 hbody.1
  have hclosed : IsClosed (convexHull ℝ (S : Set (Fin m → ℝ))) :=
    IsPolytope.isClosed ⟨S, rfl⟩
  rw [hext, hclosed.closure_eq] at hcl
  exact hcl.symm

private lemma areAntipodal_of_opposite_coord {m : ℕ} {a : Fin m → ℝ} {c : ℝ}
    {x y : Fin m → ℝ} (hx : x ∈ hyperplaneSection a c) (hy : y ∈ hyperplaneSection a c)
    (hopp : ∃ k : Fin m, (x k = 0 ∧ y k = 1) ∨ (x k = 1 ∧ y k = 0)) :
    AreAntipodal (hyperplaneSection a c) x y := by
  obtain ⟨k, h01 | h10⟩ := hopp
  · refine ⟨hx, hy, coordProj k, ?_, ?_⟩
    · intro z hz
      simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, h01.1, h01.2]
      exact hz.1 k
    · simp only [coordProj, LinearMap.coe_mk, AddHom.coe_mk, h01.1, h01.2]
      norm_num
  · refine ⟨hx, hy, -(coordProj k), ?_, ?_⟩
    · intro z hz
      simp only [LinearMap.neg_apply, coordProj, LinearMap.coe_mk, AddHom.coe_mk, h10.1, h10.2]
      exact ⟨by linarith [(hz.1 k).2], by linarith [(hz.1 k).1]⟩
    · simp only [LinearMap.neg_apply, coordProj, LinearMap.coe_mk, AddHom.coe_mk, h10.1, h10.2]
      norm_num

private lemma edgePoint_inj_of_crossingEdge {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) {c : ℝ}
    {e₁ e₂ : (Fin m → Bool) × (Fin m → Bool)}
    (he₁ : IsCrossingEdge a c e₁.1 e₁.2) (he₂ : IsCrossingEdge a c e₂.1 e₂.2)
    (heq : edgePoint a c e₁.1 e₁.2 = edgePoint a c e₂.1 e₂.2) : e₁ = e₂ := by
  obtain ⟨i₁, hu₁, hv₁⟩ := he₁.1
  obtain ⟨i₂, hu₂, hv₂⟩ := he₂.1
  have hi₁ : e₁.1 i₁ = false ∧ e₁.2 = Function.update e₁.1 i₁ true := ⟨hu₁, hv₁⟩
  have hi₂ : e₂.1 i₂ = false ∧ e₂.2 = Function.update e₂.1 i₂ true := ⟨hu₂, hv₂⟩
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have hioo := edgePoint_coord_mem_Ioo ha he₁ hi₁
    have hbin : edgePoint a c e₂.1 e₂.2 i₁ = cornerVec e₂.1 i₁ :=
      (edgePoint_coord_ne a c hi₂ hne).1
    rw [heq, hbin] at hioo
    cases h : e₂.1 i₁ <;> simp [cornerVec, h] at hioo
  subst hi_eq
  have hfst : e₁.1 = e₂.1 := by
    ext k
    by_cases hki : k = i₁
    · subst hki; rw [hu₁, hu₂]
    · have h1 := (edgePoint_coord_ne a c hi₁ hki).1
      have h2 := (edgePoint_coord_ne a c hi₂ hki).1
      have hc : cornerVec e₁.1 k = cornerVec e₂.1 k := by rw [← h1, ← h2, heq]
      cases h1k : e₁.1 k <;> cases h2k : e₂.1 k <;> simp [cornerVec, h1k, h2k] at hc ⊢
  have hsnd : e₁.2 = e₂.2 := by rw [hv₁, hv₂, hfst]
  exact Prod.ext hfst hsnd

private lemma exists_max_crossingMatching {m : ℕ} (a : Fin m → ℝ) (c : ℝ) :
    ∃ M : Finset ((Fin m → Bool) × (Fin m → Bool)),
      IsCrossingMatching a c M ∧ M.card = maxCrossingMatching a c ∧
        ∀ M', IsCrossingMatching a c M' → M'.card ≤ M.card := by
  let S : Set ℕ := {k : ℕ | ∃ M, IsCrossingMatching a c M ∧ M.card = k}
  have hne : S.Nonempty := ⟨0, ∅, ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨Fintype.card ((Fin m → Bool) × (Fin m → Bool)), ?_⟩
    rintro k ⟨M, _, rfl⟩
    exact Finset.card_le_univ M
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨M, hM, hcard⟩ := hmem
  refine ⟨M, hM, hcard, ?_⟩
  intro M' hM'
  rw [hcard]
  exact le_csSup hbdd ⟨M', hM', rfl⟩

/-! ### Self-contained Kőnig's Theorem on Finite Bipartite Graphs -/

private def IsBipMatching {α β : Type*} (E : α → β → Prop) (M : Finset (α × β)) : Prop :=
  (∀ e ∈ M, E e.1 e.2) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

private def IsAltPath {α β : Type*} (E : α → β → Prop) (M : Finset (α × β)) :
    List (α × β) → Prop
  | [] => False
  | [(u, v)] => (¬ ∃ v', (u, v') ∈ M) ∧ E u v
  | (u, v) :: (u', v') :: rest =>
      IsAltPath E M ((u', v') :: rest) ∧ (u, v') ∈ M ∧ E u v

private def altRem {α β : Type*} : List (α × β) → List (α × β)
  | [] => []
  | [_] => []
  | (u, _) :: (u', v') :: rest => (u, v') :: altRem ((u', v') :: rest)

private lemma isAltPath_edges {α β : Type*} {E : α → β → Prop} {M : Finset (α × β)} :
    ∀ (p : List (α × β)), IsAltPath E M p → ∀ e ∈ p, E e.1 e.2
  | [], hp, _, _ => False.elim hp
  | [(u, v)], hp, e, he => by
    simp only [List.mem_singleton] at he
    subst he
    exact hp.2
  | (u, v) :: (u', v') :: rest, hp, e, he => by
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · exact hp.2.2
    · exact isAltPath_edges ((u', v') :: rest) hp.1 e he'

private lemma isAltPath_altRem_subset {α β : Type*} {E : α → β → Prop} {M : Finset (α × β)} :
    ∀ (p : List (α × β)), IsAltPath E M p → ∀ e ∈ altRem p, e ∈ M
  | [], hp, _, _ => False.elim hp
  | [(_, _)], _, _, he => by simp [altRem] at he
  | (u, _) :: (u', v') :: rest, hp, e, he => by
    simp only [altRem, List.mem_cons] at he
    rcases he with rfl | he'
    · exact hp.2.1
    · exact isAltPath_altRem_subset ((u', v') :: rest) hp.1 e he'

private lemma altRem_length_add_one {α β : Type*} :
    ∀ (a : α × β) (rest : List (α × β)), (altRem (a :: rest)).length + 1 = (a :: rest).length
  | (_, _), [] => rfl
  | (_, _), (u', v') :: rest => by
    simp only [altRem, List.length_cons]
    have := altRem_length_add_one (u', v') rest
    simp only [List.length_cons] at this
    omega

private lemma mem_snd_tail_of_mem_altRem {α β : Type*} :
    ∀ (a : α × β) (t : List (α × β)) (e : α × β),
      e ∈ altRem (a :: t) → e.2 ∈ t.map Prod.snd
  | _, [], _, h => by simp [altRem] at h
  | (_, _), (u', v') :: r, e, h => by
    simp only [altRem, List.mem_cons] at h
    rcases h with rfl | h'
    · simp
    · exact List.mem_cons_of_mem _ (mem_snd_tail_of_mem_altRem (u', v') r e h')

private lemma isAltPath_fst_covered {α β : Type*} {E : α → β → Prop} {M : Finset (α × β)} :
    ∀ (p : List (α × β)), IsAltPath E M p →
      ∀ e ∈ p, (¬ ∃ v', (e.1, v') ∈ M) ∨ ∃ v', (e.1, v') ∈ altRem p
  | [], hp, _, _ => False.elim hp
  | [(u, v)], hp, e, he => by
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inl hp.1
  | (u, v) :: (u', v') :: rest, hp, e, he => by
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · exact Or.inr ⟨v', by simp [altRem]⟩
    · rcases isAltPath_fst_covered ((u', v') :: rest) hp.1 e he' with hunm | ⟨w, hw⟩
      · exact Or.inl hunm
      · exact Or.inr ⟨w, by simp [altRem, hw]⟩

private lemma isAltPath_snd_covered {α β : Type*} {E : α → β → Prop} {M : Finset (α × β)} :
    ∀ (u₀ : α) (v₀ : β) (rest : List (α × β)), IsAltPath E M ((u₀, v₀) :: rest) →
      ∀ e ∈ (u₀, v₀) :: rest, e.2 = v₀ ∨ ∃ u', (u', e.2) ∈ altRem ((u₀, v₀) :: rest)
  | u₀, v₀, [], _, e, he => by
    simp only [List.mem_singleton] at he
    subst he
    exact Or.inl rfl
  | u₀, v₀, (u₁, v₁) :: rest, hp, e, he => by
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · exact Or.inl rfl
    · rcases isAltPath_snd_covered u₁ v₁ rest hp.1 e he' with h_eq | ⟨u', hu'⟩
      · exact Or.inr ⟨u₀, by simp [altRem, h_eq]⟩
      · exact Or.inr ⟨u', by simp [altRem, hu']⟩

private lemma isAltPath_exists_suffix_of_mem_snd {α β : Type*} {E : α → β → Prop}
    {M : Finset (α × β)} :
    ∀ (p : List (α × β)), IsAltPath E M p → (p.map Prod.snd).Nodup →
      ∀ {v : β}, v ∈ p.map Prod.snd →
        ∃ u rest, IsAltPath E M ((u, v) :: rest) ∧ (((u, v) :: rest).map Prod.snd).Nodup
  | [], hp, _, _, _ => False.elim hp
  | [(u₀, v₀)], hp, hnodup, _, hv => by
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨u₀, [], hp, hnodup⟩
  | (u₀, v₀) :: (u₁, v₁) :: rest, hp, hnodup, v, hv => by
    rw [List.map_cons, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨u₀, (u₁, v₁) :: rest, hp, hnodup⟩
    · exact isAltPath_exists_suffix_of_mem_snd ((u₁, v₁) :: rest) hp.1
        (List.nodup_cons.mp hnodup).2 hv'

private lemma isAltPath_exists_nodup_snd {α β : Type*} {E : α → β → Prop} {M : Finset (α × β)} :
    ∀ (u : α) (v : β) (rest : List (α × β)), IsAltPath E M ((u, v) :: rest) →
      ∃ u' rest', IsAltPath E M ((u', v) :: rest') ∧ (((u', v) :: rest').map Prod.snd).Nodup
  | u, v, [], hp => ⟨u, [], hp, by simp⟩
  | u, v, (u₁, v₁) :: rest, hp => by
    rcases hp with ⟨hpath, hM_edge, he⟩
    obtain ⟨u₂, rest₂, hpath₂, hnodup₂⟩ := isAltPath_exists_nodup_snd u₁ v₁ rest hpath
    by_cases hv : v ∈ ((u₂, v₁) :: rest₂).map Prod.snd
    · exact isAltPath_exists_suffix_of_mem_snd ((u₂, v₁) :: rest₂) hpath₂ hnodup₂ hv
    · refine ⟨u, (u₂, v₁) :: rest₂, ⟨hpath₂, hM_edge, he⟩, ?_⟩
      rw [List.map_cons, List.nodup_cons]
      exact ⟨hv, hnodup₂⟩

private lemma isAltPath_fst_nodup {α β : Type*} {E : α → β → Prop}
    {M : Finset (α × β)} (hM : IsBipMatching E M) :
    ∀ (p : List (α × β)), IsAltPath E M p → (p.map Prod.snd).Nodup → (p.map Prod.fst).Nodup
  | [], hp, _ => False.elim hp
  | [(_, _)], _, _ => by simp
  | (u, v) :: (u', v') :: rest, hp, hnodup => by
    rcases hp with ⟨hpath, hM_edge, _⟩
    have hnodup_tail : (((u', v') :: rest).map Prod.snd).Nodup :=
      (List.nodup_cons.mp hnodup).2
    have hfst_tail : (((u', v') :: rest).map Prod.fst).Nodup :=
      isAltPath_fst_nodup hM ((u', v') :: rest) hpath hnodup_tail
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, hfst_tail⟩
    intro hu_mem
    rw [List.mem_map] at hu_mem
    rcases hu_mem with ⟨e, he_mem, he_fst⟩
    rcases isAltPath_fst_covered ((u', v') :: rest) hpath e he_mem with hunm | ⟨w, hw_rem⟩
    · exact hunm ⟨v', he_fst.symm ▸ hM_edge⟩
    · have hw_M : (e.1, w) ∈ M :=
        isAltPath_altRem_subset ((u', v') :: rest) hpath (e.1, w) hw_rem
      have h_eq : (e.1, w) = (u, v') := by
        by_contra hne
        exact (hM.2 (e.1, w) hw_M (u, v') hM_edge hne).1 he_fst
      have hw_eq : w = v' := congrArg Prod.snd h_eq
      have hw_in_rest : w ∈ rest.map Prod.snd :=
        mem_snd_tail_of_mem_altRem (u', v') rest (e.1, w) hw_rem
      have hv'_not_in : v' ∉ rest.map Prod.snd := (List.nodup_cons.mp hnodup_tail).1
      exact hv'_not_in (hw_eq ▸ hw_in_rest)

private lemma isAltPath_not_mem_M {α β : Type*} {E : α → β → Prop}
    {M : Finset (α × β)} (hM : IsBipMatching E M) :
    ∀ (p : List (α × β)), IsAltPath E M p → (p.map Prod.snd).Nodup → ∀ e ∈ p, e ∉ M
  | [], hp, _, _, _ => False.elim hp
  | [(u₀, v₀)], hp, _, e, he => by
    simp only [List.mem_singleton] at he
    subst he
    intro hmem
    exact hp.1 ⟨v₀, hmem⟩
  | (u, v) :: (u', v') :: rest, hp, hnodup, e, he => by
    rcases hp with ⟨hpath, hM_edge, _⟩
    rw [List.mem_cons] at he
    rcases he with rfl | he'
    · intro hmem
      have h_eq : (u, v) = (u, v') := by
        by_contra hne
        exact (hM.2 (u, v) hmem (u, v') hM_edge hne).1 rfl
      have hv_eq : v = v' := congrArg Prod.snd h_eq
      have hv_not_in : v ∉ ((u', v') :: rest).map Prod.snd := (List.nodup_cons.mp hnodup).1
      exact hv_not_in (hv_eq ▸ by simp)
    · exact isAltPath_not_mem_M hM ((u', v') :: rest) hpath (List.nodup_cons.mp hnodup).2 e he'

private lemma eq_of_nodup_map {α β : Type*} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: t, hnodup, x, y, hx, hy, hxy => by
    rw [List.map_cons, List.nodup_cons] at hnodup
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · rfl
    · exfalso; exact hnodup.1 (List.mem_map.mpr ⟨y, hy', hxy.symm⟩)
    · exfalso; exact hnodup.1 (List.mem_map.mpr ⟨x, hx', hxy⟩)
    · exact eq_of_nodup_map hnodup.2 hx' hy' hxy

private def ReachR {α β : Type*} (E : α → β → Prop) (M : Finset (α × β)) (v : β) : Prop :=
  ∃ (u : α) (rest : List (α × β)), IsAltPath E M ((u, v) :: rest)

private lemma konig_bipartite {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : α → β → Prop) (M : Finset (α × β)) (hM : IsBipMatching E M)
    (hmax : ∀ M', IsBipMatching E M' → M'.card ≤ M.card) :
    ∃ (CL : Finset α) (CR : Finset β),
      CL.card + CR.card = M.card ∧
      (∀ u ∈ CL, ∃ v, (u, v) ∈ M) ∧
      (∀ v ∈ CR, ∃ u, (u, v) ∈ M) ∧
      (∀ u v, E u v → u ∈ CL ∨ v ∈ CR) := by
  classical
  have hreach_matched : ∀ v, ReachR E M v → ∃ u, (u, v) ∈ M := by
    intro v hreach
    by_contra hv_unm
    obtain ⟨u₀, rest₀, hp₀⟩ := hreach
    obtain ⟨u, rest, hp, hnodup_snd⟩ := isAltPath_exists_nodup_snd u₀ v rest₀ hp₀
    let p : List (α × β) := (u, v) :: rest
    have hnodup_fst : (p.map Prod.fst).Nodup := isAltPath_fst_nodup hM p hp hnodup_snd
    have hp_nodup : p.Nodup := List.Nodup.of_map Prod.snd hnodup_snd
    have hp_not_M : ∀ e ∈ p, e ∉ M := isAltPath_not_mem_M hM p hp hnodup_snd
    let R : Finset (α × β) := (altRem p).toFinset
    let P : Finset (α × β) := p.toFinset
    have hR_sub : R ⊆ M := fun e he =>
      isAltPath_altRem_subset p hp e (List.mem_toFinset.mp he)
    let M' : Finset (α × β) := (M \ R) ∪ P
    have hM'_match : IsBipMatching E M' := by
      constructor
      · intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · exact hM.1 e (Finset.mem_sdiff.mp he1).1
        · exact isAltPath_edges p hp e (List.mem_toFinset.mp he2)
      · have hcross : ∀ e₁ ∈ M \ R, ∀ e₂ ∈ P, e₁.1 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
          intro e₁ he₁ e₂ he₂
          obtain ⟨he₁M, he₁R⟩ := Finset.mem_sdiff.mp he₁
          have he₂p : e₂ ∈ p := List.mem_toFinset.mp he₂
          constructor
          · intro hfst
            rcases isAltPath_fst_covered p hp e₂ he₂p with hunm | ⟨w, hw⟩
            · exact hunm ⟨e₁.2, hfst ▸ he₁M⟩
            · have hwM : (e₂.1, w) ∈ M := isAltPath_altRem_subset p hp (e₂.1, w) hw
              have heq : e₁ = (e₂.1, w) := by
                by_contra hne
                exact (hM.2 e₁ he₁M (e₂.1, w) hwM hne).1 hfst
              exact he₁R (heq ▸ List.mem_toFinset.mpr hw)
          · intro hsnd
            rcases isAltPath_snd_covered u v rest hp e₂ he₂p with hv_eq | ⟨w, hw⟩
            · exact hv_unm ⟨e₁.1, by
                have hpair : (e₁.1, v) = e₁ := Prod.ext rfl (hsnd.trans hv_eq).symm
                rw [hpair]
                exact he₁M⟩
            · have hwM : (w, e₂.2) ∈ M := isAltPath_altRem_subset p hp (w, e₂.2) hw
              have heq : e₁ = (w, e₂.2) := by
                by_contra hne
                exact (hM.2 e₁ he₁M (w, e₂.2) hwM hne).2 hsnd
              exact he₁R (heq ▸ List.mem_toFinset.mpr hw)
        intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp he₂ with h2 | h2
        · exact hM.2 e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1 hne
        · exact hcross e₁ h1 e₂ h2
        · have hc := hcross e₂ h2 e₁ h1
          exact ⟨hc.1.symm, hc.2.symm⟩
        · have hp1 : e₁ ∈ p := List.mem_toFinset.mp h1
          have hp2 : e₂ ∈ p := List.mem_toFinset.mp h2
          exact ⟨fun hf => hne (eq_of_nodup_map hnodup_fst hp1 hp2 hf),
            fun hs => hne (eq_of_nodup_map hnodup_snd hp1 hp2 hs)⟩
    have hdisj : Disjoint (M \ R) P := by
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      exact hp_not_M e (List.mem_toFinset.mp he2) (Finset.mem_sdiff.mp he1).1
    have hM_card : (M \ R).card + R.card = M.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hR_sub]
    have hM'_card : M'.card = (M \ R).card + P.card := Finset.card_union_of_disjoint hdisj
    have hR_le : R.card ≤ (altRem p).length := List.toFinset_card_le (altRem p)
    have hP_eq : P.card = p.length := List.toFinset_card_of_nodup hp_nodup
    have hlen : (altRem p).length + 1 = p.length := altRem_length_add_one (u, v) rest
    have hle := hmax M' hM'_match
    omega
  let M₀ : Finset (α × β) := M.filter (fun e => ¬ ReachR E M e.2)
  let M₁ : Finset (α × β) := M.filter (fun e => ReachR E M e.2)
  let CL : Finset α := M₀.image Prod.fst
  let CR : Finset β := M₁.image Prod.snd
  have hCL_card : CL.card = M₀.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    by_contra hne
    exact (hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne).1 heq
  have hCR_card : CR.card = M₁.card := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    by_contra hne
    exact (hM.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne).2 heq
  have hM_split : M₀.card + M₁.card = M.card := by
    have hdisj : Disjoint M₀ M₁ :=
      Finset.disjoint_left.mpr fun e h0 h1 =>
        (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
    have hunion : M₀ ∪ M₁ = M := by
      ext e
      simp only [M₀, M₁, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨CL, CR, by rw [hCL_card, hCR_card, hM_split], ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨e.2, (Finset.mem_filter.mp he).1⟩
  · intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨e.1, (Finset.mem_filter.mp he).1⟩
  · intro u v he
    by_cases hum : ∃ v', (u, v') ∈ M
    · obtain ⟨v', huv'⟩ := hum
      by_cases hrv' : ReachR E M v'
      · right
        obtain ⟨u', rest, hpath⟩ := hrv'
        have hrv : ReachR E M v := ⟨u, (u', v') :: rest, ⟨hpath, huv', he⟩⟩
        obtain ⟨u'', hu''v⟩ := hreach_matched v hrv
        exact Finset.mem_image.mpr ⟨(u'', v), Finset.mem_filter.mpr ⟨hu''v, hrv⟩, rfl⟩
      · left
        exact Finset.mem_image.mpr ⟨(u, v'), Finset.mem_filter.mpr ⟨huv', hrv'⟩, rfl⟩
    · right
      have hrv : ReachR E M v := ⟨u, [], ⟨hum, he⟩⟩
      obtain ⟨u'', hu''v⟩ := hreach_matched v hrv
      exact Finset.mem_image.mpr ⟨(u'', v), Finset.mem_filter.mpr ⟨hu''v, hrv⟩, rfl⟩

private lemma isCrossingMatching_iff_bip {m : ℕ} (a : Fin m → ℝ) (c : ℝ)
    (M : Finset ((Fin m → Bool) × (Fin m → Bool))) :
    IsCrossingMatching a c M ↔ IsBipMatching (IsCrossingEdge a c) M := by
  constructor
  · intro hM
    exact ⟨hM.1, fun e₁ he₁ e₂ he₂ hne => ⟨(hM.2 e₁ he₁ e₂ he₂ hne).1, (hM.2 e₁ he₁ e₂ he₂ hne).2.2.2⟩⟩
  · intro hM
    refine ⟨hM.1, fun e₁ he₁ e₂ he₂ hne => ?_⟩
    have h12 := hM.2 e₁ he₁ e₂ he₂ hne
    have hc₁ := hM.1 e₁ he₁
    have hc₂ := hM.1 e₂ he₂
    refine ⟨h12.1, ?_, ?_, h12.2⟩
    · intro h
      have hw : cubeCornerWeight a e₁.1 = cubeCornerWeight a e₂.2 := congrArg _ h
      linarith [hc₁.2.1, hc₂.2.2]
    · intro h
      have hw : cubeCornerWeight a e₁.2 = cubeCornerWeight a e₂.1 := congrArg _ h
      linarith [hc₁.2.2, hc₂.2.1]

/-! ### Inward Direction Vector for Mixed Binary Words -/

private noncomputable def zeroWeight {m : ℕ} (a : Fin m → ℝ) (w : Fin m → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => w i = false), a i

private noncomputable def oneWeight {m : ℕ} (a : Fin m → ℝ) (w : Fin m → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => w i = true), a i

private noncomputable def inwardDir {m : ℕ} (a : Fin m → ℝ) (w : Fin m → Bool) : Fin m → ℝ :=
  fun i => if w i then -1 / oneWeight a w else 1 / zeroWeight a w

private lemma zeroWeight_pos {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    {w : Fin m → Bool} (hw : IsMixedWord w) : 0 < zeroWeight a w := by
  obtain ⟨i, hi⟩ := hw.1
  have hle : a i ≤ zeroWeight a w :=
    Finset.single_le_sum (f := a) (fun k _ => (ha k).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  linarith [ha i]

private lemma oneWeight_pos {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    {w : Fin m → Bool} (hw : IsMixedWord w) : 0 < oneWeight a w := by
  obtain ⟨j, hj⟩ := hw.2
  have hle : a j ≤ oneWeight a w :=
    Finset.single_le_sum (f := a) (fun k _ => (ha k).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  linarith [ha j]

private lemma inwardDir_mem_ker {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    {w : Fin m → Bool} (hw : IsMixedWord w) :
    inwardDir a w ∈ LinearMap.ker (weightLin a) := by
  rw [LinearMap.mem_ker]
  change ∑ i, a i * inwardDir a w i = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => w i = true)]
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => w i = true), a i * inwardDir a w i =
      oneWeight a w * (-1 / oneWeight a w) := by
    have hrewrite : oneWeight a w * (-1 / oneWeight a w) =
        ∑ i ∈ Finset.univ.filter (fun i => w i = true), a i * (-1 / oneWeight a w) := by
      rw [← Finset.sum_mul]
      rfl
    rw [hrewrite]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [inwardDir, hi, ite_true]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ w i = true), a i * inwardDir a w i =
      zeroWeight a w * (1 / zeroWeight a w) := by
    have hflt : Finset.univ.filter (fun i => ¬ w i = true) =
        Finset.univ.filter (fun i => w i = false) := by
      ext i; cases w i <;> simp
    rw [hflt]
    have hrewrite : zeroWeight a w * (1 / zeroWeight a w) =
        ∑ i ∈ Finset.univ.filter (fun i => w i = false), a i * (1 / zeroWeight a w) := by
      rw [← Finset.sum_mul]
      rfl
    rw [hrewrite]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [inwardDir, hi, Bool.false_eq_true, ite_false]
  rw [h1, h2]
  have h0ne : zeroWeight a w ≠ 0 := (zeroWeight_pos ha hw).ne'
  have h1ne : oneWeight a w ≠ 0 := (oneWeight_pos ha hw).ne'
  field_simp
  ring

private lemma inwardDir_sign {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    {w : Fin m → Bool} (hw : IsMixedWord w) (k : Fin m) :
    (w k = false → 0 < inwardDir a w k) ∧ (w k = true → inwardDir a w k < 0) := by
  have hzw := zeroWeight_pos ha hw
  have how := oneWeight_pos ha hw
  constructor
  · intro hk
    simp only [inwardDir, hk, Bool.false_eq_true, ite_false]
    exact div_pos zero_lt_one hzw
  · intro hk
    simp only [inwardDir, hk, ite_true]
    exact div_neg_of_neg_of_pos (by norm_num) how

end Helpers

/-- Proof of Theorem 1.3 (`\label{one}`), exact count and antipodal vertices:
for a single hyperplane section `K = {x ∈ [0, 1]^m | ∑ a_i x_i = c}` with `m ≥ 2`, `a_i > 0`,
and every coordinate attaining both `0` and `1`, `I(K) = b + ν` and `K` has `b + ν` pairwise
antipodal vertices. -/
theorem theorem_1_3_proof
    {m : ℕ} (hm : 2 ≤ m) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (c : ℝ)
    (hEnd : AttainsEndpoints (hyperplaneSection a c)) :
    illuminationNumber (hyperplaneSection a c) =
        (binaryPointsOn a c).ncard + maxCrossingMatching a c ∧
      ∃ A : Finset (Fin m → ℝ),
        A.card = (binaryPointsOn a c).ncard + maxCrossingMatching a c ∧
        (∀ x ∈ A, IsVertex (hyperplaneSection a c) x) ∧
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal (hyperplaneSection a c) x y) := by
  classical
  let K := hyperplaneSection a c
  have hbody : IsConvexBody K := isConvexBody_hyperplaneSection hm a c hEnd
  have hdim : 1 ≤ affineDim K := one_le_affineDim_hyperplaneSection hm ha hEnd
  have hpoly : IsPolytope K := isPolytope_hyperplaneSection hm ha hEnd
  obtain ⟨M, hM, hM_card, hM_max⟩ := exists_max_crossingMatching a c
  let B : Finset (Fin m → Bool) := Finset.univ.filter (fun v => v ∈ binaryPointsOn a c)
  have hB_card : B.card = (binaryPointsOn a c).ncard := by
    have hB_coe : (B : Set (Fin m → Bool)) = binaryPointsOn a c := by
      ext v; simp [B]
    rw [← hB_coe]
    simp
  let Abin : Finset (Fin m → ℝ) := B.image cornerVec
  let Aedge : Finset (Fin m → ℝ) := M.image (fun e => edgePoint a c e.1 e.2)
  let A : Finset (Fin m → ℝ) := Abin ∪ Aedge
  have hAbin_card : Abin.card = (binaryPointsOn a c).ncard := by
    rw [Finset.card_image_of_injective _ cornerVec_injective, hB_card]
  have hAedge_card : Aedge.card = maxCrossingMatching a c := by
    rw [← hM_card]
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    exact edgePoint_inj_of_crossingEdge ha (hM.1 e₁ he₁) (hM.1 e₂ he₂) heq
  have hA_disj : Disjoint Abin Aedge := by
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨e, heM, heq⟩ := Finset.mem_image.mp h2
    have hce := hM.1 e heM
    obtain ⟨i, hui, hvu⟩ := hce.1
    have hioo := edgePoint_coord_mem_Ioo ha hce ⟨hui, hvu⟩
    rw [heq] at hioo
    cases hvi : v i <;> simp [cornerVec, hvi] at hioo
  have hA_card : A.card = (binaryPointsOn a c).ncard + maxCrossingMatching a c := by
    rw [Finset.card_union_of_disjoint hA_disj, hAbin_card, hAedge_card]
  have hA_vert : ∀ x ∈ A, IsVertex K x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hbin | hedge
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hbin
      exact cornerVec_isVertex (by simpa [B] using hv)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hedge
      exact edgePoint_isVertex ha (hM.1 e he)
  have hA_ant : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → AreAntipodal K x y := by
    have hbin_edge : ∀ (v : Fin m → Bool), v ∈ B →
        ∀ e ∈ M, ∃ k : Fin m,
          (cornerVec v k = 0 ∧ edgePoint a c e.1 e.2 k = 1) ∨
          (cornerVec v k = 1 ∧ edgePoint a c e.1 e.2 k = 0) := by
      intro v hvB e heM
      have hv_on : cubeCornerWeight a v = c := (Finset.mem_filter.mp hvB).2
      have hce := hM.1 e heM
      obtain ⟨i, hui, hvu⟩ := hce.1
      have hi : e.1 i = false ∧ e.2 = Function.update e.1 i true := ⟨hui, hvu⟩
      by_contra hno
      push_neg at hno
      have hagree : ∀ k, k ≠ i → v k = e.1 k := by
        intro k hki
        have hkeq := (edgePoint_coord_ne a c hi hki).1
        have hnk := hno k
        cases hvk : v k <;> cases hek : e.1 k
        · rfl
        · exfalso
          exact hnk.1 (by simp [cornerVec, hvk]) (by rw [hkeq]; simp [cornerVec, hek])
        · exfalso
          exact hnk.2 (by simp [cornerVec, hvk]) (by rw [hkeq]; simp [cornerVec, hek])
        · rfl
      cases hvi : v i
      · have hve1 : v = e.1 := by
          ext k
          by_cases hki : k = i
          · subst hki; rw [hvi, hui]
          · exact hagree k hki
        rw [hve1] at hv_on
        linarith [hce.2.1]
      · have hve2 : v = e.2 := by
          ext k
          by_cases hki : k = i
          · subst hki; rw [hvi, hvu]; simp
          · rw [hagree k hki, hvu]; simp [hki]
        rw [hve2] at hv_on
        linarith [hce.2.2]
    intro x hx y hy hne
    refine areAntipodal_of_opposite_coord (hA_vert x hx).1 (hA_vert y hy).1 ?_
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
      rcases Finset.mem_union.mp hy with hy1 | hy2
    · obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hy1
      have hvne : v₁ ≠ v₂ := fun h => hne (by rw [h])
      have hex : ∃ k, v₁ k ≠ v₂ k := by
        by_contra h
        push_neg at h
        exact hvne (funext h)
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, ?_⟩
      cases h1 : v₁ k <;> cases h2 : v₂ k
      · exact False.elim (hk (by rw [h1, h2]))
      · exact Or.inl ⟨by simp [cornerVec, h1], by simp [cornerVec, h2]⟩
      · exact Or.inr ⟨by simp [cornerVec, h1], by simp [cornerVec, h2]⟩
      · exact False.elim (hk (by rw [h1, h2]))
    · obtain ⟨v, hvB, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hy2
      exact hbin_edge v hvB e heM
    · obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨v, hvB, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨k, h01 | h10⟩ := hbin_edge v hvB e heM
      · exact ⟨k, Or.inr ⟨h01.2, h01.1⟩⟩
      · exact ⟨k, Or.inl ⟨h10.2, h10.1⟩⟩
    · obtain ⟨e₁, he₁M, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨e₂, he₂M, rfl⟩ := Finset.mem_image.mp hy2
      have hene : e₁ ≠ e₂ := fun h => hne (by rw [h])
      have hdisj_e := hM.2 e₁ he₁M e₂ he₂M hene
      have hce₁ := hM.1 e₁ he₁M
      have hce₂ := hM.1 e₂ he₂M
      obtain ⟨i₁, hu₁, hv₁⟩ := hce₁.1
      obtain ⟨i₂, hu₂, hv₂⟩ := hce₂.1
      have hi₁ : e₁.1 i₁ = false ∧ e₁.2 = Function.update e₁.1 i₁ true := ⟨hu₁, hv₁⟩
      have hi₂ : e₂.1 i₂ = false ∧ e₂.2 = Function.update e₂.1 i₂ true := ⟨hu₂, hv₂⟩
      by_contra hno
      push_neg at hno
      have hagree : ∀ k, k ≠ i₁ → k ≠ i₂ → e₁.1 k = e₂.1 k := by
        intro k hk1 hk2
        have h1eq := (edgePoint_coord_ne a c hi₁ hk1).1
        have h2eq := (edgePoint_coord_ne a c hi₂ hk2).1
        have hnk := hno k
        cases h1k : e₁.1 k <;> cases h2k : e₂.1 k
        · rfl
        · exfalso
          exact hnk.1 (by rw [h1eq]; simp [cornerVec, h1k]) (by rw [h2eq]; simp [cornerVec, h2k])
        · exfalso
          exact hnk.2 (by rw [h1eq]; simp [cornerVec, h1k]) (by rw [h2eq]; simp [cornerVec, h2k])
        · rfl
      by_cases hi12 : i₁ = i₂
      · subst hi12
        have heq1 : e₁.1 = e₂.1 := by
          ext k
          by_cases hki : k = i₁
          · subst hki; rw [hu₁, hu₂]
          · exact hagree k hki hki
        exact hdisj_e.1 heq1
      · let w : Fin m → Bool := fun k => if k = i₁ then e₂.1 i₁ else e₁.1 k
        have hw1 : w = e₁.1 ∨ w = e₁.2 := by
          cases h21 : e₂.1 i₁
          · left
            ext k
            by_cases hki : k = i₁
            · subst hki; simp [w, h21, hu₁]
            · simp [w, hki]
          · right
            ext k
            by_cases hki : k = i₁
            · subst hki; simp [w, h21, hv₁]
            · simp [w, hki, hv₁]
        have hw2 : w = e₂.1 ∨ w = e₂.2 := by
          cases h12 : e₁.1 i₂
          · left
            ext k
            by_cases hk2 : k = i₂
            · subst hk2; simp [w, Ne.symm hi12, h12, hu₂]
            · by_cases hk1 : k = i₁
              · subst hk1; simp [w]
              · simp [w, hk1, hagree k hk1 hk2]
          · right
            ext k
            by_cases hk2 : k = i₂
            · subst hk2; simp [w, Ne.symm hi12, h12, hv₂]
            · by_cases hk1 : k = i₁
              · subst hk1; simp [w, hv₂, hi12]
              · simp [w, hk1, hv₂, hk2, hagree k hk1 hk2]
        rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
        · exact hdisj_e.1 (h1.symm.trans h2)
        · exact hdisj_e.2.1 (h1.symm.trans h2)
        · exact hdisj_e.2.2.1 (h1.symm.trans h2)
        · exact hdisj_e.2.2.2 (h1.symm.trans h2)
  have hlower : (binaryPointsOn a c).ncard + maxCrossingMatching a c ≤ illuminationNumber K := by
    rw [← hA_card]
    exact card_le_illuminationNumber_of_pairwise_antipodal hbody hdim A hA_ant
  have hM_bip : IsBipMatching (IsCrossingEdge a c) M :=
    (isCrossingMatching_iff_bip a c M).mp hM
  have hM_bip_max : ∀ M', IsBipMatching (IsCrossingEdge a c) M' → M'.card ≤ M.card :=
    fun M' hM' => hM_max M' ((isCrossingMatching_iff_bip a c M').mpr hM')
  obtain ⟨CL, CR, hC_card, hCL_m, hCR_m, hC_cov⟩ :=
    konig_bipartite (IsCrossingEdge a c) M hM_bip hM_bip_max
  let W : Finset (Fin m → Bool) := B ∪ (CL ∪ CR)
  have hW_card : W.card ≤ (binaryPointsOn a c).ncard + maxCrossingMatching a c := by
    have h1 : W.card ≤ B.card + (CL ∪ CR).card := Finset.card_union_le B (CL ∪ CR)
    have h2 : (CL ∪ CR).card ≤ CL.card + CR.card := Finset.card_union_le CL CR
    omega
  have hW_mixed : ∀ w ∈ W, IsMixedWord w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwB | hwC
    · exact isMixedWord_of_binaryPointsOn hm ha hEnd (by simpa [B] using hwB)
    · rcases Finset.mem_union.mp hwC with hwL | hwR
      · obtain ⟨v, hvM⟩ := hCL_m w hwL
        exact (isMixedWord_of_crossingEdge ha hEnd (hM.1 (w, v) hvM)).1
      · obtain ⟨u, huM⟩ := hCR_m w hwR
        exact (isMixedWord_of_crossingEdge ha hEnd (hM.1 (u, w) huM)).2
  let V : Finset (Fin m → ℝ) := W.image (inwardDir a)
  obtain ⟨x₀, hx₀, hx₀_open⟩ := exists_strict_interior_point hm hEnd
  let Aff : AffineSubspace ℝ (Fin m → ℝ) := AffineSubspace.mk' x₀ (LinearMap.ker (weightLin a))
  have hKA : K = unitCube m ∩ (Aff : Set (Fin m → ℝ)) :=
    hyperplaneSection_eq_inter_affineSubspace hx₀
  have hAff_open : ∃ x ∈ Aff, ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨x₀, ?_, hx₀_open⟩
    rw [AffineSubspace.mem_mk', vsub_self]
    exact Submodule.zero_mem _
  have hV_verts : ∀ x, IsVertex K x → ∃ d ∈ (V : Set (Fin m → ℝ)), IlluminatesBy K d x := by
    intro x hx
    have hillum_of_w : ∀ w ∈ W,
        (∀ k, x k = 0 → w k = false) → (∀ k, x k = 1 → w k = true) →
        ∃ d ∈ (V : Set (Fin m → ℝ)), IlluminatesBy K d x := by
      intro w hwW h0 h1
      have hw_mix := hW_mixed w hwW
      refine ⟨inwardDir a w, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨w, hwW, rfl⟩), ?_⟩
      rw [hKA]
      have hx_in : x ∈ unitCube m ∩ (Aff : Set (Fin m → ℝ)) := hKA ▸ hx.1
      have hdir_in : inwardDir a w ∈ Aff.direction := by
        rw [AffineSubspace.direction_mk']
        exact inwardDir_mem_ker ha hw_mix
      exact illuminatesBy_cubeSection Aff hAff_open hx_in hdir_in
        (fun k hk0 => (inwardDir_sign ha hw_mix k).1 (h0 k hk0))
        (fun k hk1 => (inwardDir_sign ha hw_mix k).2 (h1 k hk1))
    rcases vertex_classification ha hx with ⟨v, hv, rfl⟩ | ⟨u, v, he, rfl⟩
    · refine hillum_of_w v (Finset.mem_union_left _ (by simpa [B] using hv)) ?_ ?_
      · intro k hk0
        cases hvk : v k
        · rfl
        · simp [cornerVec, hvk] at hk0
      · intro k hk1
        cases hvk : v k
        · simp [cornerVec, hvk] at hk1
        · rfl
    · obtain ⟨i, hui, hvu⟩ := he.1
      have hi : u i = false ∧ v = Function.update u i true := ⟨hui, hvu⟩
      have hioo := edgePoint_coord_mem_Ioo ha he hi
      have hcov := hC_cov u v he
      rcases hcov with huL | hvR
      · refine hillum_of_w u (Finset.mem_union_right _ (Finset.mem_union_left _ huL)) ?_ ?_
        · intro k hk0
          have hki : k ≠ i := fun h => by subst h; linarith [hioo.1]
          have hkeq := (edgePoint_coord_ne a c hi hki).1
          rw [hkeq] at hk0
          cases huk : u k
          · rfl
          · simp [cornerVec, huk] at hk0
        · intro k hk1
          have hki : k ≠ i := fun h => by subst h; linarith [hioo.2]
          have hkeq := (edgePoint_coord_ne a c hi hki).1
          rw [hkeq] at hk1
          cases huk : u k
          · simp [cornerVec, huk] at hk1
          · rfl
      · refine hillum_of_w v (Finset.mem_union_right _ (Finset.mem_union_right _ hvR)) ?_ ?_
        · intro k hk0
          have hki : k ≠ i := fun h => by subst h; linarith [hioo.1]
          have hkeq := (edgePoint_coord_ne a c hi hki).1.trans (edgePoint_coord_ne a c hi hki).2
          rw [hkeq] at hk0
          cases hvk : v k
          · rfl
          · simp [cornerVec, hvk] at hk0
        · intro k hk1
          have hki : k ≠ i := fun h => by subst h; linarith [hioo.2]
          have hkeq := (edgePoint_coord_ne a c hi hki).1.trans (edgePoint_coord_ne a c hi hki).2
          rw [hkeq] at hk1
          cases hvk : v k
          · simp [cornerVec, hvk] at hk1
          · rfl
  have hV_illum : Illuminates K (V : Set (Fin m → ℝ)) := illuminates_of_vertices hpoly hV_verts
  have hfront : (intrinsicFrontier ℝ K).Nonempty := hbody.intrinsicFrontier_nonempty hdim
  have hupper : illuminationNumber K ≤ (binaryPointsOn a c).ncard + maxCrossingMatching a c :=
    le_trans (illuminationNumber_le_of_illuminates hfront hV_illum)
      (le_trans Finset.card_image_le hW_card)
  exact ⟨le_antisymm hupper hlower, A, hA_card, hA_vert, hA_ant⟩

/-- Proof of Theorem 1.3 (`\label{one}`), product multiplicativity:
illumination numbers multiply in finite Cartesian products of admissible hyperplane sections
and unit segments. -/
theorem theorem_1_3_products_proof
    {r : ℕ} (m : Fin r → ℕ) (F : ∀ j : Fin r, Set (Fin (m j) → ℝ))
    (hF : ∀ j, IsSectionOrSegment (F j)) :
    illuminationNumber (Set.pi Set.univ F) = ∏ j : Fin r, illuminationNumber (F j) := by
  refine illuminationNumber_univ_pi_eq_of_antipodal ?_ ?_
  · intro j
    rcases hF j with ⟨_, hFj⟩ | ⟨hm, a, c, _, hFj, hEnd⟩
    · rw [hFj]
      exact isConvexBody_unitCube (m j)
    · rw [hFj] at hEnd ⊢
      exact isConvexBody_hyperplaneSection hm a c hEnd
  · intro j
    rcases hF j with ⟨_, hFj⟩ | ⟨hm, a, c, ha, hFj, hEnd⟩
    · rw [hFj]
      refine ⟨Finset.univ.image (@cornerVec (m j)), ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ cornerVec_injective, Finset.card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, illuminationNumber_unitCube]
      · intro x hx
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
        exact cornerVec_mem_unitCube v
      · intro x hx y hy hne
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
        exact areAntipodal_unitCube_corners (fun huv => hne (by rw [huv]))
    · rw [hFj] at hEnd ⊢
      obtain ⟨hillum, A, hA_card, hA_vert, hA_ant⟩ := theorem_1_3_proof hm a ha c hEnd
      exact ⟨A, hA_card.trans hillum.symm, fun x hx => (hA_vert x hx).1, hA_ant⟩

end SlabsIllumination
