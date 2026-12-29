-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.ThreeSlabsCore
public import SlabsIllumination.OneSidedRounding
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Family X (`§22`): Keeping Whole Faces Available (`Theorem 1.20`)

Proves `theorem_1_20_proof` (`\label{X:reserve}`): under a common witness,
(1) one light per orthant can be chosen so that for every `p ∈ ∂K` and `E ⊆ J(p)` with
    `∑_{j ∈ E} Λ_j + W(J \ E) ≤ 1` and `W(J \ E) < 1`, some subface of `F(p)` free on `E` has
    all its corner lights illuminating `p`;
(2) if every independent set of `≤ r` columns has `∑ Λ_j ≤ 1`, then
    `τ(K) ≤ I(K) ≤ τ_{<r}(K) + ⌊(2^d - τ_{<r}(K)) / (r + 1)⌋`;
(3) if every independent column set `S` satisfies `∑_{j ∈ S} |M_{ij}| ≤ 1` for every row `i`,
    then `I(K) = τ(K)` (in particular under (2) with `r = rank M`).
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open scoped Classical

set_option maxHeartbeats 1600000

private def rsFrac {d : ℕ} (p : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j => 0 < p j ∧ p j < 1

private lemma rsFrac_mem {d : ℕ} {p : Fin d → ℝ} {j : Fin d} :
    j ∈ rsFrac p ↔ 0 < p j ∧ p j < 1 := by
  simp [rsFrac]

private lemma rsEndpoint {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ unitCube d)
    {j : Fin d} (hj : j ∉ rsFrac p) : p j = 0 ∨ p j = 1 := by
  have h := hp j
  rw [rsFrac_mem] at hj
  rcases h with ⟨h₀, h₁⟩
  by_cases hz : p j = 0
  · exact Or.inl hz
  · exact Or.inr (le_antisymm h₁ (le_of_not_gt fun h' =>
      hj ⟨lt_of_le_of_ne h₀ (Ne.symm hz), h'⟩))

private def rsMatches {d : ℕ} (p : Fin d → ℝ) (b : Fin d → Bool) : Prop :=
  ∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)

private lemma rsMatches_eq {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ unitCube d)
    {b : Fin d → Bool} (hb : rsMatches p b) {j : Fin d} (hj : j ∉ rsFrac p) :
    cornerVec b j = p j := by
  rcases rsEndpoint hp hj with h | h
  · simp [cornerVec, (hb j).1 h, h]
  · simp [cornerVec, (hb j).2 h, h]

private def rsFace {d : ℕ} (p : Fin d → ℝ) : Fin d → Option Bool :=
  fun j => if j ∈ rsFrac p then none else some (decide (p j = 1))

private lemma rsFace_mem {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ unitCube d) :
    p ∈ unitCubeFace (rsFace p) := by
  refine ⟨hp, ?_⟩
  intro j b h
  by_cases hj : j ∈ rsFrac p
  · simp [rsFace, hj] at h
  · rcases rsEndpoint hp hj with he | he
    · simp [rsFace, hj, he] at h
      subst b
      simp [he]
    · simp [rsFace, hj, he] at h
      subst b
      simp [he]

private lemma rsFace_matches {d : ℕ} {p : Fin d → ℝ} {b : Fin d → Bool}
    (hb : cornerOnFace (rsFace p) b) : rsMatches p b := by
  intro j
  constructor
  · intro h
    apply hb
    simp [rsFace, rsFrac, h]
  · intro h
    apply hb
    simp [rsFace, rsFrac, h]

private lemma rsFace_dim {d : ℕ} (p : Fin d → ℝ) :
    faceFreeDim (rsFace p) = (rsFrac p).card := by
  unfold faceFreeDim
  congr 1
  ext j
  simp [rsFace]

private def rsDelta {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p x : Fin d → ℝ) : Fin m → ℝ :=
  fun i => ∑ j, M i j * (x j - p j)

private lemma rsDelta_self {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) : rsDelta M p p = 0 := by
  funext i
  simp [rsDelta]

private lemma rsDelta_add {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p q x : Fin d → ℝ) (i : Fin m) :
    rsDelta M p x i = rsDelta M p q i + rsDelta M q x i := by
  unfold rsDelta
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma rsHeight_delta {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i) (p x : Fin d → ℝ) (i : Fin m) :
    f i x - f i p = rsDelta (scaledSlabMatrix f t) p x i * t i := by
  have hvec : x - p = ∑ j : Fin d, (x j - p j) • Pi.single j (1 : ℝ) := by
    funext k
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  have hmap : f i x - f i p = (f i).linear (x - p) := by
    have h := (f i).map_vadd p (x - p)
    simp only [vadd_eq_add, sub_add_cancel] at h
    exact sub_eq_of_eq_add h
  rw [hmap, hvec, map_sum]
  unfold rsDelta
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  change (x j - p j) * slabCoeff f i j =
    (slabCoeff f i j / t i * (x j - p j)) * t i
  field_simp [(ht i).ne']
  <;> ring

private lemma rsClosed {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    IsClosed (slabCubeBody f) := by
  have hc (i : Fin m) : Continuous (f i) := by
    have he : (fun x => f i x) = fun x => (f i).linear x + f i 0 := by
      funext x
      simpa [vadd_eq_add] using (f i).map_vadd (0 : Fin d → ℝ) x
    change Continuous (fun x => f i x)
    rw [he]
    exact (f i).linear.continuous_of_finiteDimensional.add continuous_const
  have he : slabCubeBody f =
      unitCube d ∩ ⋂ i, (f i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [slabCubeBody]
  rw [he]
  exact (isConvexBody_unitCube d).isClosed.inter
    (isClosed_iInter fun i => isClosed_Icc.preimage (hc i))

private def rsLights {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (w : (Fin d → Bool) → (Fin d → ℝ)) : Prop :=
  ∀ b, IsStrictlyInwardAtCorner b (w b) ∧
    ∀ i s, reflectedHeight f i s (cornerVec b) < t i →
      0 < (reflectedHeight f i s).linear (w b)

private lemma rsChooseLights {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (hCommon : HasCommonWitness f t) :
    ∃ w, rsLights f t w := by
  obtain ⟨z, hz, hzt⟩ := hCommon
  have h (b : Fin d → Bool) :
      ∃ u : Fin d → ℝ, IsStrictlyInwardAtCorner b u ∧
        ∀ i s, reflectedHeight f i s (cornerVec b) < t i →
          0 < (reflectedHeight f i s).linear u := by
    let R := Finset.univ.filter fun r : Fin m × Bool =>
      reflectedHeight f r.1 r.2 (cornerVec b) < t r.1
    have hfeas : ∃ u : Fin d → ℝ, IsStrictlyInwardAtCorner b u ∧
        ∀ r ∈ R, 0 < (reflectedHeight f r.1 r.2).linear u := by
      by_cases hne : R.Nonempty
      · by_contra hn
        obtain ⟨a, ha, ⟨r₀, hr₀, ha₀⟩, _, hmax, _⟩ :=
          slab_infeasible_sep f hNorm b R hne hn
        have hlt (r : Fin m × Bool) (hr : r ∈ R) :
            reflectedHeight f r.1 r.2 (cornerVec b) <
              reflectedHeight f r.1 r.2 z := by
          have hr' := (Finset.mem_filter.mp hr).2
          apply lt_of_lt_of_le hr'
          obtain ⟨i, s⟩ := r
          cases s
          · simpa [reflectedHeight] using (hzt i).1
          · change t i ≤ 1 - f i z
            linarith [(hzt i).2]
        have hsum :
            ∑ r ∈ R, a r * reflectedHeight f r.1 r.2 (cornerVec b) <
            ∑ r ∈ R, a r * reflectedHeight f r.1 r.2 z := by
          apply Finset.sum_lt_sum
          · intro r hr
            exact mul_le_mul_of_nonneg_left (hlt r hr).le (ha r hr)
          · exact ⟨r₀, hr₀, mul_lt_mul_of_pos_left (hlt r₀ hr₀)
              (by rw [ha₀]; norm_num)⟩
        exact (not_lt_of_ge (hmax z hz.1)) hsum
      · apply slab_feasible_of_sum_pos_lt f hNorm b R
        rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp
    obtain ⟨u, hu, hur⟩ := hfeas
    refine ⟨u, hu, fun i s his => hur (i, s) ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩
  choose w hw using h
  exact ⟨w, hw⟩

private def rsSign {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : Fin d → ℝ) (i : Fin m) : ℝ :=
  if f i p = 1 then -1 else 1

private lemma rsSign_abs {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : Fin d → ℝ) (i : Fin m) :
    |rsSign f p i| = 1 := by
  unfold rsSign
  split <;> simp

private lemma rsIlluminate {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    {w : (Fin d → Bool) → (Fin d → ℝ)} (hw : rsLights f t w)
    {p q : Fin d → ℝ} (hp : p ∈ slabCubeBody f)
    (he : ∀ i, f i q = f i p)
    {b : Fin d → Bool} (hb : rsMatches p b)
    (hs : ∀ i, rsSign f q i * rsDelta (scaledSlabMatrix f t) q (cornerVec b) i < 1) :
    IlluminatesBy (slabCubeBody f) (w b) p := by
  apply slab_illuminatesBy_of_active f hNorm p hp b hb (w b) (hw b).1
  intro i s hact
  apply (hw b).2 i s
  have hd := rsHeight_delta f t ht q (cornerVec b) i
  have hi := hs i
  cases s
  · have hp0 : f i p = 0 := by simpa [reflectedHeight] using hact
    have hq0 : f i q = 0 := (he i).trans hp0
    simp [rsSign, hq0] at hi
    have hmul := mul_lt_mul_of_pos_right hi (ht i)
    change f i (cornerVec b) < t i
    linarith
  · have hp1 : f i p = 1 := by
      simp [reflectedHeight] at hact
      linarith
    have hq1 : f i q = 1 := (he i).trans hp1
    simp [rsSign, hq1] at hi
    have hmul := mul_lt_mul_of_pos_right hi (ht i)
    change 1 - f i (cornerVec b) < t i
    linarith

private abbrev rsIndep {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d)) :=
  LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1)

private lemma rsIndep_subset {d m : ℕ} {M : Matrix (Fin m) (Fin d) ℝ}
    {S T : Finset (Fin d)} (h : S ⊆ T) (ht : rsIndep M T) :
    rsIndep M S := by
  let e : S → T := fun j => ⟨j.1, h j.2⟩
  have he : Function.Injective e := by
    intro a b hab
    exact Subtype.ext (congrArg (fun j : T => j.1) hab)
  exact ht.comp e he

private lemma rsIndep_rank {d m : ℕ} {M : Matrix (Fin m) (Fin d) ℝ}
    {S : Finset (Fin d)} (h : rsIndep M S) :
    S.card ≤ M.rank := by
  let v : S → Fin m → ℝ := fun j i => M i j.1
  have hv : LinearIndependent ℝ v := h
  have hsub : Submodule.span ℝ (Set.range v) ≤
      Submodule.span ℝ (Set.range M.col) := by
    apply Submodule.span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨j.1, rfl⟩
  have hh := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hv, Fintype.card_coe] at hh
  rw [Matrix.rank_eq_finrank_span_cols M] at hh
  exact hh

private lemma rsStep {d : ℕ} (q v : Fin d → ℝ) (hq : q ∈ unitCube d)
    (hv : ∀ j, v j ≠ 0 → j ∈ rsFrac q) (hne : ∃ j, v j ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ q + s • v ∈ unitCube d ∧
      ∃ j, v j ≠ 0 ∧ j ∉ rsFrac (q + s • v) := by
  let B := Finset.univ.filter fun j => v j ≠ 0
  let L : Fin d → ℝ := fun j =>
    if 0 < v j then (1 - q j) / v j else q j / (-v j)
  have hB : B.Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image B L hB
  have hk' : v k ≠ 0 := (Finset.mem_filter.mp hk).2
  have hkq := rsFrac_mem.mp (hv k hk')
  have hs : 0 < L k := by
    unfold L
    split
    · exact div_pos (sub_pos.mpr hkq.2) ‹0 < v k›
    · exact div_pos hkq.1 (neg_pos.mpr (lt_of_le_of_ne
        (le_of_not_gt ‹¬0 < v k›) hk'))
  refine ⟨L k, hs, ?_, k, hk', ?_⟩
  · intro j
    change 0 ≤ q j + L k * v j ∧ q j + L k * v j ≤ 1
    by_cases hj : v j = 0
    · simpa [hj] using hq j
    have hqj := rsFrac_mem.mp (hv j hj)
    have hm := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    by_cases hp : 0 < v j
    · rw [show L j = (1 - q j) / v j by simp [L, hp]] at hm
      have hm' := (le_div_iff₀ hp).mp hm
      exact ⟨add_nonneg hqj.1.le (mul_nonneg hs.le hp.le), by linarith⟩
    · have hn : v j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hj
      rw [show L j = q j / (-v j) by simp [L, hp]] at hm
      have hm' := (le_div_iff₀ (neg_pos.mpr hn)).mp hm
      have hn' := mul_neg_of_pos_of_neg hs hn
      constructor <;> linarith [hqj.2]
  · rw [rsFrac_mem]
    change ¬ (0 < q k + L k * v k ∧ q k + L k * v k < 1)
    by_cases hp : 0 < v k
    · have he : L k * v k = 1 - q k := by
        simp [L, hp, hp.ne']
      rw [he]
      intro h
      linarith [h.2]
    · have he : L k * (-v k) = q k := by
        rw [show L k = q k / (-v k) by simp [L, hp]]
        exact div_mul_cancel₀ _ (neg_ne_zero.mpr hk')
      intro h
      linarith [h.1]

private def rsLift {d : ℕ} (S : Finset (Fin d)) (c : S → ℝ) : Fin d → ℝ :=
  ∑ j : S, c j • Pi.single j.1 (1 : ℝ)

private lemma rsLift_out {d : ℕ} {S : Finset (Fin d)} (c : S → ℝ)
    {k : Fin d} (hk : k ∉ S) : rsLift S c k = 0 := by
  unfold rsLift
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hne : k ≠ j.1 := fun h => hk (h.symm ▸ j.2)
  simp [Pi.single_eq_of_ne hne]

private lemma rsLift_in {d : ℕ} {S : Finset (Fin d)} (c : S → ℝ)
    (k : S) : rsLift S c k.1 = c k := by
  unfold rsLift
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have hne : k.1 ≠ j.1 := fun h => hj (Subtype.ext h.symm)
    simp [Pi.single_eq_of_ne hne]
  · simp

private lemma rsLift_sum {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d)) (c : S → ℝ) (i : Fin m) :
    ∑ k, M i k * rsLift S c k =
      (∑ j : S, c j • (fun l : Fin m => M l j.1)) i := by
  simp only [rsLift, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j.1]
  · simp [mul_comm]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

private lemma rsReduce {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d) (D : Finset (Fin d))
    (P : (Fin m → ℝ) → Prop) (hzero : P 0)
    (hadd : ∀ a b : Fin m → ℝ, ∀ s : ℝ, P a → P b → 0 < s → P (a + s • b)) :
    ∃ q : Fin d → ℝ, q ∈ unitCube d ∧
      (∀ j, j ∉ D → q j = p j) ∧ P (rsDelta M p q) ∧
      let S := D ∩ rsFrac q
      rsIndep M S ∧
      ∀ c : S → ℝ, P (∑ j : S, c j • (fun i : Fin m => M i j.1)) →
        ∀ j, c j = 0 := by
  let good : (Fin d → ℝ) → Prop := fun x =>
    x ∈ unitCube d ∧ (∀ j, j ∉ D → x j = p j) ∧ P (rsDelta M p x)
  have hex : ∃ n : ℕ, ∃ x, good x ∧ (D ∩ rsFrac x).card = n := by
    refine ⟨_, p, ⟨hp, fun _ _ => rfl, ?_⟩, rfl⟩
    rw [rsDelta_self]
    exact hzero
  obtain ⟨q, hq, hcard⟩ := Nat.find_spec hex
  let S := D ∩ rsFrac q
  have hmin (c : S → ℝ)
      (hc : P (∑ j : S, c j • (fun i : Fin m => M i j.1))) :
      ∀ j, c j = 0 := by
    by_contra hn
    obtain ⟨j₀, hj₀⟩ := not_forall.mp hn
    let v := rsLift S c
    have hv (j : Fin d) (hj : v j ≠ 0) : j ∈ S := by
      by_contra h
      exact hj (rsLift_out c h)
    have hvne : ∃ j, v j ≠ 0 :=
      ⟨j₀.1, by simpa [v, rsLift_in] using hj₀⟩
    obtain ⟨s, hs, hy, k, hk, hk'⟩ :=
      rsStep q v hq.1 (fun j hj => (Finset.mem_inter.mp (hv j hj)).2) hvne
    let y := q + s • v
    have hyout (j : Fin d) (hj : j ∉ S) : y j = q j := by
      have h0 : v j = 0 := rsLift_out c hj
      simp [y, h0]
    have hgy : good y := by
      refine ⟨hy, ?_, ?_⟩
      · intro j hj
        rw [hyout j (fun h => hj (Finset.mem_inter.mp h).1)]
        exact hq.2.1 j hj
      · have he : rsDelta M p y = rsDelta M p q +
            s • (∑ j : S, c j • (fun i : Fin m => M i j.1)) := by
          funext i
          rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← rsLift_sum]
          unfold rsDelta
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [y, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [he]
        exact hadd _ _ s hq.2.2 hc hs
    have hss : D ∩ rsFrac y ⊂ S := by
      constructor
      · intro j hj
        by_contra h
        have hj' := rsFrac_mem.mp (Finset.mem_inter.mp hj).2
        rw [hyout j h] at hj'
        exact h (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1,
          rsFrac_mem.mpr hj'⟩)
      · intro h
        exact hk' (Finset.mem_inter.mp (h (hv k hk))).2
    have hlt := Finset.card_lt_card hss
    have hle : Nat.find hex ≤ (D ∩ rsFrac y).card :=
      Nat.find_min' hex ⟨y, hgy, rfl⟩
    change (D ∩ rsFrac y).card < (D ∩ rsFrac q).card at hlt
    omega
  refine ⟨q, hq.1, hq.2.1, hq.2.2, ?_, hmin⟩
  change LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1)
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply hmin c
  rw [hc]
  exact hzero

private lemma rsSigned_card {d m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin d) ℝ) (S : Finset (Fin d))
    (a : Fin m → ℝ) (ha : ∀ i, |a i| = 1)
    (hmin : ∀ c : S → ℝ,
      (∀ i, a i * (∑ j : S, c j • (fun l : Fin m => M l j.1)) i ≤ 0) →
      ∀ j, c j = 0) : S.card ≤ m - 1 := by
  let g : Option S → Fin m → ℝ
    | none => a
    | some j => fun i => M i j.1
  have hg : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have he : c none • a +
        ∑ j : S, c (some j) • (fun i : Fin m => M i j.1) = 0 := by
      simpa [Fintype.sum_option, g, add_comm] using hc
    have hh : ∀ j : S, c none * c (some j) = 0 := by
      apply hmin (fun j => c none * c (some j))
      intro i
      simp only [mul_smul, ← Finset.smul_sum]
      have hi := congrFun he i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
      have hi' := eq_neg_of_add_eq_zero_left
        (show (∑ j : S, c (some j) • (fun l : Fin m => M l j.1)) i +
          c none * a i = 0 by rw [add_comm]; exact hi)
      rw [hi']
      nlinarith [sq_nonneg (c none * a i)]
    have hn : c none = 0 := by
      by_contra hn
      have hz (j : S) : c (some j) = 0 :=
        (mul_eq_zero.mp (hh j)).resolve_left hn
      have he' : c none • a = 0 := by simpa [hz] using he
      let i : Fin m := ⟨0, hm⟩
      have hi := congrFun he' i
      change c none * a i = 0 at hi
      have hai := (mul_eq_zero.mp hi).resolve_left hn
      have := ha i
      simp [hai] at this
    have hz : ∀ j : S, c (some j) = 0 := by
      apply hmin (fun j => c (some j))
      intro i
      have he' :
          (∑ j : S, c (some j) • (fun l : Fin m => M l j.1)) = 0 := by
        simpa [hn] using he
      rw [he']
      simp
    intro j
    cases j with
    | none => exact hn
    | some j => exact hz j
  have h := hg.fintype_card_le_finrank
  simp only [Fintype.card_option, Fintype.card_coe, Module.finrank_pi,
    Fintype.card_fin] at h
  omega

private lemma rsWeight_nonneg {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (j : Fin d) : 0 ≤ roundColWeight M j := by
  unfold roundColWeight roundWeight
  exact sq_nonneg _

private lemma rsW_upper {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (D : Finset (Fin d)) (u : ℝ)
    (h : ∀ S : Finset (Fin d), S ⊆ D → S.card ≤ m - 1 → rsIndep M S →
      ∑ j ∈ S, roundColWeight M j ≤ u) : roundW M D ≤ u := by
  unfold roundW
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, by simp, ?_, by simp⟩
    rw [Fintype.linearIndependent_iff]
    intro c _ j
    exact (Finset.notMem_empty _ j.2).elim
  · rintro x ⟨S, hS, hc, hi, rfl⟩
    exact h S hS hc hi

private lemma rsW_total {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ) :
    roundW M Finset.univ ≤ ∑ j, roundColWeight M j := by
  apply rsW_upper
  intro S hS _ _
  exact Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun j _ _ => rsWeight_nonneg M j)

private lemma rsW_lower {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    {S D : Finset (Fin d)} (hS : S ⊆ D) (hc : S.card ≤ m - 1)
    (hi : rsIndep M S) :
    ∑ j ∈ S, roundColWeight M j ≤ roundW M D := by
  unfold roundW
  apply le_csSup
  · refine ⟨∑ j, roundColWeight M j, ?_⟩
    rintro x ⟨T, _, _, _, rfl⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (fun j _ _ => rsWeight_nonneg M j)
  · exact ⟨S, hS, hc, hi, rfl⟩

private def rsCons {n : ℕ} {α : Type} (a : α) (v : Fin n → α) :
    Fin (n + 1) → α :=
  Fin.cases (motive := fun _ => α) a v

private lemma rsCons_zero {n : ℕ} {α : Type} (a : α) (v : Fin n → α) :
    rsCons a v 0 = a := by
  simp [rsCons]

private lemma rsCons_succ {n : ℕ} {α : Type} (a : α) (v : Fin n → α)
    (j : Fin n) : rsCons a v j.succ = v j := by
  simp [rsCons]

private lemma rsDummy_weight (A a : ℝ) (ha : 0 < a) (hA : A ≤ a ^ 2)
    {L : ℝ} (hL : L ≤ (1 + a) + ((1 + a) / a) * A) :
    roundWeight L ≤ a ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_left hA
    (show 0 ≤ (1 + a) / a by positivity)
  have he : (1 + a) + ((1 + a) / a) * a ^ 2 = (1 + a) ^ 2 := by
    field_simp
    <;> ring
  have hb : L ≤ (1 + a) ^ 2 := by linarith
  have hs : Real.sqrt L ≤ 1 + a := (Real.sqrt_le_iff).mpr ⟨by positivity, hb⟩
  unfold roundWeight
  have hu : max 0 (Real.sqrt L - 1) ≤ a :=
    max_le ha.le (by linarith)
  exact pow_le_pow_left₀ (le_max_left _ _) hu 2

private lemma rsRound_adjusted {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (S : Finset (Fin d))
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (a A : Fin m → ℝ) (ha : ∀ i, |a i| = 1) (hA : ∀ i, 0 ≤ A i)
    (hbudget : (∑ i, A i) + (∑ j ∈ S, roundColWeight M j) < 1) :
    ∃ b : Fin d → Bool, rsMatches q b ∧
      ∀ i, A i + a i * (∑ j ∈ S, M i j * (cornerVec b j - q j)) < 1 := by
  let B := ∑ i, A i
  let W := ∑ j ∈ S, roundColWeight M j
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hA i)
  change B + W < 1 at hbudget
  let u := Real.sqrt ((1 - W + B) / 2)
  have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu2 : u ^ 2 = (1 - W + B) / 2 := Real.sq_sqrt (by linarith)
  have hBu : B ≤ u ^ 2 := by linarith
  have hWu : u ^ 2 + W < 1 := by linarith
  let s := 1 + u
  let k := s / u
  have hs : 0 < s := by unfold s; positivity
  have hk : 0 < k := div_pos hs hu
  let N : Matrix (Fin (m + 1)) (Fin (d + 1)) ℝ :=
    rsCons (rsCons (-s) (fun _ : Fin d => (0 : ℝ)))
      (fun i : Fin m => rsCons (k * A i)
        (fun j : Fin d => if j ∈ S then a i * M i j else 0))
  have hN₀ : colSumAbs N 0 = s + k * B := by
    unfold colSumAbs
    rw [Fin.sum_univ_succ]
    simp only [N, rsCons_zero, rsCons_succ, abs_neg, abs_of_pos hs, abs_mul,
      abs_of_pos hk, abs_of_nonneg (hA _)]
    rw [← Finset.mul_sum]
  have hw₀ : roundColWeight N 0 ≤ u ^ 2 := by
    unfold roundColWeight
    apply rsDummy_weight B u hu hBu
    rw [hN₀]
  have hwj (j : Fin d) :
      roundColWeight N j.succ = if j ∈ S then roundColWeight M j else 0 := by
    have hc : colSumAbs N j.succ = if j ∈ S then colSumAbs M j else 0 := by
      unfold colSumAbs
      rw [Fin.sum_univ_succ]
      by_cases hj : j ∈ S
      · simp [N, rsCons_zero, rsCons_succ, hj, abs_mul, ha]
      · simp [N, rsCons_zero, rsCons_succ, hj]
    unfold roundColWeight
    rw [hc]
    by_cases hj : j ∈ S
    · simp [hj]
    · simp [hj, roundWeight]
  have hwN : roundW N Finset.univ < 1 := by
    apply lt_of_le_of_lt (rsW_total N)
    rw [Fin.sum_univ_succ]
    have hsum : ∑ j : Fin d, roundColWeight N j.succ = W := by
      simp only [hwj]
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun j : Fin d => j ∈ S) = S := by
        ext j
        simp
      rw [he]
    rw [hsum]
    linarith
  let x := rsCons (1 / s) q
  have hx : x ∈ unitCube (d + 1) := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [show x 0 = 1 / s by simp [x, rsCons_zero]]
      exact ⟨by positivity, (div_le_iff₀ hs).mpr (by unfold s; linarith)⟩
    · simpa [x, rsCons_succ] using hq l
  obtain ⟨v, hv, hval⟩ :=
    (theorem_1_16_round (Nat.succ_pos d) (Nat.succ_pos m) N).2 hwN x hx
  have hv₀ : v 0 = true := by
    by_contra hn
    have hfalse : v 0 = false := by cases h : v 0 <;> simp_all
    have h := hval 0
    rw [Fin.sum_univ_succ] at h
    simp [N, rsCons_zero, rsCons_succ, x, cornerVec, hfalse] at h
    exact (ne_of_lt h) (mul_inv_cancel₀ hs.ne')
  let b : Fin d → Bool := fun j => v j.succ
  have hb : rsMatches q b := by
    intro j
    simpa [b, x, rsCons_succ] using hv j.succ
  refine ⟨b, hb, ?_⟩
  intro i
  have h := hval i.succ
  rw [Fin.sum_univ_succ] at h
  have he : k * A i * (1 - 1 / s) = A i := by
    unfold k
    field_simp
    <;> unfold s
    <;> ring
  have hrest :
      (∑ j : Fin d, N i.succ j.succ * (cornerVec v j.succ - x j.succ)) =
        a i * ∑ j ∈ S, M i j * (cornerVec b j - q j) := by
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (f := fun j => N i.succ j.succ * (cornerVec v j.succ - x j.succ))
      (by
        intro j _ hj
        simp [N, rsCons_succ, hj])]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [N, rsCons_succ, if_pos hj, x, b, cornerVec]
    ring
  rw [hrest] at h
  have hfirst : N i.succ 0 * (cornerVec v 0 - x 0) = A i := by
    simpa [N, rsCons_zero, rsCons_succ, x, cornerVec, hv₀] using he
  rw [hfirst] at h
  exact h

private def rsRadius {d : ℕ} (p : Fin d → ℝ) (j : Fin d) : ℝ :=
  max (p j) (1 - p j)

private lemma rsRadius_nonneg {d : ℕ} (p : Fin d → ℝ) (j : Fin d) :
    0 ≤ rsRadius p j := by
  unfold rsRadius
  by_cases h : 0 ≤ p j
  · exact le_trans h (le_max_left _ _)
  · exact le_trans (by linarith : 0 ≤ 1 - p j) (le_max_right _ _)

private lemma rsRadius_lt {d : ℕ} {p : Fin d → ℝ} {j : Fin d}
    (hj : j ∈ rsFrac p) : rsRadius p j < 1 := by
  obtain ⟨h₀, h₁⟩ := rsFrac_mem.mp hj
  exact max_lt h₁ (by linarith)

private lemma rsRadius_bound {d : ℕ} (p : Fin d → ℝ) (b : Fin d → Bool)
    (j : Fin d) : |cornerVec b j - p j| ≤ rsRadius p j := by
  unfold rsRadius
  rw [abs_le]
  have h₀ := le_max_left (p j) (1 - p j)
  have h₁ := le_max_right (p j) (1 - p j)
  unfold cornerVec
  constructor <;> split <;> linarith

private lemma rsStrict_sum {d : ℕ} (p : Fin d → ℝ) (E : Finset (Fin d))
    (hE : E ⊆ rsFrac p) (L : Fin d → ℝ) (hL : ∀ j, 0 ≤ L j)
    (W : ℝ) (hW : W < 1) (hb : (∑ j ∈ E, L j) + W ≤ 1) :
    (∑ j ∈ E, L j * rsRadius p j) + W < 1 := by
  by_cases h : ∃ j ∈ E, 0 < L j
  · obtain ⟨k, hk, hk'⟩ := h
    have hs : (∑ j ∈ E, L j * rsRadius p j) < ∑ j ∈ E, L j := by
      apply Finset.sum_lt_sum
      · intro j hj
        exact mul_le_of_le_one_right (hL j) (rsRadius_lt (hE hj)).le
      · exact ⟨k, hk, mul_lt_of_lt_one_right hk' (rsRadius_lt (hE hk))⟩
    linarith
  · have hz : ∑ j ∈ E, L j * rsRadius p j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have h₀ : L j = 0 :=
        le_antisymm (le_of_not_gt fun hj' => h ⟨j, hj, hj'⟩) (hL j)
      rw [h₀, zero_mul]
    simpa [hz] using hW

private def rsCost {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (E : Finset (Fin d)) (i : Fin m) : ℝ :=
  ∑ j ∈ E, |M i j| * rsRadius p j

private lemma rsCost_nonneg {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (E : Finset (Fin d)) (i : Fin m) :
    0 ≤ rsCost M p E i := by
  exact Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (rsRadius_nonneg p j)

private lemma rsCost_total {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (E : Finset (Fin d)) :
    ∑ i, rsCost M p E i = ∑ j ∈ E, colSumAbs M j * rsRadius p j := by
  unfold rsCost colSumAbs
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private lemma rsCost_bound {d m : ℕ} (M : Matrix (Fin m) (Fin d) ℝ)
    (p : Fin d → ℝ) (E : Finset (Fin d)) (b : Fin d → Bool)
    (i : Fin m) (a : ℝ) (ha : |a| = 1) :
    a * (∑ j ∈ E, M i j * (cornerVec b j - p j)) ≤ rsCost M p E i := by
  unfold rsCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  apply le_trans (le_abs_self _)
  rw [abs_mul, ha, one_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (rsRadius_bound p b j) (abs_nonneg _)

private lemma rsReserve {d m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ) (hp : p ∈ unitCube d)
    (a : Fin m → ℝ) (ha : ∀ i, |a i| = 1)
    (E : Finset (Fin d)) (hE : E ⊆ rsFrac p)
    (hb : (∑ j ∈ E, colSumAbs M j) + roundW M (rsFrac p \ E) ≤ 1)
    (hw : roundW M (rsFrac p \ E) < 1) :
    ∃ fix : Fin d → Option Bool,
      (∀ j, fix j = none ↔ j ∈ E) ∧
      (∀ j, p j = 0 → fix j = some false) ∧
      (∀ j, p j = 1 → fix j = some true) ∧
      ∀ b, cornerOnFace fix b →
        ∀ i, a i * rsDelta M p (cornerVec b) i < 1 := by
  let D := rsFrac p \ E
  let P : (Fin m → ℝ) → Prop := fun z => ∀ i, a i * z i ≤ 0
  have hzero : P 0 := by intro i; simp
  have hadd : ∀ x y : Fin m → ℝ, ∀ s : ℝ, P x → P y → 0 < s → P (x + s • y) := by
    intro x y s hx hy hs i
    change a i * (x i + s * y i) ≤ 0
    rw [mul_add, mul_left_comm (a i) s]
    exact add_nonpos (hx i) (mul_nonpos_of_nonneg_of_nonpos hs.le (hy i))
  obtain ⟨q, hq, hout, hdelta, hind, hmin⟩ :=
    rsReduce M p hp D P hzero hadd
  let S := D ∩ rsFrac q
  have hS : S ⊆ D := Finset.inter_subset_left
  have hc : S.card ≤ m - 1 := rsSigned_card hm M S a ha hmin
  have hwt := rsW_lower M hS hc hind
  have hcost : (∑ i, rsCost M p E i) + roundW M D < 1 := by
    rw [rsCost_total]
    exact rsStrict_sum p E hE (colSumAbs M)
      (fun j => Finset.sum_nonneg fun _ _ => abs_nonneg _) _ hw hb
  have hbudget : (∑ i, rsCost M p E i) + (∑ j ∈ S, roundColWeight M j) < 1 :=
    lt_of_le_of_lt (add_le_add_right hwt _) hcost
  obtain ⟨v, hv, hv'⟩ :=
    rsRound_adjusted M S q hq a (rsCost M p E) ha (rsCost_nonneg M p E) hbudget
  let fix : Fin d → Option Bool := fun j => if j ∈ E then none else some (v j)
  have hqout (j : Fin d) (hj : j ∉ rsFrac p) : q j = p j :=
    hout j fun h => hj (Finset.mem_sdiff.mp h).1
  refine ⟨fix, ?_, ?_, ?_, ?_⟩
  · intro j
    simp [fix]
  · intro j hj
    have hn : j ∉ rsFrac p := by simp [rsFrac, hj]
    have hne : j ∉ E := fun h => hn (hE h)
    have hvj := (hv j).1 ((hqout j hn).trans hj)
    simp [fix, hne, hvj]
  · intro j hj
    have hn : j ∉ rsFrac p := by simp [rsFrac, hj]
    have hne : j ∉ E := fun h => hn (hE h)
    have hvj := (hv j).2 ((hqout j hn).trans hj)
    simp [fix, hne, hvj]
  · intro b hbf i
    have hbe (j : Fin d) (hj : j ∉ E) : b j = v j :=
      hbf j (v j) (by simp [fix, hj])
    have hqe (j : Fin d) (hj : j ∈ E) : q j = p j :=
      hout j fun h => (Finset.mem_sdiff.mp h).2 hj
    have hdis : Disjoint S E := by
      rw [Finset.disjoint_left]
      intro j hj
      exact (Finset.mem_sdiff.mp (hS hj)).2
    have hrest (j : Fin d) (hj : j ∉ S ∪ E) : cornerVec b j = q j := by
      have hn := Finset.notMem_union.mp hj
      have hnf : j ∉ rsFrac q := by
        intro hfj
        by_cases hD : j ∈ D
        · exact hn.1 (Finset.mem_inter.mpr ⟨hD, hfj⟩)
        · have he := hout j hD
          have hfp : j ∈ rsFrac p := by
            rw [rsFrac_mem]
            rw [rsFrac_mem, he] at hfj
            exact hfj
          exact hD (Finset.mem_sdiff.mpr ⟨hfp, hn.2⟩)
      have he : cornerVec b j = cornerVec v j := by
        simp [cornerVec, hbe j hn.2]
      exact he.trans (rsMatches_eq hq hv hnf)
    have hsplit : rsDelta M q (cornerVec b) i =
        (∑ j ∈ S, M i j * (cornerVec v j - q j)) +
        ∑ j ∈ E, M i j * (cornerVec b j - p j) := by
      unfold rsDelta
      rw [← Finset.sum_subset (Finset.subset_univ (S ∪ E))
        (f := fun j => M i j * (cornerVec b j - q j))
        (by
          intro j _ hj
          rw [hrest j hj, sub_self, mul_zero])]
      rw [Finset.sum_union hdis]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hn := (Finset.mem_sdiff.mp (hS hj)).2
        simp [cornerVec, hbe j hn]
      · apply Finset.sum_congr rfl
        intro j hj
        rw [hqe j hj]
    rw [rsDelta_add M p q (cornerVec b) i, hsplit, mul_add, mul_add]
    have h₁ := hdelta i
    have h₂ := hv' i
    have h₃ := rsCost_bound M p E b i (a i) (ha i)
    linarith

private lemma rsZeroWeights {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ S : Finset (Fin d), S.card ≤ r → rsIndep M S →
      ∑ j ∈ S, colSumAbs M j ≤ 1)
    (D : Finset (Fin d)) : roundW M D ≤ 0 := by
  apply rsW_upper
  intro S _ _ hi
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro j hj
  have hsub : ({j} : Finset (Fin d)) ⊆ S := by simpa using hj
  have hcol : colSumAbs M j ≤ 1 := by
    simpa using h {j} (by simpa using hr) (rsIndep_subset hsub hi)
  have hs : Real.sqrt (colSumAbs M j) ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by simpa using hcol⟩
  unfold roundColWeight roundWeight
  rw [max_eq_left (by linarith : Real.sqrt (colSumAbs M j) - 1 ≤ 0)]
  norm_num

private lemma rsRowBound {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) (p : Fin d → ℝ) (hp : p ∈ unitCube d)
    (b : Fin d → Bool) (hb : rsMatches p b)
    (a : Fin m → ℝ) (ha : ∀ i, |a i| = 1)
    (hrow : ∀ i, ∑ j ∈ rsFrac p, |M i j| ≤ 1) :
    ∀ i, a i * rsDelta M p (cornerVec b) i < 1 := by
  intro i
  have he : rsDelta M p (cornerVec b) i =
      ∑ j ∈ rsFrac p, M i j * (cornerVec b j - p j) := by
    unfold rsDelta
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    rw [rsMatches_eq hp hb hj, sub_self, mul_zero]
  rw [he]
  apply lt_of_le_of_lt (rsCost_bound M p (rsFrac p) b i (a i) (ha i))
  have h := rsStrict_sum p (rsFrac p) (Finset.Subset.refl _)
    (fun j => |M i j|) (fun _ => abs_nonneg _) 0 (by norm_num)
    (by simpa using hrow i)
  simpa [rsCost] using h

private lemma rsReduce_point {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (t : Fin m → ℝ)
    (ht : ∀ i, 0 < t i)
    {p : Fin d → ℝ} (hp : p ∈ slabCubeBody f) :
    ∃ q ∈ slabCubeBody f, (∀ i, f i q = f i p) ∧
      (∀ j, j ∉ rsFrac p → q j = p j) ∧
      rsIndep (scaledSlabMatrix f t) (rsFrac q) := by
  let M := scaledSlabMatrix f t
  let P : (Fin m → ℝ) → Prop := fun x => x = 0
  have hadd : ∀ a b : Fin m → ℝ, ∀ s : ℝ, P a → P b → 0 < s → P (a + s • b) := by
    intro a b s ha hb _
    change a = 0 at ha
    change b = 0 at hb
    simp [P, ha, hb]
  obtain ⟨q, hq, hout, hdel, hind, _⟩ :=
    rsReduce M p hp.1 (rsFrac p) P rfl hadd
  have he (i : Fin m) : f i q = f i p := by
    have h := rsHeight_delta f t ht p q i
    change rsDelta M p q = 0 at hdel
    change f i q - f i p = rsDelta M p q i * t i at h
    rw [hdel, Pi.zero_apply, zero_mul] at h
    exact sub_eq_zero.mp h
  have hsub : rsFrac q ⊆ rsFrac p := by
    intro j hj
    by_contra hn
    rw [rsFrac_mem, hout j hn] at hj
    exact hn (rsFrac_mem.mpr hj)
  have hinter : rsFrac p ∩ rsFrac q = rsFrac q :=
    Finset.inter_eq_right.mpr hsub
  refine ⟨q, ⟨hq, fun i => ?_⟩, he, hout, ?_⟩
  · rw [he]
    exact hp.2 i
  · rw [hinter] at hind
    exact hind

private lemma rsCover {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    {w : (Fin d → Bool) → (Fin d → ℝ)} (hw : rsLights f t w)
    (T : Finset (Fin d → Bool))
    (hT : ∀ q ∈ slabCubeBody f, rsIndep (scaledSlabMatrix f t) (rsFrac q) →
      ∃ b ∈ T, rsMatches q b ∧
        ∀ i, rsSign f q i * rsDelta (scaledSlabMatrix f t) q (cornerVec b) i < 1) :
    ∀ p ∈ slabCubeBody f, ∃ b ∈ T, IlluminatesBy (slabCubeBody f) (w b) p := by
  intro p hp
  obtain ⟨q, hq, he, hout, hind⟩ := rsReduce_point f t ht hp
  obtain ⟨b, hb, hmatch, hs⟩ := hT q hq hind
  have hmatch' : rsMatches p b := by
    intro j
    constructor
    · intro hj
      have hn : j ∉ rsFrac p := by simp [rsFrac, hj]
      exact (hmatch j).1 ((hout j hn).trans hj)
    · intro hj
      have hn : j ∉ rsFrac p := by simp [rsFrac, hj]
      exact (hmatch j).2 ((hout j hn).trans hj)
  exact ⟨b, hb, rsIlluminate f hNorm t ht hw hp he hmatch' hs⟩

private lemma rsInterior_coord {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    {p : Fin d → ℝ} (hp : p ∈ intrinsicInterior ℝ (slabCubeBody f))
    (j : Fin d) : 0 < p j ∧ p j < 1 := by
  obtain ⟨⟨x, hx, hxj⟩, ⟨y, hy, hyj⟩⟩ := hNorm.2.2.1 j
  have h := linear_strict_on_intrinsicInterior
    (ℓ := (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ))
    hx hy (by change x j < y j; rw [hxj, hyj]; norm_num)
    (fun z hz => by change x j ≤ z j; rw [hxj]; exact (hz.1 j).1)
    (fun z hz => by change z j ≤ y j; rw [hyj]; exact (hz.1 j).2) hp
  change x j < p j ∧ p j < y j at h
  simpa [hxj, hyj] using h

private lemma rsFrontier_ne {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f) :
    (intrinsicFrontier ℝ (slabCubeBody f)).Nonempty := by
  let j : Fin d := ⟨0, hNorm.1⟩
  obtain ⟨x, hx, hxj⟩ := (hNorm.2.2.1 j).1
  rw [intrinsicFrontier_eq_sdiff (rsClosed f)]
  refine ⟨x, hx, ?_⟩
  intro hi
  have h := (rsInterior_coord f hNorm hi j).1
  linarith

private lemma rsLowerFromLights {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (V : Finset (Fin d → ℝ)) (hV : Illuminates (slabCubeBody f) (V : Set _)) :
    unitCubeFaceHitNumber (slabCubeBody f) ≤ V.card := by
  let b : (Fin d → ℝ) → Fin d → Bool := fun u j => decide (u j < 0)
  have hne : V.Nonempty := by
    obtain ⟨p, hp⟩ := rsFrontier_ne f hNorm
    obtain ⟨u, hu, _⟩ := hV p hp
    exact ⟨u, hu⟩
  unfold unitCubeFaceHitNumber
  apply Nat.sInf_le
  refine ⟨V.image b, Finset.card_image_le, ?_⟩
  intro fix hfix
  obtain ⟨p, hp, _, hpf⟩ := hfix
  by_cases hi : p ∈ intrinsicInterior ℝ (slabCubeBody f)
  · obtain ⟨u, hu⟩ := hne
    refine ⟨b u, Finset.mem_image_of_mem b hu, ?_⟩
    intro j c hc
    have h := hpf j c hc
    have h' := rsInterior_coord f hNorm hi j
    cases c <;> simp at h <;> exfalso <;> linarith
  · have hf : p ∈ intrinsicFrontier ℝ (slabCubeBody f) := by
      rw [intrinsicFrontier_eq_sdiff (rsClosed f)]
      exact ⟨hp, hi⟩
    obtain ⟨u, hu, s, hs, hsu⟩ := hV p hf
    refine ⟨b u, Finset.mem_image_of_mem b hu, ?_⟩
    intro j c hc
    have h := hpf j c hc
    have h' := rsInterior_coord f hNorm hsu j
    change 0 < p j + s * u j ∧ p j + s * u j < 1 at h'
    cases c
    · have hpj : p j = 0 := by simpa using h
      have huj : ¬u j < 0 := by
        intro hn
        have := mul_neg_of_pos_of_neg hs hn
        linarith [h'.1]
      simp [b, huj]
    · have hpj : p j = 1 := by simpa using h
      have huj : u j < 0 := by
        by_contra hn
        have := mul_nonneg hs.le (le_of_not_gt hn)
        linarith [h'.2]
      simp [b, huj]

private lemma rsBounds {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (w : (Fin d → Bool) → (Fin d → ℝ)) (T : Finset (Fin d → Bool))
    (hT : ∀ p ∈ slabCubeBody f, ∃ b ∈ T, IlluminatesBy (slabCubeBody f) (w b) p) :
    unitCubeFaceHitNumber (slabCubeBody f) ≤ illuminationNumber (slabCubeBody f) ∧
      illuminationNumber (slabCubeBody f) ≤ T.card := by
  let V := T.image w
  have hV : Illuminates (slabCubeBody f) (V : Set _) := by
    intro p hp
    rw [intrinsicFrontier_eq_sdiff (rsClosed f)] at hp
    obtain ⟨b, hb, hbp⟩ := hT p hp.1
    exact ⟨w b, Finset.mem_image_of_mem w hb, hbp⟩
  have hn := rsFrontier_ne f hNorm
  refine ⟨?_, le_trans (illuminationNumber_le_of_illuminates hn hV)
    Finset.card_image_le⟩
  let A := {n : ℕ | ∃ U : Finset (Fin d → ℝ), U.card ≤ n ∧
    Illuminates (slabCubeBody f) (U : Set _)}
  have hA : A.Nonempty := ⟨V.card, V, le_rfl, hV⟩
  obtain ⟨U, hU, hUi⟩ := Nat.sInf_mem hA
  rw [illuminationNumber, if_pos hn]
  exact le_trans (rsLowerFromLights f hNorm U hUi) hU

private lemma rsAnyCorner {d : ℕ} (fix : Fin d → Option Bool) :
    ∃ b : Fin d → Bool, cornerOnFace fix b := by
  refine ⟨fun j => (fix j).getD false, ?_⟩
  intro j c hc
  simp [hc]

private lemma rsMinHit {d : ℕ} (K : Set (Fin d → ℝ)) :
    ∃ T : Finset (Fin d → Bool), T.card = unitCubeFaceHitNumber K ∧
      ∀ fix, (K ∩ unitCubeFace fix).Nonempty → ∃ b ∈ T, cornerOnFace fix b := by
  let A := {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix, (K ∩ unitCubeFace fix).Nonempty → ∃ b ∈ T, cornerOnFace fix b}
  have hA : A.Nonempty := by
    refine ⟨_, Finset.univ, le_rfl, ?_⟩
    intro fix _
    obtain ⟨b, hb⟩ := rsAnyCorner fix
    exact ⟨b, Finset.mem_univ _, hb⟩
  obtain ⟨T, hc, hT⟩ := Nat.sInf_mem hA
  have hle : sInf A ≤ T.card := Nat.sInf_le ⟨T, le_rfl, hT⟩
  exact ⟨T, le_antisymm hc hle, hT⟩

private lemma rsMinHitLt {d : ℕ} (K : Set (Fin d → ℝ)) (r : ℕ) :
    ∃ T : Finset (Fin d → Bool), T.card = unitCubeFaceHitNumberLt K r ∧
      ∀ fix, faceFreeDim fix < r → (K ∩ unitCubeFace fix).Nonempty →
        ∃ b ∈ T, cornerOnFace fix b := by
  let A := {n : ℕ | ∃ T : Finset (Fin d → Bool), T.card ≤ n ∧
    ∀ fix, faceFreeDim fix < r → (K ∩ unitCubeFace fix).Nonempty →
      ∃ b ∈ T, cornerOnFace fix b}
  have hA : A.Nonempty := by
    refine ⟨_, Finset.univ, le_rfl, ?_⟩
    intro fix _ _
    obtain ⟨b, hb⟩ := rsAnyCorner fix
    exact ⟨b, Finset.mem_univ _, hb⟩
  obtain ⟨T, hc, hT⟩ := Nat.sInf_mem hA
  have hle : sInf A ≤ T.card := Nat.sInf_le ⟨T, le_rfl, hT⟩
  exact ⟨T, le_antisymm hc hle, hT⟩

private lemma rsSubsetCard {d : ℕ} {F : Finset (Fin d)} {n : ℕ}
    (h : n ≤ F.card) : ∃ S : Finset (Fin d), S ⊆ F ∧ S.card = n := by
  induction n with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | succ n ih =>
    obtain ⟨T, hT, ht⟩ := ih (by omega)
    have hex : ∃ j ∈ F, j ∉ T := by
      by_contra hn
      have hs : F ⊆ T := by
        intro j hj
        by_contra hj'
        exact hn ⟨j, hj, hj'⟩
      have hle := Finset.card_le_card hs
      omega
    obtain ⟨j, hj, hj'⟩ := hex
    refine ⟨insert j T, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hj
      · exact hT hi'
    · rw [Finset.card_insert_of_notMem hj', ht]

private def rsColor {d : ℕ} (r : ℕ) (v : Fin d → Bool) : ZMod (r + 1) :=
  ((Finset.univ.filter fun j => v j = true).card : ℕ)

private lemma rsColor_face {d : ℕ} (r : ℕ) (c : ZMod (r + 1))
    (fix : Fin d → Option Bool) (hdim : r ≤ faceFreeDim fix) :
    ∃ b, cornerOnFace fix b ∧ rsColor r b = c := by
  let F := Finset.univ.filter fun j => fix j = none
  let H := Finset.univ.filter fun j => fix j = some true
  let z : ZMod (r + 1) := c - (H.card : ZMod (r + 1))
  have hz : z.val ≤ F.card := by
    have hlt : z.val < r + 1 := ZMod.val_lt z
    change r ≤ F.card at hdim
    omega
  obtain ⟨S, hS, hcard⟩ := rsSubsetCard (F := F) hz
  let b : Fin d → Bool := fun j => decide (j ∈ H ∪ S)
  have hdis : Disjoint H S := by
    rw [Finset.disjoint_left]
    intro j hj hsj
    have h₁ := (Finset.mem_filter.mp hj).2
    have h₂ := (Finset.mem_filter.mp (hS hsj)).2
    simp [h₁] at h₂
  refine ⟨b, ?_, ?_⟩
  · intro j x hx
    have hn : j ∉ S := by
      intro hj
      have h := (Finset.mem_filter.mp (hS hj)).2
      simp [hx] at h
    cases x <;> simp [b, H, hx, hn]
  · have he : Finset.univ.filter (fun j => b j = true) = H ∪ S := by
      ext j
      simp [b]
    unfold rsColor
    rw [he, Finset.card_union_of_disjoint hdis, hcard, Nat.cast_add,
      ZMod.natCast_zmod_val]
    unfold z
    abel

private lemma rsSmallColor {d : ℕ} (r : ℕ) (R : Finset (Fin d → Bool)) :
    ∃ c : ZMod (r + 1), (R.filter fun b => rsColor r b = c).card ≤
      R.card / (r + 1) := by
  let n : ZMod (r + 1) → ℕ := fun c => (R.filter fun b => rsColor r b = c).card
  obtain ⟨c, _, hmin⟩ := Finset.exists_min_image Finset.univ n
    (Finset.univ_nonempty : (Finset.univ : Finset (ZMod (r + 1))).Nonempty)
  have hsum : ∑ a : ZMod (r + 1), n a = R.card := by
    calc
      ∑ a : ZMod (r + 1), n a =
          ∑ a : ZMod (r + 1), ∑ b ∈ R, if rsColor r b = a then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            simp [n, ← Finset.sum_filter]
      _ = ∑ b ∈ R, ∑ a : ZMod (r + 1), if rsColor r b = a then 1 else 0 :=
        Finset.sum_comm
      _ = R.card := by simp
  have hle : (∑ _a : ZMod (r + 1), n c) ≤ ∑ a : ZMod (r + 1), n a :=
    Finset.sum_le_sum fun a ha => hmin a ha
  rw [hsum] at hle
  have hmul : n c * (r + 1) ≤ R.card := by
    simpa [ZMod.card, Nat.mul_comm] using hle
  exact ⟨c, (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mpr hmul⟩

private lemma rsAugment {d : ℕ} (K : Set (Fin d → ℝ)) (r : ℕ) :
    ∃ U : Finset (Fin d → Bool),
      U.card ≤ unitCubeFaceHitNumberLt K r +
        (2 ^ d - unitCubeFaceHitNumberLt K r) / (r + 1) ∧
      (∀ fix, faceFreeDim fix < r → (K ∩ unitCubeFace fix).Nonempty →
        ∃ b ∈ U, cornerOnFace fix b) ∧
      ∀ fix, r ≤ faceFreeDim fix → ∃ b ∈ U, cornerOnFace fix b := by
  obtain ⟨T, hcard, hT⟩ := rsMinHitLt K r
  let R := Finset.univ \ T
  obtain ⟨c, hc⟩ := rsSmallColor r R
  let C := R.filter fun b => rsColor r b = c
  have hR : R.card = 2 ^ d - unitCubeFaceHitNumberLt K r := by
    unfold R
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), hcard]
    simp [Fintype.card_fun]
  refine ⟨T ∪ C, ?_, ?_, ?_⟩
  · have hle : C.card ≤ (2 ^ d - unitCubeFaceHitNumberLt K r) / (r + 1) := by
      rw [← hR]
      exact hc
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add hcard.le hle)
  · intro fix hd hfix
    obtain ⟨b, hb, hbf⟩ := hT fix hd hfix
    exact ⟨b, Finset.mem_union_left _ hb, hbf⟩
  · intro fix hd
    obtain ⟨b, hb, hbc⟩ := rsColor_face r c fix hd
    refine ⟨b, ?_, hb⟩
    by_cases h : b ∈ T
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩, hbc⟩)

private lemma rsCount {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    {w : (Fin d → Bool) → (Fin d → ℝ)} (hw : rsLights f t w)
    (r : ℕ) (hr : 1 ≤ r)
    (h : ∀ S : Finset (Fin d), S.card ≤ r → rsIndep (scaledSlabMatrix f t) S →
      ∑ j ∈ S, colSumAbs (scaledSlabMatrix f t) j ≤ 1) :
    unitCubeFaceHitNumber (slabCubeBody f) ≤ illuminationNumber (slabCubeBody f) ∧
      illuminationNumber (slabCubeBody f) ≤ unitCubeFaceHitNumberLt (slabCubeBody f) r +
        (2 ^ d - unitCubeFaceHitNumberLt (slabCubeBody f) r) / (r + 1) := by
  let M := scaledSlabMatrix f t
  obtain ⟨U, hU, hsmall, hlarge⟩ := rsAugment (slabCubeBody f) r
  have hcov : ∀ p ∈ slabCubeBody f,
      ∃ b ∈ U, IlluminatesBy (slabCubeBody f) (w b) p := by
    apply rsCover f hNorm t ht hw U
    intro q hq hind
    by_cases hj : (rsFrac q).card < r
    · obtain ⟨b, hb, hbf⟩ := hsmall (rsFace q)
        (by rw [rsFace_dim]; exact hj) ⟨q, hq, rsFace_mem hq.1⟩
      have hmatch := rsFace_matches hbf
      refine ⟨b, hb, hmatch, ?_⟩
      apply rsRowBound M q hq.1 b hmatch (rsSign f q) (rsSign_abs f q)
      intro i
      apply le_trans _ (h (rsFrac q) hj.le hind)
      apply Finset.sum_le_sum
      intro j _
      exact Finset.single_le_sum (f := fun k => |M k j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    · obtain ⟨E, hE, hc⟩ :=
        rsSubsetCard (F := rsFrac q) (n := r) (le_of_not_gt hj)
      have hindE : rsIndep M E := rsIndep_subset hE hind
      have hsum := h E hc.le hindE
      have hW := rsZeroWeights M r hr h (rsFrac q \ E)
      have hb : (∑ j ∈ E, colSumAbs M j) + roundW M (rsFrac q \ E) ≤ 1 :=
        le_trans (add_le_add hsum hW) (by norm_num)
      obtain ⟨fix, hfree, h₀, h₁, hf⟩ :=
        rsReserve hm M q hq.1 (rsSign f q) (rsSign_abs f q) E hE hb
          (lt_of_le_of_lt hW zero_lt_one)
      have hdim : faceFreeDim fix = r := by
        have he : Finset.univ.filter (fun j => fix j = none) = E := by
          ext j
          simp [hfree]
        unfold faceFreeDim
        rw [he, hc]
      obtain ⟨b, hbu, hbf⟩ := hlarge fix hdim.ge
      have hmatch : rsMatches q b := by
        intro j
        exact ⟨fun hqj => hbf j false (h₀ j hqj), fun hqj => hbf j true (h₁ j hqj)⟩
      exact ⟨b, hbu, hmatch, hf b hbf⟩
  obtain ⟨hl, hu⟩ := rsBounds f hNorm w U hcov
  exact ⟨hl, le_trans hu hU⟩

private lemma rsExact {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    {w : (Fin d → Bool) → (Fin d → ℝ)} (hw : rsLights f t w)
    (h : ∀ S : Finset (Fin d), rsIndep (scaledSlabMatrix f t) S →
      ∀ i, ∑ j ∈ S, |scaledSlabMatrix f t i j| ≤ 1) :
    illuminationNumber (slabCubeBody f) = unitCubeFaceHitNumber (slabCubeBody f) := by
  obtain ⟨T, hc, hT⟩ := rsMinHit (slabCubeBody f)
  have hcov : ∀ p ∈ slabCubeBody f,
      ∃ b ∈ T, IlluminatesBy (slabCubeBody f) (w b) p := by
    apply rsCover f hNorm t ht hw T
    intro q hq hind
    obtain ⟨b, hb, hbf⟩ := hT (rsFace q) ⟨q, hq, rsFace_mem hq.1⟩
    have hmatch := rsFace_matches hbf
    exact ⟨b, hb, hmatch, rsRowBound (scaledSlabMatrix f t) q hq.1 b hmatch
      (rsSign f q) (rsSign_abs f q) (h (rsFrac q) hind)⟩
  obtain ⟨hl, hu⟩ := rsBounds f hNorm w T hcov
  exact le_antisymm (hu.trans hc.le) hl

/-- **Theorem 1.20 (`\label{X:reserve}`, §22):** Common-witness subface illumination,
`τ(K) ≤ I(K) ≤ τ_{<r}(K) + ⌊(2^d - τ_{<r}(K)) / (r + 1)⌋`, and exact equality `I(K) = τ(K)`. -/
theorem theorem_1_20_proof {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hCommon : HasCommonWitness f t) :
    let M := scaledSlabMatrix f t
    let K := slabCubeBody f
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      ∀ p ∈ intrinsicFrontier ℝ K,
        let J := Finset.univ.filter fun j : Fin d => 0 < p j ∧ p j < 1
        ∀ E : Finset (Fin d), E ⊆ J →
          (∑ j ∈ E, colSumAbs M j) + roundW M (J \ E) ≤ 1 →
          roundW M (J \ E) < 1 →
          ∃ fix : Fin d → Option Bool,
            (∀ j : Fin d, fix j = none ↔ j ∈ E) ∧
            (∀ j : Fin d, p j = 0 → fix j = some false) ∧
            (∀ j : Fin d, p j = 1 → fix j = some true) ∧
            ∀ v : Fin d → Bool, cornerOnFace fix v → IlluminatesBy K (w v) p) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ d →
      (∀ S : Finset (Fin d), S.card ≤ r →
        LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) →
        ∑ j ∈ S, colSumAbs M j ≤ 1) →
      unitCubeFaceHitNumber K ≤ illuminationNumber K ∧
      illuminationNumber K ≤ unitCubeFaceHitNumberLt K r +
        (2 ^ d - unitCubeFaceHitNumberLt K r) / (r + 1)) ∧
    ((∀ S : Finset (Fin d),
        LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) →
        ∀ i : Fin m, ∑ j ∈ S, |M i j| ≤ 1) →
      illuminationNumber K = unitCubeFaceHitNumber K) ∧
    ((∀ S : Finset (Fin d), S.card ≤ M.rank →
        LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.1) →
        ∑ j ∈ S, colSumAbs M j ≤ 1) →
      illuminationNumber K = unitCubeFaceHitNumber K) := by
  let M := scaledSlabMatrix f t
  obtain ⟨w, hw⟩ := rsChooseLights f hNorm t hCommon
  refine ⟨⟨w, fun v => (hw v).1, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp J E hE hb hW
    rw [intrinsicFrontier_eq_sdiff (rsClosed f)] at hp
    obtain ⟨fix, hfree, h₀, h₁, hf⟩ :=
      rsReserve hm M p hp.1.1 (rsSign f p) (rsSign_abs f p) E hE hb hW
    refine ⟨fix, hfree, h₀, h₁, ?_⟩
    intro v hv
    have hmatch : rsMatches p v := by
      intro j
      exact ⟨fun hj => hv j false (h₀ j hj), fun hj => hv j true (h₁ j hj)⟩
    exact rsIlluminate f hNorm t ht0 hw hp.1 (q := p) (fun _ => rfl)
      hmatch (hf v hv)
  · intro r hr _ h
    exact rsCount hm f hNorm t ht0 hw r hr h
  · intro h
    exact rsExact f hNorm t ht0 hw h
  · intro h
    apply rsExact f hNorm t ht0 hw
    intro S hi i
    apply le_trans _ (h S (rsIndep_rank hi) hi)
    apply Finset.sum_le_sum
    intro j _
    exact Finset.single_le_sum (f := fun k => |M k j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

end SlabsIllumination
