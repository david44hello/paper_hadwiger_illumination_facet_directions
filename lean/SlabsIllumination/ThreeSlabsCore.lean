-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

/-!
# Families VW & X Core (`§12`): Feasibility Separation and Cube-Face Reduction for `m` Slabs

Provides the shared geometry for `slabCubeBody f` (`\eqref{slabs}`):
- Convex-cone feasibility separation (`slab_feasible_of_sum_pos_lt` / `slab_infeasible_sep`),
  giving `\eqref{V:sep}` and coordinate-neighbor inequality `\eqref{V:zero}`.
- Extreme-minimizer target reduction (`slab_target_reduce`), reducing any boundary point `p ∈ ∂K`
  with `k ≥ 1` active slab constraints to a subface `Q ⊆ F(p)` of dimension `< k` (at most a
  square for `m = 3`) on which every corner is exterior and satisfies `min_Y Y(b) ≤ 0`.
- Illumination criterion from corner sign prescriptions (`slab_illuminates_of_prescribed`).
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open Filter
open scoped Topology

/-- Reflected affine height: `false ↦ f_i`, `true ↦ 1 - f_i` (so a low sign on the reflection
means increasing `f_i` when `sign = false` and decreasing `f_i` when `sign = true`). -/
def reflectedHeight {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (i : Fin m) (hi : Bool) : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
  if hi then AffineMap.const ℝ (Fin d → ℝ) (1 : ℝ) - f i else f i

private lemma height_add {d : ℕ} (Y : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x v : Fin d → ℝ) :
    Y (x + v) = Y x + Y.linear v := by
  simpa [vadd_eq_add, add_comm] using Y.map_vadd x v

private lemma height_sub {d : ℕ} (Y : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x y : Fin d → ℝ) :
    Y.linear (x - y) = Y x - Y y := by
  have h := height_add Y y (x - y)
  rw [add_comm y (x - y), sub_add_cancel] at h
  linarith

private lemma height_continuous {d : ℕ} (Y : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    Continuous Y := by
  have he : (fun x => Y x) = fun x => Y 0 + Y.linear x := by
    funext x
    simpa using height_add Y 0 x
  change Continuous (fun x => Y x)
  rw [he]
  exact continuous_const.add Y.linear.continuous_of_finiteDimensional

private def inwardVector {d : ℕ} (b : Fin d → Bool) : Fin d → ℝ :=
  fun j => if b j then -1 else 1

private lemma inwardVector_spec {d : ℕ} (b : Fin d → Bool) :
    IsStrictlyInwardAtCorner b (inwardVector b) := by
  intro j
  cases hj : b j <;> simp [inwardVector, hj]

private lemma inwardVector_add {d : ℕ} (b : Fin d → Bool)
    (x : Fin d → ℝ) (hx : x ∈ unitCube d) (t : ℝ) (ht : 0 ≤ t) :
    IsStrictlyInwardAtCorner b (inwardVector b + t • (x - cornerVec b)) := by
  intro j
  by_cases hj : b j = true
  · rw [if_pos hj]
    change inwardVector b j + t * (x j - cornerVec b j) < 0
    simp only [inwardVector, cornerVec, if_pos hj]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (hx j).2)]
  · rw [if_neg hj]
    change 0 < inwardVector b j + t * (x j - cornerVec b j)
    simp only [inwardVector, cornerVec, if_neg hj, sub_zero]
    linarith [mul_nonneg ht (hx j).1]

private lemma nonnegative_slope {x y u : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → x < y + t * u) :
    0 ≤ u := by
  by_contra! hu
  have hxy : x < y := by simpa using h 0 le_rfl
  have ht := h ((x - y) / u)
    (div_pos_of_neg_of_neg (sub_neg.mpr hxy) hu).le
  rw [div_mul_cancel₀ _ hu.ne] at ht
  linarith

private lemma separate_inward {d : ℕ} {ι : Type} [DecidableEq ι]
    (Y : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (b : Fin d → Bool) (R : Finset ι) (hRne : R.Nonempty)
    (hInfeas : ¬ ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner b w ∧
      ∀ i ∈ R, 0 < (Y i).linear w) :
    ∃ c : ι → ℝ,
      (∀ i ∈ R, 0 ≤ c i) ∧
      (∃ i ∈ R, c i = 1) ∧
      (∀ i ∈ R, c i ≤ 1) ∧
      ∀ x ∈ unitCube d, ∑ i ∈ R, c i * Y i x ≤
        ∑ i ∈ R, c i * Y i (cornerVec b) := by
  classical
  let A : (Fin d → ℝ) →ₗ[ℝ] (↥R → ℝ) :=
    LinearMap.pi fun i : ↥R => -(Y i.val).linear
  let U : Set (Fin d → ℝ) := {w | IsStrictlyInwardAtCorner b w}
  let S : Set (↥R → ℝ) := {x | ∀ i, x i < 0}
  let T : Set (↥R → ℝ) := A '' U
  have hneg : Convex ℝ (Set.Iio (0 : ℝ)) := convex_Iio _
  have hpos : Convex ℝ (Set.Ioi (0 : ℝ)) := convex_Ioi _
  have hU : Convex ℝ U := by
    intro x hx y hy a c ha hc hac j
    have hxj := hx j
    have hyj := hy j
    by_cases hj : b j = true
    · rw [if_pos hj] at hxj hyj ⊢
      exact hneg (show x j ∈ Set.Iio (0 : ℝ) from hxj)
        (show y j ∈ Set.Iio (0 : ℝ) from hyj) ha hc hac
    · rw [if_neg hj] at hxj hyj ⊢
      exact hpos (show x j ∈ Set.Ioi (0 : ℝ) from hxj)
        (show y j ∈ Set.Ioi (0 : ℝ) from hyj) ha hc hac
  have hS : Convex ℝ S := by
    intro x hx y hy a c ha hc hac i
    exact hneg (show x i ∈ Set.Iio (0 : ℝ) from hx i)
      (show y i ∈ Set.Iio (0 : ℝ) from hy i) ha hc hac
  have hSo : IsOpen S := by
    change IsOpen {x : ↥R → ℝ | ∀ i, x i < 0}
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_apply i) continuous_const
  have hT : Convex ℝ T := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a c ha hc hac
    refine ⟨a • x + c • y, hU hx hy ha hc hac, ?_⟩
    rw [map_add, map_smul, map_smul]
  have hdis : Disjoint S T := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hs ⟨w, hw, rfl⟩
    apply hInfeas
    refine ⟨w, hw, ?_⟩
    intro i hi
    have h : -(Y i).linear w < 0 := hs ⟨i, hi⟩
    linarith
  have hsep : ∃ (F : (↥R → ℝ) →L[ℝ] ℝ) (a : ℝ),
      (∀ x ∈ S, F x < a) ∧ ∀ y ∈ T, a ≤ F y := by
    apply geometric_hahn_banach_open <;> assumption
  obtain ⟨F, a, hFS, hFT⟩ := hsep
  let z : ↥R → ℝ := fun _ => -1
  have hz : z ∈ S := by
    intro i
    change (-1 : ℝ) < 0
    norm_num
  let e : ι → ↥R → ℝ := fun i j => if i = j.val then 1 else 0
  let c : ι → ℝ := fun i => F (e i)
  have hc (i : ι) : 0 ≤ c i := by
    apply nonnegative_slope (x := F z) (y := a)
    intro t ht
    have hzt : z - t • e i ∈ S := by
      intro j
      change (-1 : ℝ) - t * (if i = j.val then 1 else 0) < 0
      split <;> linarith
    have h := hFS _ hzt
    rw [map_sub, map_smul, smul_eq_mul] at h
    exact sub_lt_iff_lt_add.mp h
  have hrepr (g : ι → ℝ) :
      F (fun i : ↥R => g i.val) = ∑ i ∈ R, c i * g i := by
    have he : (fun i : ↥R => g i.val) = ∑ i ∈ R, g i • e i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j.val j.property]
      · simp [e]
      · intro i _ hij
        simp [e, hij]
    rw [he, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [c, map_smul, smul_eq_mul, mul_comm]
  have hv : A (inwardVector b) ∈ T :=
    ⟨inwardVector b, inwardVector_spec b, rfl⟩
  have hA (x : Fin d → ℝ) (hx : x ∈ unitCube d) :
      0 ≤ F (A (x - cornerVec b)) := by
    apply nonnegative_slope (x := F z) (y := F (A (inwardVector b)))
    intro t ht
    have hmem : A (inwardVector b + t • (x - cornerVec b)) ∈ T :=
      ⟨_, inwardVector_add b x hx t ht, rfl⟩
    have h := (hFS _ hz).trans_le (hFT _ hmem)
    simpa only [map_add, map_smul, smul_eq_mul] using h
  obtain ⟨k, hk, hmax⟩ := R.exists_max_image c hRne
  have hck : 0 < c k := by
    by_contra! h
    have hc0 (i : ι) (hi : i ∈ R) : c i = 0 :=
      le_antisymm ((hmax i hi).trans h) (hc i)
    have hzero (g : ι → ℝ) : F (fun i : ↥R => g i.val) = 0 := by
      rw [hrepr]
      exact Finset.sum_eq_zero fun i hi => by rw [hc0 i hi, zero_mul]
    have hz0 : F z = 0 := hzero (fun _ => -1)
    have hv0 : F (A (inwardVector b)) = 0 :=
      hzero (fun i => -(Y i).linear (inwardVector b))
    exact (ne_of_lt ((hFS _ hz).trans_le (hFT _ hv))) (hz0.trans hv0.symm)
  refine ⟨fun i => (c k)⁻¹ * c i, ?_, ?_, ?_, ?_⟩
  · exact fun i _ => mul_nonneg (inv_nonneg.mpr hck.le) (hc i)
  · exact ⟨k, hk, inv_mul_cancel₀ hck.ne'⟩
  · intro i hi
    calc
      (c k)⁻¹ * c i ≤ (c k)⁻¹ * c k :=
        mul_le_mul_of_nonneg_left (hmax i hi) (inv_nonneg.mpr hck.le)
      _ = 1 := inv_mul_cancel₀ hck.ne'
  · intro x hx
    have hbase : 0 ≤ ∑ i ∈ R, c i * (Y i (cornerVec b) - Y i x) := by
      rw [← hrepr (fun i => Y i (cornerVec b) - Y i x)]
      have he : (fun i : ↥R => Y i.val (cornerVec b) - Y i.val x) =
          A (x - cornerVec b) := by
        funext i
        change Y i.val (cornerVec b) - Y i.val x =
          -(Y i.val).linear (x - cornerVec b)
        rw [height_sub, neg_sub]
      rw [he]
      exact hA x hx
    simp only [mul_sub, Finset.sum_sub_distrib] at hbase
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hbase) (inv_nonneg.mpr hck.le)

/-- Feasibility criterion at corner `b` for a finite list of signed slab requests `R : Finset (Fin m × Bool)`:
there exists `w` strictly inward at `b` such that `(reflectedHeight f i s).linear w > 0` for all
`(i, s) ∈ R` if and only if no nonnegative combination `W = ∑ λ_r Y_r` (`max λ_r = 1`) attains its
maximum on `[0, 1]^d` at `b` (and any such `W` satisfies `W(b) ≥ 1`). In particular,
`∑_{(i, s) ∈ R} max 0 (reflectedHeight f i s (cornerVec b)) < 1` implies feasibility. -/
theorem slab_infeasible_sep {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f) (b : Fin d → Bool)
    (R : Finset (Fin m × Bool)) (hRne : R.Nonempty)
    (hInfeas : ¬ ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner b w ∧
      ∀ r ∈ R, 0 < (reflectedHeight f r.1 r.2).linear w) :
    ∃ lam : (Fin m × Bool) → ℝ,
      (∀ r ∈ R, 0 ≤ lam r) ∧
      (∃ r ∈ R, lam r = 1) ∧ (∀ r ∈ R, lam r ≤ 1) ∧
      (∀ x ∈ unitCube d,
        ∑ r ∈ R, lam r * reflectedHeight f r.1 r.2 x ≤
        ∑ r ∈ R, lam r * reflectedHeight f r.1 r.2 (cornerVec b)) ∧
      1 ≤ ∑ r ∈ R, lam r * reflectedHeight f r.1 r.2 (cornerVec b) := by
  let Y : (Fin m × Bool) → (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    fun r => reflectedHeight f r.1 r.2
  obtain ⟨lam, hn, hk, hu, hm⟩ := separate_inward Y b R hRne hInfeas
  refine ⟨lam, hn, hk, hu, hm, ?_⟩
  obtain ⟨r, hr, hkr⟩ := hk
  have hEndpoint (i : Fin m) (s : Bool) :
      ∃ x ∈ slabCubeBody f, reflectedHeight f i s x = 1 := by
    cases s with
    | false => exact (hNorm.2.2.2 i).2
    | true =>
      obtain ⟨x, hx, he⟩ := (hNorm.2.2.2 i).1
      refine ⟨x, hx, ?_⟩
      change 1 - f i x = 1
      rw [he, sub_zero]
  obtain ⟨x, hx, he⟩ := hEndpoint r.1 r.2
  change Y r x = 1 at he
  have hterm : ∀ i ∈ R, 0 ≤ lam i * Y i x := by
    rintro ⟨i, s⟩ hi
    apply mul_nonneg (hn _ hi)
    cases s with
    | false => exact (hx.2 i).1
    | true =>
      change 0 ≤ 1 - f i x
      exact sub_nonneg.mpr (hx.2 i).2
  have hsingle := Finset.single_le_sum hterm hr
  rw [hkr, he, mul_one] at hsingle
  exact hsingle.trans (hm x hx.1)

/-- Immediate consequence of `slab_infeasible_sep`: if the sum of positive parts of the requested
reflected heights at corner `b` is strictly less than `1`, a strictly inward light serving all of
them exists at `b`. -/
theorem slab_feasible_of_sum_pos_lt {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f) (b : Fin d → Bool)
    (R : Finset (Fin m × Bool))
    (hsum : ∑ r ∈ R, max (0 : ℝ) (reflectedHeight f r.1 r.2 (cornerVec b)) < 1) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner b w ∧
      ∀ r ∈ R, 0 < (reflectedHeight f r.1 r.2).linear w := by
  by_cases hR : R.Nonempty
  · by_contra h
    obtain ⟨lam, hn, _, hu, _, hlarge⟩ :=
      slab_infeasible_sep f hNorm b R hR h
    apply (not_le_of_gt hsum)
    apply hlarge.trans
    apply Finset.sum_le_sum
    intro r hr
    let y := reflectedHeight f r.1 r.2 (cornerVec b)
    change lam r * y ≤ max 0 y
    calc
      lam r * y ≤ lam r * max 0 y :=
        mul_le_mul_of_nonneg_left (le_max_right 0 y) (hn r hr)
      _ ≤ 1 * max 0 y :=
        mul_le_mul_of_nonneg_right (hu r hr) (le_max_left 0 y)
      _ = max 0 y := one_mul _
  · refine ⟨inwardVector b, inwardVector_spec b, ?_⟩
    intro r hr
    exact (hR ⟨r, hr⟩).elim

private lemma enters_interval {a v : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : a = 0 → 0 < v) (h₁ : a = 1 → v < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * v ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hc : Continuous (fun t : ℝ => a + t * v) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlim : Tendsto (fun t : ℝ => a + t * v) (𝓝[>] 0) (𝓝 a) := by
    have h : Tendsto (fun t : ℝ => a + t * v) (𝓝 0) (𝓝 a) := by
      simpa using hc.tendsto (0 : ℝ)
    exact h.mono_left nhdsWithin_le_nhds
  have hlo : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < a + t * v := by
    rcases ha.1.eq_or_lt with h | h
    · exact ht.mono fun t ht' =>
        add_pos_of_nonneg_of_pos ha.1 (mul_pos ht' (h₀ h.symm))
    · exact hlim.eventually (show ∀ᶠ x in 𝓝 a, 0 < x from Ioi_mem_nhds h)
  have hhi : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t * v < 1 := by
    rcases ha.2.eq_or_lt with h | h
    · exact ht.mono fun t ht' => by
        have hm := mul_neg_of_pos_of_neg ht' (h₁ h)
        linarith
    · exact hlim.eventually (show ∀ᶠ x in 𝓝 a, x < 1 from Iio_mem_nhds h)
  exact hlo.and hhi

private def pinned {d : ℕ} (p x : Fin d → ℝ) : Prop :=
  ∀ j, (p j = 0 ∨ p j = 1) → x j = p j

private def freeDirection {d : ℕ} (q v : Fin d → ℝ) : Prop :=
  ∀ j, (q j = 0 ∨ q j = 1) → v j = 0

private lemma freeDirection_neg {d : ℕ} {q v : Fin d → ℝ}
    (hv : freeDirection q v) : freeDirection q (-v) := by
  intro j hj
  simp [hv j hj]

private lemma pinned_closed {d : ℕ} (p : Fin d → ℝ) :
    IsClosed {x | pinned p x} := by
  change IsClosed {x : Fin d → ℝ | ∀ j, (p j = 0 ∨ p j = 1) → x j = p j}
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro j
  by_cases hj : p j = 0 ∨ p j = 1
  · simp only [hj, true_implies]
    exact isClosed_eq (continuous_apply j) continuous_const
  · simp [hj]

private lemma pinned_step {d : ℕ} {p q v : Fin d → ℝ}
    (hpq : pinned p q) (hv : freeDirection q v) (t : ℝ) :
    pinned p (q + t • v) := by
  intro j hj
  have he := hpq j hj
  have hzero := hv j (by rwa [he])
  simp [he, hzero]

private lemma cube_both_steps {d : ℕ} {q v : Fin d → ℝ}
    (hq : q ∈ unitCube d) (hv : freeDirection q v) :
    ∃ t : ℝ, 0 < t ∧ q + t • v ∈ unitCube d ∧ q + t • (-v) ∈ unitCube d := by
  have hstep (w : Fin d → ℝ) (hw : freeDirection q w) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, q + t • w ∈ unitCube d := by
    change ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, q j + t * w j ∈ Set.Icc (0 : ℝ) 1
    refine Filter.eventually_all.mpr ?_
    intro j
    by_cases hj : q j = 0 ∨ q j = 1
    · exact Filter.Eventually.of_forall fun t => by
        simpa [hw j hj] using hq j
    · have h := enters_interval (v := w j) (hq j)
        (fun h => (hj (Or.inl h)).elim)
        (fun h => (hj (Or.inr h)).elim)
      exact h.mono fun _ h' => ⟨h'.1.le, h'.2.le⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (ht.and ((hstep v hv).and (hstep (-v) (freeDirection_neg hv)))).exists

private lemma free_dimension_bound {d : ℕ} {ι : Type} [Fintype ι]
    (Y : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (q : Fin d → ℝ)
    (J : Finset (Fin d))
    (hJ : ∀ j, (q j = 0 ∨ q j = 1) → j ∉ J)
    (hdown : ∀ v, freeDirection q v → (∀ i, (Y i).linear v < 0) → False)
    (hzero : ∀ v, freeDirection q v → (∀ i, (Y i).linear v = 0) → v = 0) :
    J.card < Fintype.card ι := by
  classical
  let E : (↥J → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun u j => if hj : j ∈ J then u ⟨j, hj⟩ else 0
      map_add' := by
        intro u v
        funext j
        by_cases hj : j ∈ J <;> simp [hj]
      map_smul' := by
        intro c u
        funext j
        by_cases hj : j ∈ J <;> simp [hj] }
  let A : ((↥J → ℝ) × ℝ) →ₗ[ℝ] (ι → ℝ) :=
    LinearMap.pi fun i =>
      (Y i).linear.comp (E.comp (LinearMap.fst ℝ (↥J → ℝ) ℝ)) +
        LinearMap.snd ℝ (↥J → ℝ) ℝ
  have hker : ∀ x, A x = 0 → x = 0 := by
    rintro ⟨u, t⟩ hx
    have he (i : ι) : (Y i).linear (E u) + t = 0 := congrFun hx i
    have hd : freeDirection q (E u) := by
      intro j hj
      change (if h : j ∈ J then u ⟨j, h⟩ else 0) = 0
      exact dif_neg (hJ j hj)
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exfalso
      apply hdown (-(E u)) (freeDirection_neg hd)
      intro i
      rw [map_neg]
      linarith [he i]
    · have hEu := hzero (E u) hd (fun i => by linarith [he i])
      have hu : u = 0 := by
        funext j
        have hj := congrFun hEu j.val
        simpa [E, j.property] using hj
      subst u
      subst t
      rfl
    · exfalso
      apply hdown (E u) hd
      intro i
      linarith [he i]
  have hinj : Function.Injective A := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  change J.card + 1 ≤ Fintype.card ι
  simpa [Module.finrank_prod, Module.finrank_pi] using hdim

private lemma reduced_face {d : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (Y : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d)
    (hAct : ∀ i, Y i p = 0) :
    ∃ fix : Fin d → Option Bool,
      (∀ j, (p j = 0 → fix j = some false) ∧ (p j = 1 → fix j = some true)) ∧
      faceFreeDim fix < Fintype.card ι ∧
      ∀ b : Fin d → Bool, cornerOnFace fix b →
        ∃ i, Y i (cornerVec b) ≤ 0 := by
  classical
  let S : Set (Fin d → ℝ) :=
    unitCube d ∩ ({x | pinned p x} ∩ {x | ∀ i, Y i x ≤ 0})
  have hclosed : IsClosed {x : Fin d → ℝ | ∀ i, Y i x ≤ 0} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (height_continuous (Y i)) continuous_const
  have hS : IsCompact S :=
    (isConvexBody_unitCube d).2.1.inter_right ((pinned_closed p).inter hclosed)
  have hpS : p ∈ S := by
    exact ⟨hp, (fun _ _ => rfl), fun i => (hAct i).le⟩
  let cost : (Fin d → ℝ) → ℝ := fun x => ∑ i, Y i x
  have hc : Continuous cost := by
    unfold cost
    exact continuous_finsetSum _ fun i _ => height_continuous (Y i)
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn ⟨p, hpS⟩ hc.continuousOn
  let D := S ∩ {x | cost x = cost q₀}
  have hD : IsCompact D :=
    hS.inter_right (isClosed_eq hc continuous_const)
  have hq₀D : q₀ ∈ D := ⟨hq₀, rfl⟩
  let energy : (Fin d → ℝ) → ℝ := fun x => ∑ j, (x j) ^ 2
  have henergy : Continuous energy := by
    unfold energy
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
  obtain ⟨q, hq, hmax⟩ :=
    hD.exists_isMaxOn ⟨q₀, hq₀D⟩ henergy.continuousOn
  have hcube : q ∈ unitCube d := hq.1.1
  have hpin : pinned p q := hq.1.2.1
  have hnonpos (i : ι) : Y i q ≤ 0 := hq.1.2.2 i
  have hcost : cost q = cost q₀ := hq.2
  have hdown : ∀ v, freeDirection q v →
      (∀ i, (Y i).linear v < 0) → False := by
    intro v hv hl
    obtain ⟨t, ht, hx, _⟩ := cube_both_steps hcube hv
    have hlt (i : ι) : Y i (q + t • v) < Y i q := by
      rw [height_add, map_smul, smul_eq_mul]
      have h := mul_neg_of_pos_of_neg ht (hl i)
      linarith
    have hxS : q + t • v ∈ S :=
      ⟨hx, pinned_step hpin hv t, fun i => (hlt i).le.trans (hnonpos i)⟩
    have hle : cost q ≤ cost (q + t • v) := hcost.le.trans (hmin hxS)
    have hstrict : cost (q + t • v) < cost q := by
      unfold cost
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hlt i
    exact (not_lt_of_ge hle) hstrict
  have hzero : ∀ v, freeDirection q v →
      (∀ i, (Y i).linear v = 0) → v = 0 := by
    intro v hv hl
    have hbound (w : Fin d → ℝ) (hw : freeDirection q w)
        (he : ∀ i, (Y i).linear w = 0) (t : ℝ)
        (hx : q + t • w ∈ unitCube d) :
        energy (q + t • w) ≤ energy q := by
      have hval (i : ι) : Y i (q + t • w) = Y i q := by
        rw [height_add, map_smul, he i, smul_zero, add_zero]
      have hxS : q + t • w ∈ S := by
        refine ⟨hx, pinned_step hpin hw t, ?_⟩
        intro i
        rw [hval i]
        exact hnonpos i
      have heq : cost (q + t • w) = cost q := by
        unfold cost
        exact Finset.sum_congr rfl fun i _ => hval i
      exact hmax (show q + t • w ∈ D from ⟨hxS, heq.trans hcost⟩)
    obtain ⟨t, ht, hx, hy⟩ := cube_both_steps hcube hv
    have hlneg (i : ι) : (Y i).linear (-v) = 0 := by
      rw [map_neg, hl i, neg_zero]
    have hxle := hbound v hv hl t hx
    have hyle := hbound (-v) (freeDirection_neg hv) hlneg t hy
    funext j
    change v j = 0
    by_contra hvj
    have hstrict :
        energy q + energy q < energy (q + t • v) + energy (q + t • (-v)) := by
      unfold energy
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_lt_sum
      · intro k _
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        nlinarith only [sq_nonneg (t * v k)]
      · refine ⟨j, Finset.mem_univ j, ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        nlinarith only [sq_pos_of_ne_zero (mul_ne_zero ht.ne' hvj)]
    exact (not_lt_of_ge (add_le_add hxle hyle)) hstrict
  let fix : Fin d → Option Bool := fun j =>
    if q j = 0 then some false else if q j = 1 then some true else none
  refine ⟨fix, ?_, ?_, ?_⟩
  · intro j
    constructor
    · intro hj
      have he := (hpin j (Or.inl hj)).trans hj
      simp [fix, he]
    · intro hj
      have he := (hpin j (Or.inr hj)).trans hj
      simp [fix, he]
  · unfold faceFreeDim
    refine free_dimension_bound Y q _ ?_ hdown hzero
    intro j hj
    rcases hj with hj | hj <;> simp [fix, hj]
  · intro b hb
    by_contra h
    have hv : freeDirection q (q - cornerVec b) := by
      intro j hj
      rcases hj with hj | hj
      · have he := hb j false (by simp [fix, hj])
        simp [cornerVec, he, hj]
      · have he := hb j true (by simp [fix, hj])
        simp [cornerVec, he, hj]
    apply hdown _ hv
    intro i
    have hi : 0 < Y i (cornerVec b) :=
      lt_of_not_ge fun hi => h ⟨i, hi⟩
    rw [height_sub]
    exact sub_neg.mpr ((hnonpos i).trans_lt hi)

/-- **Target reduction (`\eqref{V:face}`):** Let `p ∈ slabCubeBody f` have a nonempty set `R` of
active reflected heights (`reflectedHeight f r.1 r.2 p = 0`). Then there exists a subface
`fix` of the smallest cube face `F(p)` (`∀ j, (p j = 0 → fix j = some false) ∧ (p j = 1 → fix j = some true)`)
with `faceFreeDim fix < R.card` such that at every corner `b` of `fix`,
`∃ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec b) ≤ 0`. -/
theorem slab_target_reduce {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) (hp : p ∈ slabCubeBody f)
    (R : Finset (Fin m × Bool)) (hRne : R.Nonempty)
    (hAct : ∀ r ∈ R, reflectedHeight f r.1 r.2 p = 0) :
    ∃ fix : Fin d → Option Bool,
      (∀ j, (p j = 0 → fix j = some false) ∧ (p j = 1 → fix j = some true)) ∧
      faceFreeDim fix < R.card ∧
      ∀ b : Fin d → Bool, cornerOnFace fix b →
        ∃ r ∈ R, reflectedHeight f r.1 r.2 (cornerVec b) ≤ 0 := by
  classical
  obtain ⟨r₀, hr₀⟩ := hRne
  letI : Nonempty ↥R := ⟨⟨r₀, hr₀⟩⟩
  let Y : ↥R → (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    fun r => reflectedHeight f r.val.1 r.val.2
  obtain ⟨fix, hfix, hdim, hcorner⟩ :=
    reduced_face Y p hp.1 (fun r => hAct r.val r.property)
  refine ⟨fix, hfix, ?_, ?_⟩
  · simpa using hdim
  · intro b hb
    obtain ⟨r, hr⟩ := hcorner b hb
    exact ⟨r.val, r.property, hr⟩

private lemma slab_strict_interior {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (y : Fin d → ℝ)
    (hc : ∀ j, y j ∈ Set.Ioo (0 : ℝ) 1)
    (hs : ∀ i, f i y ∈ Set.Ioo (0 : ℝ) 1) :
    y ∈ intrinsicInterior ℝ (slabCubeBody f) := by
  have hc' : ∀ᶠ x in 𝓝 y, ∀ j, x j ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.eventually_all.mpr ?_
    intro j
    exact ((continuous_apply j).tendsto y).eventually
      (show ∀ᶠ z in 𝓝 (y j), z ∈ Set.Ioo (0 : ℝ) 1 from
        isOpen_Ioo.mem_nhds (hc j))
  have hs' : ∀ᶠ x in 𝓝 y, ∀ i, f i x ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.eventually_all.mpr ?_
    intro i
    exact ((height_continuous (f i)).tendsto y).eventually
      (show ∀ᶠ z in 𝓝 (f i y), z ∈ Set.Ioo (0 : ℝ) 1 from
        isOpen_Ioo.mem_nhds (hs i))
  have hmem : ∀ᶠ x in 𝓝 y, x ∈ slabCubeBody f := by
    refine (hc'.and hs').mono ?_
    intro x hx
    exact ⟨fun j => ⟨(hx.1 j).1.le, (hx.1 j).2.le⟩,
      fun i => ⟨(hx.2 i).1.le, (hx.2 i).2.le⟩⟩
  have hy : y ∈ slabCubeBody f :=
    ⟨fun j => ⟨(hc j).1.le, (hc j).2.le⟩,
      fun i => ⟨(hs i).1.le, (hs i).2.le⟩⟩
  let y' : affineSpan ℝ (slabCubeBody f) :=
    ⟨y, subset_affineSpan ℝ (slabCubeBody f) hy⟩
  refine ⟨y', ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds]
  have hsub : Continuous (fun z : affineSpan ℝ (slabCubeBody f) =>
      (z : Fin d → ℝ)) := continuous_subtype_val
  exact (hsub.tendsto y').eventually hmem

/-- If a vector `w` is strictly inward at a corner `b` of `F(p)` and strictly increases every
active reflected height at `p ∈ slabCubeBody f`, then `w` illuminates `p` in `slabCubeBody f`. -/
theorem slab_illuminatesBy_of_active {d m : ℕ} (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (p : Fin d → ℝ) (hp : p ∈ slabCubeBody f)
    (b : Fin d → Bool) (hb : ∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true))
    (w : Fin d → ℝ) (hw : IsStrictlyInwardAtCorner b w)
    (hAct : ∀ (i : Fin m) (s : Bool), reflectedHeight f i s p = 0 →
      0 < (reflectedHeight f i s).linear w) :
    IlluminatesBy (slabCubeBody f) w p := by
  have hcoord : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ j, (p + t • w) j ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.eventually_all.mpr ?_
    intro j
    change ∀ᶠ t : ℝ in 𝓝[>] 0, p j + t * w j ∈ Set.Ioo (0 : ℝ) 1
    apply enters_interval (hp.1 j)
    · intro hj
      simpa [(hb j).1 hj] using hw j
    · intro hj
      simpa [(hb j).2 hj] using hw j
  have hslab : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ i, f i (p + t • w) ∈ Set.Ioo (0 : ℝ) 1 := by
    refine Filter.eventually_all.mpr ?_
    intro i
    have h₀ : f i p = 0 → 0 < (f i).linear w := by
      intro hi
      exact hAct i false hi
    have h₁ : f i p = 1 → (f i).linear w < 0 := by
      intro hi
      have h := hAct i true (by
        change 1 - f i p = 0
        rw [hi, sub_self])
      change 0 < (0 : ℝ) - (f i).linear w at h
      linarith
    have h := enters_interval (hp.2 i) h₀ h₁
    simpa only [height_add, map_smul, smul_eq_mul] using h
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht', hc, hs⟩ := (ht.and (hcoord.and hslab)).exists
  exact ⟨t, ht', slab_strict_interior f (p + t • w) hc hs⟩

end SlabsIllumination
