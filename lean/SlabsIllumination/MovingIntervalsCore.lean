-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
import Mathlib.Tactic

/-!
# Family AAZ Core (`§14`): Moving Intervals — Directions, Vertices, and Compatibility

Provides the four shared lemmas of Section 14 (`Z:dirs`):
- `lemma_Z_mid` (`\label{Z:mid}`): midpoint feasibility at a crossed corner under `\eqref{Z:threshold}`.
- `lemma_Z_open` (`\label{Z:open}`): all-open corners satisfy `(H)`, and any open corner with
  `g(b) > min_C g` has a single light serving its entire fiber.
- `lemma_Z_move` (`\label{Z:move}`): vertex rank/independence (`f ≤ m - 1`, `|I| + |J| ≥ f + 1`)
  and auxiliary base point `q` with `≤ m - 2` fractional coordinates and `g(q) ≥ 0`.
- `lemma_AA_compat` (`\label{AA:compat}`): for `m = 4` (min length `1`), at a crossed corner every
  compatible pair `(I, J)` (`U_j - L_i < 1`) is served, and at most `3` directions cover all
  compatible pairs.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open Filter Topology

/-- Lower slack `D_i(x) = max_k L_k(x) - L_i(x) ≥ 0`. -/
def intervalLowerSlack {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (i : Fin m) (x : Fin d' → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun k => L k x) - L i x

/-- Upper slack `E_j(x) = (L_j(x) + s_j) - min_k (L_k(x) + s_k) ≥ 0`. -/
def intervalUpperSlack {d' m : ℕ} [NeZero m] (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (s : Fin m → ℝ) (j : Fin m) (x : Fin d' → ℝ) : ℝ :=
  (L j x + s j) - Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun k => L k x + s k)

/-- A direction `(u, v)` in `(Fin d' → ℝ) × ℝ` serves lower requests `I` and upper requests `J`
at base corner `b` if `u` is strictly inward at `b`, `(L i).linear u < v` for `i ∈ I`, and
`v < (L j).linear u` for `j ∈ J`. -/
def ServesIntervalReqs {d' m : ℕ} (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ)
    (b : Fin d' → Bool) (I J : Finset (Fin m)) (w : (Fin d' → ℝ) × ℝ) : Prop :=
  IsStrictlyInwardAtCorner b w.1 ∧
    (∀ i ∈ I, (L i).linear w.1 < w.2) ∧
    (∀ j ∈ J, w.2 < (L j).linear w.1)

private def miA {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => L i x)

private def miB {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ) (x : Fin d → ℝ) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => L i x + s i)

private lemma mi_le_A {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) (i : Fin m) :
    L i x ≤ miA L x :=
  Finset.le_sup' (fun k => L k x) (Finset.mem_univ i)

private lemma mi_B_le {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (x : Fin d → ℝ) (i : Fin m) :
    miB L s x ≤ L i x + s i :=
  Finset.inf'_le (fun k => L k x + s k) (Finset.mem_univ i)

private lemma mi_A_le {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x : Fin d → ℝ) (t : ℝ)
    (h : ∀ i, L i x ≤ t) : miA L x ≤ t :=
  Finset.sup'_le _ _ (fun i _ => h i)

private lemma mi_le_B {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (x : Fin d → ℝ) (t : ℝ) (h : ∀ i, t ≤ L i x + s i) :
    t ≤ miB L s x :=
  Finset.le_inf' _ _ (fun i _ => h i)

private lemma mi_extrema {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ) (x : Fin d → ℝ) :
    (∃ r, L r x = miA L x) ∧ (∃ l, L l x + s l = miB L s x) := by
  obtain ⟨r, _, hr⟩ := Finset.exists_max_image Finset.univ
    (fun i => L i x) ⟨0, Finset.mem_univ _⟩
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ
    (fun i => L i x + s i) ⟨0, Finset.mem_univ _⟩
  exact ⟨⟨r, le_antisymm (mi_le_A L x r)
    (mi_A_le L x _ (fun i => hr i (Finset.mem_univ i)))⟩,
    ⟨l, le_antisymm (mi_le_B L s x _ (fun i => hl i (Finset.mem_univ i)))
      (mi_B_le L s x l)⟩⟩

private lemma mi_min_le {m : ℕ} [NeZero m] (s : Fin m → ℝ) (i : Fin m) :
    intervalMinLen s ≤ s i :=
  Finset.inf'_le s (Finset.mem_univ i)

private lemma mi_add {d : ℕ} (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x u : Fin d → ℝ) : f (x + u) = f x + f.linear u := by
  simpa [vadd_eq_add, add_comm] using f.map_vadd x u

private lemma mi_sub {d : ℕ} (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x y : Fin d → ℝ) : f.linear (x - y) = f x - f y := by
  have h := mi_add f y (x - y)
  rw [add_sub_cancel] at h
  linarith

private lemma mi_continuous {d : ℕ} (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    Continuous f := by
  have h : (fun x => f x) = fun x => f 0 + f.linear x := by
    funext x
    simpa using mi_add f 0 x
  change Continuous (fun x => f x)
  rw [h]
  exact continuous_const.add f.linear.continuous_of_finiteDimensional

private lemma mi_eventually_lt {α : Type*} [TopologicalSpace α]
    {f g : α → ℝ} {x : α} (hf : Continuous f) (hg : Continuous g)
    (h : f x < g x) : ∀ᶠ y in 𝓝 x, f y < g y :=
  (isOpen_lt hf hg).mem_nhds h

private lemma mi_step_lt (a b u v : ℝ) (hab : a ≤ b)
    (h : a = b → u < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t * u < b + t * v := by
  rcases hab.eq_or_lt with he | he
  · have huv := h he
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [he]
    exact add_lt_add_right (mul_lt_mul_of_pos_left huv ht') _
  · apply eventually_nhdsWithin_of_eventually_nhds
    exact mi_eventually_lt
      (continuous_const.add (continuous_id.mul continuous_const))
      (continuous_const.add (continuous_id.mul continuous_const)) (by simpa)

private lemma mi_step_le (a b u v : ℝ) (hab : a ≤ b)
    (h : a = b → u = v) :
    ∀ᶠ t in 𝓝 (0 : ℝ), a + t * u ≤ b + t * v := by
  rcases hab.eq_or_lt with he | he
  · exact Eventually.of_forall fun t => by rw [he, h he]
  · have ht : ∀ᶠ t in 𝓝 (0 : ℝ), a + t * u < b + t * v :=
      mi_eventually_lt
        (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.add (continuous_id.mul continuous_const)) (by simpa)
    exact ht.mono fun _ hh => hh.le

private lemma mi_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : (interior K).Nonempty) : vectorSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK
  apply top_unique
  intro v _
  have hc : Continuous (fun t : ℝ => p + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ K := by
    apply hc.continuousAt.eventually
    simpa using (mem_interior_iff_mem_nhds.mp hp : K ∈ 𝓝 p)
  obtain ⟨t, ht, htK⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds
      (s := Set.Ioi (0 : ℝ)) he).and self_mem_nhdsWithin).exists
  have htpos : 0 < t := htK
  have hv := sub_mem_vectorSpan_of_mem_affineSpan
    (subset_affineSpan ℝ K ht) (subset_affineSpan ℝ K (interior_subset hp))
  have hv' : t • v ∈ vectorSpan ℝ K := by simpa using hv
  have hmem := (vectorSpan ℝ K).smul_mem t⁻¹ hv'
  simpa [smul_smul, htpos.ne'] using hmem

private lemma mi_affine_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : (interior K).Nonempty) : affineSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK
  apply top_unique
  intro x _
  have hv : x - p ∈ vectorSpan ℝ K := by
    rw [mi_span (K := K) ⟨p, hp⟩]
    exact Submodule.mem_top
  have hx := add_mem_affineSpan_of_mem_vectorSpan
    (subset_affineSpan ℝ K (interior_subset hp)) hv
  simpa [add_comm] using hx

private lemma mi_interior {d m : ℕ}
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (p : (Fin d → ℝ) × ℝ)
    (hx : ∀ j, 0 < p.1 j ∧ p.1 j < 1)
    (ht : ∀ i, L i p.1 < p.2 ∧ p.2 < L i p.1 + s i) :
    p ∈ interior (movingIntervalsBody L s) := by
  rw [mem_interior_iff_mem_nhds]
  have h₁ : ∀ᶠ q : (Fin d → ℝ) × ℝ in 𝓝 p,
      ∀ j, 0 < q.1 j ∧ q.1 j < 1 := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : Continuous (fun q : (Fin d → ℝ) × ℝ => q.1 j) :=
      (continuous_apply j).comp continuous_fst
    exact (mi_eventually_lt continuous_const hc (hx j).1).and
      (mi_eventually_lt hc continuous_const (hx j).2)
  have h₂ : ∀ᶠ q : (Fin d → ℝ) × ℝ in 𝓝 p,
      ∀ i, L i q.1 < q.2 ∧ q.2 < L i q.1 + s i := by
    apply Filter.eventually_all.mpr
    intro i
    have hc := (mi_continuous (L i)).comp
      (continuous_fst : Continuous (fun q : (Fin d → ℝ) × ℝ => q.1))
    exact (mi_eventually_lt hc continuous_snd (ht i).1).and
      (mi_eventually_lt continuous_snd (hc.add continuous_const) (ht i).2)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  exact ⟨fun j => ⟨(hq₁ j).1.le, (hq₁ j).2.le⟩,
    fun i => ⟨(hq₂ i).1.le, (hq₂ i).2.le⟩⟩

private lemma mi_closed {d m : ℕ}
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ) :
    IsClosed (movingIntervalsBody L s) := by
  have h₁ : IsClosed {p : (Fin d → ℝ) × ℝ | p.1 ∈ unitCube d} :=
    (isConvexBody_unitCube d).isClosed.preimage continuous_fst
  have h₂ : IsClosed {p : (Fin d → ℝ) × ℝ |
      ∀ i, L i p.1 ≤ p.2 ∧ p.2 ≤ L i p.1 + s i} := by
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro i
    have hc := (mi_continuous (L i)).comp
      (continuous_fst : Continuous (fun q : (Fin d → ℝ) × ℝ => q.1))
    exact (isClosed_le hc continuous_snd).inter
      (isClosed_le continuous_snd (hc.add continuous_const))
  exact h₁.inter h₂

/-- Serving all tight lower and upper constraints at a point `p ∈ movingIntervalsBody L s`
from a corner `b` of `F(p.1)` illuminates `p`. -/
theorem movingIntervals_illuminatesBy_of_reqs {d' m : ℕ}
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (p : (Fin d' → ℝ) × ℝ) (hp : p ∈ movingIntervalsBody L s)
    (b : Fin d' → Bool) (hb : ∀ j, (p.1 j = 0 → b j = false) ∧ (p.1 j = 1 → b j = true))
    (w : (Fin d' → ℝ) × ℝ)
    (hServ : ServesIntervalReqs L b
      (Finset.univ.filter fun i => p.2 = L i p.1)
      (Finset.univ.filter fun j => p.2 = L j p.1 + s j) w) :
    IlluminatesBy (movingIntervalsBody L s) w p := by
  have hx : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ j, 0 < p.1 j + t * w.1 j ∧ p.1 j + t * w.1 j < 1 := by
    apply Filter.eventually_all.mpr
    intro j
    have hl := mi_step_lt 0 (p.1 j) 0 (w.1 j) (hp.1 j).1 (by
      intro he
      simpa [(hb j).1 he.symm] using hServ.1 j)
    have hu := mi_step_lt (p.1 j) 1 (w.1 j) 0 (hp.1 j).2 (by
      intro he
      simpa [(hb j).2 he] using hServ.1 j)
    simpa only [mul_zero, add_zero] using hl.and hu
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∀ i, L i p.1 + t * (L i).linear w.1 < p.2 + t * w.2 ∧
        p.2 + t * w.2 < L i p.1 + s i + t * (L i).linear w.1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (mi_step_lt _ _ _ _ (hp.2 i).1 (fun he =>
      hServ.2.1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩))).and
      (mi_step_lt _ _ _ _ (hp.2 i).2 (fun he =>
        hServ.2.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)))
  obtain ⟨t, ⟨hxt, htt⟩, hpos⟩ := ((hx.and ht).and self_mem_nhdsWithin).exists
  refine ⟨t, hpos, ?_⟩
  rw [intrinsicInterior_eq_interior_of_top (mi_affine_span hNorm.2.1)]
  apply mi_interior L s
  · exact hxt
  · intro i
    change L i (p.1 + t • w.1) < p.2 + t * w.2 ∧
      p.2 + t * w.2 < L i (p.1 + t • w.1) + s i
    rw [mi_add, map_smul, smul_eq_mul]
    constructor
    · exact (htt i).1
    · linarith [(htt i).2]

private def miInward {d : ℕ} (b : Fin d → Bool) : Fin d → ℝ :=
  fun j => if b j then -1 else 1

private lemma mi_inward {d : ℕ} (b : Fin d → Bool) :
    IsStrictlyInwardAtCorner b (miInward b) := by
  intro j
  cases h : b j <;> simp [miInward, h]

private lemma mi_perturb {d m : ℕ}
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (b : Fin d → Bool)
    (I J : Finset (Fin m)) (u : Fin d → ℝ) (v : ℝ)
    (hu : ∀ k, if b k then u k ≤ 0 else 0 ≤ u k)
    (hl : ∀ i ∈ I, (L i).linear u < v)
    (hr : ∀ j ∈ J, v < (L j).linear u) :
    ∃ w, ServesIntervalReqs L b I J w := by
  let f := fun t : ℝ => u + t • miInward b
  have hc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ∈ I → (L i).linear (f t) < v := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : i ∈ I
    · have h := mi_eventually_lt
        ((L i).linear.continuous_of_finiteDimensional.comp hc)
        (continuous_const (y := v)) (x := (0 : ℝ)) (by simpa [f] using hl i hi)
      exact h.mono fun t ht _ => ht
    · exact Eventually.of_forall fun _ h => (hi h).elim
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, j ∈ J → v < (L j).linear (f t) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j ∈ J
    · have h := mi_eventually_lt (continuous_const (y := v))
        ((L j).linear.continuous_of_finiteDimensional.comp hc)
        (x := (0 : ℝ)) (by simpa [f] using hr j hj)
      exact h.mono fun t ht _ => ht
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have h₃ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ i, i ∈ I → (L i).linear (f t) < v) ∧
      (∀ j, j ∈ J → v < (L j).linear (f t)) :=
    eventually_nhdsWithin_of_eventually_nhds (h₁.and h₂)
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht⟩ := (h₃.and self_mem_nhdsWithin).exists
  have ht' : 0 < t := ht
  refine ⟨(f t, v), ?_, ht₁, ht₂⟩
  intro k
  have hk := hu k
  cases h : b k <;> simp [f, miInward, h] at hk ⊢ <;> linarith

private lemma mi_pair_direction {d m : ℕ}
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (b : Fin d → Bool)
    (I J : Finset (Fin m)) (hI : I.Nonempty) (hJ : J.Nonempty)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (h : ∀ i ∈ I, ∀ j ∈ J,
      L i q - L i (cornerVec b) < L j q - L j (cornerVec b)) :
    ∃ w, ServesIntervalReqs L b I J w := by
  let u := q - cornerVec b
  obtain ⟨r, hr, hmax⟩ :=
    Finset.exists_max_image I (fun i => (L i).linear u) hI
  obtain ⟨l, hl, hmin⟩ :=
    Finset.exists_min_image J (fun i => (L i).linear u) hJ
  have hrl : (L r).linear u < (L l).linear u := by
    dsimp [u]
    rw [mi_sub, mi_sub]
    exact h r hr l hl
  apply mi_perturb L b I J u (((L r).linear u + (L l).linear u) / 2)
  · intro k
    have hk := hq k
    cases hbk : b k <;> simp [u, cornerVec, hbk] <;> linarith [hk.1, hk.2]
  · intro i hi
    linarith [hmax i hi]
  · intro j hj
    linarith [hmin j hj]

private lemma mi_weight_direction {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (b : Fin d → Bool) (I J : Finset (Fin m)) (T : ℝ)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i < 1)
    (hdis : ∀ i ∈ I, i ∉ J)
    (hl : ∀ i ∈ I, T - L i (cornerVec b) ≤ a i * s i)
    (hu : ∀ j ∈ J, L j (cornerVec b) + s j - T ≤ a j * s j) :
    ∃ w, ServesIntervalReqs L b I J w := by
  classical
  have hm : 0 < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let δ := (1 - ∑ i, a i) / (m : ℝ)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hsum) hm
  let c := fun i => a i + δ
  have hc : ∀ i, 0 < c i := fun i => add_pos_of_nonneg_of_pos (ha i) hδ
  have hcs : ∑ i, c i = 1 := by
    simp only [c, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    dsimp [δ]
    field_simp
    <;> ring
  have hex : ∀ i : Fin m, ∃ p ∈ movingIntervalsBody L s,
      (i ∈ I → p.2 = L i p.1 + s i) ∧ (i ∈ J → p.2 = L i p.1) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨p, hp, he⟩ := (hNorm.2.2.2 i).2
      exact ⟨p, hp, fun _ => he, fun hj => (hdis i hi hj).elim⟩
    · obtain ⟨p, hp, he⟩ := (hNorm.2.2.2 i).1
      exact ⟨p, hp, fun h => (hi h).elim, fun _ => he⟩
  choose p hp hp' using hex
  let x := cornerVec b
  let u := ∑ i, c i • ((p i).1 - x)
  let v := ∑ i, c i * ((p i).2 - T)
  have hlin (k : Fin m) :
      (L k).linear u = ∑ i, c i * (L k (p i).1 - L k x) := by
    simp only [u, map_sum, map_smul, smul_eq_mul, mi_sub]
  have hbound (k : Fin m) :
      a k * s k < c k * s k := by
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right _ hδ) (hNorm.1 k)
  apply mi_perturb L b I J u v
  · intro k
    simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    cases hbk : b k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg (hc i).le
      simpa [x, cornerVec, hbk] using ((hp i).1 k).1
    · simp only [↓reduceIte]
      apply Finset.sum_nonpos
      intro i _
      apply mul_nonpos_of_nonneg_of_nonpos (hc i).le
      simpa [x, cornerVec, hbk] using ((hp i).1 k).2
  · intro k hk
    have hsingle : c k * s k ≤
        ∑ i, c i * ((p i).2 - L k (p i).1) := by
      have h := Finset.single_le_sum
        (f := fun i => c i * ((p i).2 - L k (p i).1))
        (fun i _ => mul_nonneg (hc i).le (sub_nonneg.mpr ((hp i).2 k).1))
        (Finset.mem_univ k)
      simpa [(hp' k).1 hk] using h
    have he : v - (L k).linear u =
        (∑ i, c i * ((p i).2 - L k (p i).1)) - (T - L k x) := by
      rw [hlin]
      unfold v
      rw [← Finset.sum_sub_distrib]
      calc
        _ = ∑ i, (c i * ((p i).2 - L k (p i).1) -
              c i * (T - L k x)) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcs, one_mul]
    have hlow : T - L k x ≤ a k * s k := hl k hk
    linarith [hbound k]
  · intro k hk
    have hsingle : c k * s k ≤
        ∑ i, c i * (L k (p i).1 + s k - (p i).2) := by
      have h := Finset.single_le_sum
        (f := fun i => c i * (L k (p i).1 + s k - (p i).2))
        (fun i _ => mul_nonneg (hc i).le (sub_nonneg.mpr ((hp i).2 k).2))
        (Finset.mem_univ k)
      simpa [(hp' k).2 hk] using h
    have he : (L k).linear u - v =
        (∑ i, c i * (L k (p i).1 + s k - (p i).2)) -
          (L k x + s k - T) := by
      rw [hlin]
      unfold v
      rw [← Finset.sum_sub_distrib]
      calc
        _ = ∑ i, (c i * (L k (p i).1 + s k - (p i).2) -
              c i * (L k x + s k - T)) := by
                apply Finset.sum_congr rfl
                intro i _
                ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcs, one_mul]
    have hupp : L k x + s k - T ≤ a k * s k := hu k hk
    linarith [hbound k]

/-- **Lemma 14.1 (`\label{Z:mid}`):** Let `θ > 0` satisfy `\eqref{Z:threshold}`. At any crossed
corner `b` (`intervalGap L s (cornerVec b) ≥ 0`), one direction strictly inward at `b` serves all
lower requests with `D_i(b) < θ + g(b)/2` and all upper requests with `E_j(b) < θ + g(b)/2`. -/
theorem lemma_Z_mid {d' m : ℕ} (hm : 4 ≤ m) [NeZero m]
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (θ : ℝ) (hθ : 0 < θ) (hθ1 : 2 * θ ≤ intervalMinLen s)
    (hθ2 : ∀ S : Finset (Fin m), S.card = m - 2 → θ * ∑ i ∈ S, (s i)⁻¹ ≤ 1)
    (b : Fin d' → Bool) (hcross : 0 ≤ intervalGap L s (cornerVec b)) :
    ∃ w : (Fin d' → ℝ) × ℝ,
      ServesIntervalReqs L b
        (Finset.univ.filter fun i => intervalLowerSlack L i (cornerVec b) < θ + intervalGap L s (cornerVec b) / 2)
        (Finset.univ.filter fun j => intervalUpperSlack L s j (cornerVec b) < θ + intervalGap L s (cornerVec b) / 2)
        w := by
  classical
  let x := cornerVec b
  let A := miA L x
  let B := miB L s x
  let T := (A + B) / 2
  let I := Finset.univ.filter fun i => A - L i x < θ + (A - B) / 2
  let J := Finset.univ.filter fun j => L j x + s j - B < θ + (A - B) / 2
  change ∃ w, ServesIntervalReqs L b I J w
  change 0 ≤ A - B at hcross
  have hs (i : Fin m) : 2 * θ ≤ s i := hθ1.trans (mi_min_le s i)
  have hI (i : Fin m) (hi : i ∈ I) : T - L i x < θ := by
    have hh := (Finset.mem_filter.mp hi).2
    dsimp [T]
    linarith
  have hJ (i : Fin m) (hi : i ∈ J) : L i x + s i - T < θ := by
    have hh := (Finset.mem_filter.mp hi).2
    dsimp [T]
    linarith
  have hdis : ∀ i ∈ I, i ∉ J := by
    intro i hi hj
    linarith [hI i hi, hJ i hj, hs i]
  let a : Fin m → ℝ := fun i =>
    if i ∈ I then max 0 (T - L i x) / s i
    else if i ∈ J then max 0 (L i x + s i - T) / s i else 0
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    unfold a
    split_ifs <;> first
      | exact le_rfl
      | exact div_nonneg (le_max_left _ _) (hNorm.1 i).le
  have halt (i : Fin m) : a i < θ * (s i)⁻¹ := by
    rw [← div_eq_mul_inv]
    by_cases hi : i ∈ I
    · simp only [a, if_pos hi]
      exact div_lt_div_of_pos_right (max_lt hθ (hI i hi)) (hNorm.1 i)
    · by_cases hj : i ∈ J
      · simp only [a, if_neg hi, if_pos hj]
        exact div_lt_div_of_pos_right (max_lt hθ (hJ i hj)) (hNorm.1 i)
      · simp only [a, if_neg hi, if_neg hj]
        exact div_pos hθ (hNorm.1 i)
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩⟩ := mi_extrema L s x
  change L r x = A at hr
  change L l x + s l = B at hl
  have hrl : r ≠ l := by
    intro he
    subst l
    linarith [hNorm.1 r]
  have hrI : r ∈ I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hlJ : l ∈ J :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hlI : l ∉ I := fun h => hdis l h hlJ
  have har : a r = 0 := by
    have hn : T - L r x ≤ 0 := by dsimp [T]; linarith
    simp [a, hrI, max_eq_left hn]
  have hal : a l = 0 := by
    have hn : L l x + s l - T ≤ 0 := by dsimp [T]; linarith
    simp [a, hlI, hlJ, max_eq_left hn]
  let S := (Finset.univ.erase r).erase l
  have hlmem : l ∈ Finset.univ.erase r :=
    Finset.mem_erase.mpr ⟨hrl.symm, Finset.mem_univ _⟩
  have hScard : S.card = m - 2 := by
    unfold S
    rw [Finset.card_erase_of_mem hlmem,
      Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have heq : ∑ i ∈ S, a i = ∑ i, a i := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    by_cases hir : i = r
    · exact hir.symm ▸ har
    by_cases hil : i = l
    · exact hil.symm ▸ hal
    exact (hi (Finset.mem_erase.mpr ⟨hil,
      Finset.mem_erase.mpr ⟨hir, Finset.mem_univ _⟩⟩)).elim
  have hsum : ∑ i, a i < 1 := by
    rw [← heq]
    calc
      _ < ∑ i ∈ S, θ * (s i)⁻¹ :=
        Finset.sum_lt_sum_of_nonempty hSne (fun i _ => halt i)
      _ = θ * ∑ i ∈ S, (s i)⁻¹ := (Finset.mul_sum ..).symm
      _ ≤ 1 := hθ2 S hScard
  apply mi_weight_direction L s hNorm b I J T a ha hsum hdis
  · intro i hi
    change T - L i x ≤ a i * s i
    simp only [a, if_pos hi, div_mul_cancel₀ _ (hNorm.1 i).ne']
    exact le_max_right _ _
  · intro i hi
    have hni : i ∉ I := fun h => hdis i h hi
    change L i x + s i - T ≤ a i * s i
    simp only [a, if_neg hni, if_pos hi, div_mul_cancel₀ _ (hNorm.1 i).ne']
    exact le_max_right _ _

private lemma mi_fiber {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (b : Fin d → Bool) (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (hgap : intervalGap L s q < intervalGap L s (cornerVec b)) :
    ∃ w : (Fin d → ℝ) × ℝ, ∀ t : ℝ, (cornerVec b, t) ∈ movingIntervalsBody L s →
      IlluminatesBy (movingIntervalsBody L s) w (cornerVec b, t) := by
  classical
  let x := cornerVec b
  let I := Finset.univ.filter fun i => L i x = miA L x
  let J := Finset.univ.filter fun i => L i x + s i = miB L s x
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩⟩ := mi_extrema L s x
  have hI : I.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  have hJ : J.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩⟩
  change miA L q - miB L s q < miA L x - miB L s x at hgap
  obtain ⟨w, hw⟩ := mi_pair_direction L b I J hI hJ q hq (by
    intro i hi j hj
    have hi' : L i x = miA L x := (Finset.mem_filter.mp hi).2
    have hj' : L j x + s j = miB L s x := (Finset.mem_filter.mp hj).2
    change L i q - L i x < L j q - L j x
    linarith [mi_le_A L q i, mi_B_le L s q j])
  refine ⟨w, ?_⟩
  intro t ht
  refine movingIntervals_illuminatesBy_of_reqs L s hNorm _ ht b ?_ w ?_
  · intro k
    cases hk : b k <;> simp [cornerVec, hk]
  · refine ⟨hw.1, ?_, ?_⟩
    · intro i hi
      have he : t = L i x := (Finset.mem_filter.mp hi).2
      have hA : miA L x ≤ t := mi_A_le L x t (fun k => (ht.2 k).1)
      exact hw.2.1 i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_antisymm (mi_le_A L x i) (by linarith)⟩)
    · intro j hj
      have he : t = L j x + s j := (Finset.mem_filter.mp hj).2
      have hB : t ≤ miB L s x := mi_le_B L s x t (fun k => (ht.2 k).2)
      exact hw.2.2 j (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_antisymm (by linarith) (mi_B_le L s x j)⟩)

private lemma mi_gap_corner {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (x : Fin d → ℝ) (hx : x ∈ unitCube d) :
    ∃ b : Fin d → Bool, intervalGap L s x ≤ intervalGap L s (cornerVec b) := by
  classical
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩⟩ := mi_extrema L s x
  let f := (L r).linear - (L l).linear
  let a := fun j : Fin d => f (Pi.single j (1 : ℝ))
  let b := fun j : Fin d => decide (0 ≤ a j)
  have hexpand (y : Fin d → ℝ) : f y = ∑ j, y j * a j := by
    have hy : y = ∑ j, y j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      f y = f (∑ j, y j • Pi.single j (1 : ℝ)) := congrArg f hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, a]
  have hle : f x ≤ f (cornerVec b) := by
    rw [hexpand, hexpand]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : 0 ≤ a j
    · simp [cornerVec, b, hj]
      exact mul_le_of_le_one_left hj (hx j).2
    · simp [cornerVec, b, hj]
      exact mul_nonpos_of_nonneg_of_nonpos (hx j).1 (le_of_not_ge hj)
  have hdiff : 0 ≤ f (cornerVec b - x) := by
    rw [map_sub]
    exact sub_nonneg.mpr hle
  change 0 ≤ (L r).linear (cornerVec b - x) - (L l).linear (cornerVec b - x) at hdiff
  rw [mi_sub, mi_sub] at hdiff
  refine ⟨b, ?_⟩
  change miA L x - miB L s x ≤ miA L (cornerVec b) - miB L s (cornerVec b)
  linarith [mi_le_A L (cornerVec b) r, mi_B_le L s (cornerVec b) l]

private lemma mi_dim {d m : ℕ}
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) :
    affineDim (movingIntervalsBody L s) = d + 1 := by
  unfold affineDim
  rw [mi_span hNorm.2.1]
  simp [Module.finrank_prod]

private lemma mi_box {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (r l : Fin m) (a : ℝ) (ha : 0 < a)
    (hA : ∀ x ∈ unitCube d, miA L x = L r x)
    (hB : ∀ x ∈ unitCube d, miB L s x = L r x + a) :
    IsParallelotope (movingIntervalsBody L s) := by
  let P : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun z j => z j.succ
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let e : (Fin (d + 1) → ℝ) →ᵃ[ℝ] ((Fin d → ℝ) × ℝ) :=
    { toFun := fun z => (P z, L r (P z) + a * z 0)
      linear := P.prod (((L r).linear.comp P) +
        a • (LinearMap.proj (0 : Fin (d + 1)) :
          (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ))
      map_vadd' := by
        intro z u
        apply Prod.ext
        · change P (u + z) = P u + P z
          exact map_add P u z
        · change L r (P (u + z)) + a * (u 0 + z 0) =
            ((L r).linear (P u) + a * u 0) + (L r (P z) + a * z 0)
          rw [map_add P, add_comm (P u) (P z), mi_add]
          ring }
  have he (z : Fin (d + 1) → ℝ) : e z = (P z, L r (P z) + a * z 0) := rfl
  unfold IsParallelotope
  rw [mi_dim L s hNorm]
  refine ⟨e, ?_, ?_⟩
  · intro z y h
    rw [he, he] at h
    have hp : P z = P y := congrArg Prod.fst h
    have ht : L r (P z) + a * z 0 = L r (P y) + a * y 0 := congrArg Prod.snd h
    rw [hp] at ht
    have h0 : z 0 = y 0 := mul_left_cancel₀ ha.ne' (add_left_cancel ht)
    funext j
    refine Fin.cases h0 (fun k => ?_) j
    exact congrFun hp k
  · ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [he]
      have hx : P z ∈ unitCube d := fun j => hz j.succ
      refine ⟨hx, fun i => ?_⟩
      have hi := mi_le_A L (P z) i
      have hj := mi_B_le L s (P z) i
      rw [hA _ hx] at hi
      rw [hB _ hx] at hj
      change L i (P z) ≤ L r (P z) + a * z 0 ∧
        L r (P z) + a * z 0 ≤ L i (P z) + s i
      constructor
      · linarith [mul_nonneg ha.le (hz 0).1]
      · linarith [mul_le_of_le_one_right ha.le (hz 0).2]
    · intro hp
      have hlo := mi_A_le L p.1 p.2 (fun i => (hp.2 i).1)
      have hhi := mi_le_B L s p.1 p.2 (fun i => (hp.2 i).2)
      rw [hA _ hp.1] at hlo
      rw [hB _ hp.1] at hhi
      let t := (p.2 - L r p.1) / a
      let z : Fin (d + 1) → ℝ := Fin.cons t p.1
      have hz : P z = p.1 := by
        funext j
        change z j.succ = p.1 j
        simp [z]
      have hz0 : z 0 = t := by simp [z]
      refine ⟨z, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · rw [hz0]
          exact ⟨div_nonneg (sub_nonneg.mpr hlo) ha.le,
            (div_le_one ha).mpr (by linarith)⟩
        · change z k.succ ∈ Set.Icc (0 : ℝ) 1
          rw [show z k.succ = p.1 k from congrFun hz k]
          exact hp.1 k
      · rw [he, hz, hz0]
        apply Prod.ext
        · rfl
        · change L r p.1 + a * t = p.2
          unfold t
          field_simp
          <;> ring

private lemma mi_constant_box {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hall : ∀ b : Fin d → Bool, intervalGap L s (cornerVec b) < 0)
    (hmax : ∀ b : Fin d → Bool, intervalGap L s (cornerVec b) ≤
      intervalGap L s (fun _ => 1 / 2)) :
    IsParallelotope (movingIntervalsBody L s) := by
  let c : Fin d → ℝ := fun _ => 1 / 2
  have hc : c ∈ unitCube d := fun _ => by
    change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    constructor <;> norm_num
  let g := intervalGap L s c
  have hg : g < 0 := by
    obtain ⟨b, hb⟩ := mi_gap_corner L s c hc
    exact hb.trans_lt (hall b)
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩⟩ := mi_extrema L s c
  have hbound (x : Fin d → ℝ) (hx : x ∈ unitCube d) :
      miA L x - miB L s x ≤ g := by
    obtain ⟨b, hb⟩ := mi_gap_corner L s x hx
    exact hb.trans (hmax b)
  have hpair (x : Fin d → ℝ) (hx : x ∈ unitCube d) :
      L r x - (L l x + s l) ≤ g := by
    linarith [hbound x hx, mi_le_A L x r, mi_B_le L s x l]
  have hconst (x : Fin d → ℝ) (hx : x ∈ unitCube d) :
      L r x - (L l x + s l) = g := by
    let y : Fin d → ℝ := fun j => 1 - x j
    have hy : y ∈ unitCube d := by
      intro j
      change 0 ≤ 1 - x j ∧ 1 - x j ≤ 1
      constructor <;> linarith [(hx j).1, (hx j).2]
    have hxy : x - c = c - y := by
      funext j
      simp only [Pi.sub_apply, c, y]
      ring
    have hmid (i : Fin m) : L i x - L i c = L i c - L i y := by
      rw [← mi_sub, ← mi_sub, hxy]
    have hgc : g = miA L c - miB L s c := rfl
    exact le_antisymm (hpair x hx) (by
      linarith [hpair y hy, hmid r, hmid l])
  apply mi_box L s hNorm r l (-g) (neg_pos.mpr hg)
  · intro x hx
    exact le_antisymm
      (by linarith [hbound x hx, hconst x hx, mi_B_le L s x l])
      (mi_le_A L x r)
  · intro x hx
    apply le_antisymm
    · linarith [mi_B_le L s x l, hconst x hx]
    · linarith [hbound x hx, mi_le_A L x r]

private lemma mi_saved_cover {d m : ℕ} [NeZero m]
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hall : ∀ b : Fin d → Bool, intervalGap L s (cornerVec b) < 0)
    (b : Fin d → Bool) (w : (Fin d → ℝ) × ℝ)
    (hw : ∀ t : ℝ, (cornerVec b, t) ∈ movingIntervalsBody L s →
      IlluminatesBy (movingIntervalsBody L s) w (cornerVec b, t)) :
    illuminationNumber (movingIntervalsBody L s) < 2 ^ (d + 1) := by
  classical
  let high := fun v : Fin d → Bool =>
    Finset.univ.sup' ⟨(0 : Fin m), Finset.mem_univ _⟩
      (fun i => (L i).linear (miInward v)) + 1
  let low := fun v : Fin d → Bool =>
    Finset.univ.inf' ⟨(0 : Fin m), Finset.mem_univ _⟩
      (fun i => (L i).linear (miInward v)) - 1
  let D : ((Fin d → Bool) × Bool) → ((Fin d → ℝ) × ℝ) := fun z =>
    if z.1 = b then w else (miInward z.1, if z.2 then high z.1 else low z.1)
  let V := Finset.univ.image D
  have hcard : V.card < 2 ^ (d + 1) := by
    have hle : V.card ≤ (Finset.univ : Finset ((Fin d → Bool) × Bool)).card :=
      Finset.card_image_le
    have hne : V.card ≠ (Finset.univ : Finset ((Fin d → Bool) × Bool)).card := by
      intro he
      have hinj : Set.InjOn D (↑(Finset.univ : Finset ((Fin d → Bool) × Bool))) :=
        Finset.card_image_iff.mp he
      have hbad := hinj (Finset.mem_univ (b, true)) (Finset.mem_univ (b, false))
        (by simp [D])
      simp at hbad
    have hlt := lt_of_le_of_ne hle hne
    simpa [Fintype.card_fun, pow_succ] using hlt
  have hV : Illuminates (movingIntervalsBody L s) (V : Set ((Fin d → ℝ) × ℝ)) := by
    intro p hp
    rw [intrinsicFrontier_eq_sdiff (mi_closed L s)] at hp
    have hpK : p ∈ movingIntervalsBody L s := hp.1
    let v : Fin d → Bool := fun j =>
      if b j then decide (p.1 j = 1) else decide (p.1 j ≠ 0)
    have hv : ∀ j, (p.1 j = 0 → v j = false) ∧ (p.1 j = 1 → v j = true) := by
      intro j
      cases hj : b j <;> constructor <;> intro he <;> simp [v, hj, he]
    have hmem (e : Bool) : D (v, e) ∈ V :=
      Finset.mem_image.mpr ⟨(v, e), Finset.mem_univ _, rfl⟩
    by_cases he : v = b
    · have hbase : p.1 = cornerVec b := by
        funext j
        have hj := congrFun he j
        cases hb : b j
        · simp [v, hb] at hj
          simpa [cornerVec, hb] using hj
        · simp [v, hb] at hj
          simpa [cornerVec, hb] using hj
      have hp' : (cornerVec b, p.2) ∈ movingIntervalsBody L s := by
        rw [← hbase]
        exact hpK
      refine ⟨w, ?_, ?_⟩
      · simpa [D, he] using hmem true
      · have h := hw p.2 hp'
        rw [← hbase] at h
        exact h
    · have hopen : miA L p.1 - miB L s p.1 < 0 := by
        obtain ⟨c, hc⟩ := mi_gap_corner L s p.1 hpK.1
        exact hc.trans_lt (hall c)
      by_cases hlo : ∃ i, p.2 = L i p.1
      · obtain ⟨i, hi⟩ := hlo
        refine ⟨D (v, true), hmem true, ?_⟩
        apply movingIntervals_illuminatesBy_of_reqs L s hNorm p hpK v hv
        simp only [D, if_neg he, ↓reduceIte]
        refine ⟨mi_inward v, ?_, ?_⟩
        · intro k _
          have hle := Finset.le_sup'
            (fun n => (L n).linear (miInward v)) (Finset.mem_univ k)
          unfold high
          linarith
        · intro k hk
          have hk' : p.2 = L k p.1 + s k := (Finset.mem_filter.mp hk).2
          exfalso
          linarith [mi_le_A L p.1 i, mi_B_le L s p.1 k]
      · refine ⟨D (v, false), hmem false, ?_⟩
        apply movingIntervals_illuminatesBy_of_reqs L s hNorm p hpK v hv
        simp only [D, if_neg he, Bool.false_eq_true, ↓reduceIte]
        refine ⟨mi_inward v, ?_, ?_⟩
        · intro k hk
          exact (hlo ⟨k, (Finset.mem_filter.mp hk).2⟩).elim
        · intro k _
          have hle := Finset.inf'_le
            (fun n => (L n).linear (miInward v)) (Finset.mem_univ k)
          unfold low
          linarith
  have hVne : V.Nonempty :=
    ⟨D (b, true), Finset.mem_image.mpr ⟨(b, true), Finset.mem_univ _, rfl⟩⟩
  exact (illuminationNumber_le_of_illuminates_body hV hVne).trans_lt hcard

/-- **Lemma 14.2 (`\label{Z:open}`):**
(1) At any open corner `b` (`g(b) < 0`) with `g(b) > min_{v} g(v)`, a single direction serves the
entire fiber over `b` (all tight lower and upper requests simultaneously).
(2) If all corners are open (`posCount = 0 ∧ flatCount = 0`), then `I(K) ≤ 2^(d'+1)` with equality
iff `IsParallelotope K`. -/
theorem lemma_Z_open {d' m : ℕ} (hm : 1 ≤ m) [NeZero m]
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) :
    (∀ b : Fin d' → Bool, intervalGap L s (cornerVec b) < 0 →
      (∃ b' : Fin d' → Bool, intervalGap L s (cornerVec b') < intervalGap L s (cornerVec b)) →
      ∃ w : (Fin d' → ℝ) × ℝ, ∀ t : ℝ, (cornerVec b, t) ∈ movingIntervalsBody L s →
        IlluminatesBy (movingIntervalsBody L s) w (cornerVec b, t)) ∧
    ((∀ b : Fin d' → Bool, intervalGap L s (cornerVec b) < 0) →
      illuminationNumber (movingIntervalsBody L s) ≤ 2 ^ (d' + 1) ∧
      (illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) ↔
        IsParallelotope (movingIntervalsBody L s))) := by
  constructor
  · rintro b _ ⟨b', hb'⟩
    exact mi_fiber L s hNorm b (cornerVec b') (cornerVec_mem_unitCube b') hb'
  · intro hall
    have hpar : IsParallelotope (movingIntervalsBody L s) →
        illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) := by
      intro h
      rw [illuminationNumber_of_isParallelotope h, mi_dim L s hNorm]
    let c : Fin d' → ℝ := fun _ => 1 / 2
    by_cases h : ∃ b : Fin d' → Bool,
        intervalGap L s c < intervalGap L s (cornerVec b)
    · obtain ⟨b, hb⟩ := h
      have hc : c ∈ unitCube d' := fun _ => by
        change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
        constructor <;> norm_num
      obtain ⟨w, hw⟩ := mi_fiber L s hNorm b c hc hb
      have hlt := mi_saved_cover L s hNorm hall b w hw
      exact ⟨hlt.le, ⟨fun he => (hlt.ne he).elim, hpar⟩⟩
    · have hmax : ∀ b : Fin d' → Bool,
          intervalGap L s (cornerVec b) ≤ intervalGap L s c := by
        intro b
        exact le_of_not_gt fun hb => h ⟨b, hb⟩
      have hp := mi_constant_box L s hNorm hall hmax
      exact ⟨(hpar hp).le, ⟨fun _ => hp, hpar⟩⟩

private lemma mi_rigid {d m : ℕ}
    (L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (p : (Fin d → ℝ) × ℝ) (hp : IsVertex (movingIntervalsBody L s) p)
    (u : Fin d → ℝ) (v : ℝ)
    (hu : ∀ j, ¬ (0 < p.1 j ∧ p.1 j < 1) → u j = 0)
    (hv : ∀ i, p.2 = L i p.1 ∨ p.2 = L i p.1 + s i → (L i).linear u = v) :
    u = 0 ∧ v = 0 := by
  have hpK : p ∈ movingIntervalsBody L s := hp.1
  have hx : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ j, 0 ≤ p.1 j + t * u j ∧ p.1 j + t * u j ≤ 1 := by
    apply Filter.eventually_all.mpr
    intro j
    have h₁ := mi_step_le 0 (p.1 j) 0 (u j) (hpK.1 j).1 (by
      intro he
      exact (hu j (by intro h; linarith [h.1])).symm)
    have h₂ := mi_step_le (p.1 j) 1 (u j) 0 (hpK.1 j).2 (by
      intro he
      exact hu j (by intro h; linarith [h.2]))
    simpa only [mul_zero, add_zero] using h₁.and h₂
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ i, L i p.1 + t * (L i).linear u ≤ p.2 + t * v ∧
        p.2 + t * v ≤ L i p.1 + s i + t * (L i).linear u := by
    apply Filter.eventually_all.mpr
    intro i
    exact (mi_step_le _ _ _ _ (hpK.2 i).1
      (fun he => hv i (Or.inl he.symm))).and
      (mi_step_le _ _ _ _ (hpK.2 i).2 (fun he => (hv i (Or.inr he)).symm))
  let w := (u, v)
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ movingIntervalsBody L s := by
    filter_upwards [hx, ht] with t hxt htt
    refine ⟨hxt, fun i => ?_⟩
    change L i (p.1 + t • u) ≤ p.2 + t * v ∧
      p.2 + t * v ≤ L i (p.1 + t • u) + s i
    rw [mi_add, map_smul, smul_eq_mul]
    exact ⟨(htt i).1, by linarith [(htt i).2]⟩
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), p + (-t) • w ∈ movingIntervalsBody L s := by
    have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ))
    exact hn.eventually hm
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      p + t • w ∈ movingIntervalsBody L s ∧
      p + (-t) • w ∈ movingIntervalsBody L s :=
    eventually_nhdsWithin_of_eventually_nhds (hm.and hneg)
  obtain ⟨t, ⟨ht₁, ht₂⟩, htpos⟩ := (hh.and self_mem_nhdsWithin).exists
  have ht' : 0 < t := htpos
  have hseg : p ∈ openSegment ℝ (p + t • w) (p + (-t) • w) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have he := hp.2 ht₁ ht₂ hseg
  have he' : p + t • w = p := by
    first
    | exact he
    | exact he.symm
    | exact he.1
    | exact he.1.symm
  have hw : t • w = 0 := by
    exact add_left_cancel (he'.trans (add_zero p).symm)
  have hw' : w = 0 := (smul_eq_zero.mp hw).resolve_left ht'.ne'
  exact ⟨congrArg Prod.fst hw', congrArg Prod.snd hw'⟩

private def miEmbed {d : ℕ} (F : Finset (Fin d)) :
    (F → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun z := ∑ j : F, z j • Pi.single j.val (1 : ℝ)
  map_add' z y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

private lemma mi_embed_apply {d : ℕ} (F : Finset (Fin d)) (z : F → ℝ) (j : F) :
    miEmbed F z j.val = z j := by
  classical
  change (∑ k : F, z k • Pi.single k.val (1 : ℝ)) j.val = z j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : j.val ≠ k.val := fun h => hkj (Subtype.ext h.symm)
    simp [Pi.single_apply, hne]
  · simp

private lemma mi_embed_off {d : ℕ} (F : Finset (Fin d)) (z : F → ℝ)
    (j : Fin d) (hj : j ∉ F) : miEmbed F z j = 0 := by
  classical
  change (∑ k : F, z k • Pi.single k.val (1 : ℝ)) j = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hne : j ≠ k.val := fun h => hj (h.symm ▸ k.property)
  simp [Pi.single_apply, hne]

private lemma mi_stop {d : ℕ} (x u : Fin d → ℝ) (hx : x ∈ unitCube d)
    (hu : ∀ j, ¬ (0 < x j ∧ x j < 1) → u j = 0) (hne : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • u ∈ unitCube d ∧
      (Finset.univ.filter fun j : Fin d =>
        0 < (x + t • u) j ∧ (x + t • u) j < 1).card <
      (Finset.univ.filter fun j : Fin d => 0 < x j ∧ x j < 1).card := by
  classical
  let S := Finset.univ.filter fun j => u j ≠ 0
  have hS : S.Nonempty := by
    by_contra hempty
    apply hne
    funext j
    by_contra h
    exact hempty ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  let τ := fun j => if 0 < u j then (1 - x j) / u j else x j / (-u j)
  have hfrac (j : Fin d) (hj : j ∈ S) : 0 < x j ∧ x j < 1 := by
    by_contra h
    exact (Finset.mem_filter.mp hj).2 (hu j h)
  have hτ (j : Fin d) (hj : j ∈ S) : 0 < τ j := by
    have hn := (Finset.mem_filter.mp hj).2
    have hf := hfrac j hj
    unfold τ
    split_ifs with h
    · exact div_pos (by linarith [hf.2]) h
    · exact div_pos hf.1 (by linarith [lt_of_le_of_ne (le_of_not_gt h) hn])
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S τ hS
  let t := τ k
  have ht : 0 < t := hτ k hk
  have hmem : x + t • u ∈ unitCube d := by
    intro j
    change 0 ≤ x j + t * u j ∧ x j + t * u j ≤ 1
    by_cases hj : u j = 0
    · simpa [hj] using hx j
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have htj : t ≤ τ j := hmin j hjS
    by_cases hp : 0 < u j
    · rw [show τ j = (1 - x j) / u j from if_pos hp] at htj
      have hb := (le_div_iff₀ hp).mp htj
      exact ⟨add_nonneg (hx j).1 (mul_nonneg ht.le hp.le), by linarith⟩
    · have hn : u j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hj
      rw [show τ j = x j / (-u j) from if_neg hp] at htj
      have hb := (le_div_iff₀ (neg_pos.mpr hn)).mp htj
      constructor
      · linarith
      · linarith [(hx j).2, mul_nonpos_of_nonneg_of_nonpos ht.le hn.le]
  have hkbound : (x + t • u) k = 0 ∨ (x + t • u) k = 1 := by
    change x k + t * u k = 0 ∨ x k + t * u k = 1
    have hn := (Finset.mem_filter.mp hk).2
    unfold t τ
    split_ifs with hp
    · right
      rw [div_mul_cancel₀ _ hn]
      ring
    · left
      field_simp
      <;> ring
  refine ⟨t, ht, hmem, Finset.card_lt_card ?_⟩
  constructor
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra h
    have hj' := (Finset.mem_filter.mp hj).2
    simp [hu j h] at hj'
    exact h hj'
  · intro hsub
    have hh := (Finset.mem_filter.mp
      (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hfrac k hk⟩))).2
    rcases hkbound with he | he <;> linarith [hh.1, hh.2]

private lemma mi_surjective_of_dimension {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (hinj : Function.Injective f)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    Function.Surjective f := by
  let e := LinearEquiv.ofFinrankEq (R := ℝ) E F hd
  have hi : Function.Injective (e.symm.toLinearMap.comp f) :=
    e.symm.injective.comp hinj
  have hs : Function.Surjective (e.symm.toLinearMap.comp f) :=
    LinearMap.injective_iff_surjective.mp hi
  intro y
  obtain ⟨x, hx⟩ := hs (e.symm y)
  exact ⟨x, e.symm.injective hx⟩

/-- **Lemma 14.3 (`\label{Z:move}`):** For any vertex `p = (x, t)` of `movingIntervalsBody L s`,
letting `F` be the fractional base coordinates of `x`, `I` the tight lowers, and `J` the tight
uppers: `IntervalColsIndep L F`, `F.card ≤ m - 1`, `I.card + J.card ≥ F.card + 1`, and if both
`I` and `J` are nonempty there is a base point `q ∈ [0, 1]^{d'}` agreeing with `x` off `F`, with
at most `m - 2` fractional coordinates, such that `L_i(q) = A(q)` for `i ∈ I`, `U_j(q) = B(q)`
for `j ∈ J`, and `g(q) ≥ 0`. -/
theorem lemma_Z_move {d' m : ℕ} (hm : 2 ≤ m) [NeZero m]
    (L : Fin m → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin m → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (p : (Fin d' → ℝ) × ℝ) (hp : IsVertex (movingIntervalsBody L s) p) :
    let F := Finset.univ.filter fun j : Fin d' => 0 < p.1 j ∧ p.1 j < 1
    let I := Finset.univ.filter fun i : Fin m => p.2 = L i p.1
    let J := Finset.univ.filter fun j : Fin m => p.2 = L j p.1 + s j
    IntervalColsIndep L F ∧ F.card ≤ m - 1 ∧ F.card + 1 ≤ I.card + J.card ∧
      (I.Nonempty → J.Nonempty →
        ∃ q ∈ unitCube d',
          (∀ j : Fin d', j ∉ F → q j = p.1 j) ∧
          (Finset.univ.filter fun j : Fin d' => 0 < q j ∧ q j < 1).card ≤ m - 2 ∧
          (∀ i ∈ I, intervalLowerSlack L i q = 0) ∧
          (∀ j ∈ J, intervalUpperSlack L s j q = 0) ∧
          0 ≤ intervalGap L s q) := by
  classical
  intro F I J
  have hpK : p ∈ movingIntervalsBody L s := hp.1
  let R := I ∪ J
  have hI (i : Fin m) : i ∈ I ↔ p.2 = L i p.1 := by simp [I]
  have hJ (i : Fin m) : i ∈ J ↔ p.2 = L i p.1 + s i := by simp [J]
  have hdis : Disjoint I J := by
    rw [Finset.disjoint_left]
    intro i hi hj
    linarith [(hI i).mp hi, (hJ i).mp hj, hNorm.1 i]
  have hR : R.card = I.card + J.card := Finset.card_union_of_disjoint hdis
  have hRm : R.card ≤ m := by
    simpa using Finset.card_le_univ R
  have hfree (z : F → ℝ) (j : Fin d') (hj : ¬ (0 < p.1 j ∧ p.1 j < 1)) :
      miEmbed F z j = 0 :=
    mi_embed_off F z j (by simp [F, hj])
  let M : ((F → ℝ) × ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun z i => (L i.val).linear (miEmbed F z.1) - z.2
      map_add' := by
        intro z y
        funext i
        simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply]
        ring
      map_smul' := by
        intro a z
        funext i
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hinj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have hvel : ∀ i, p.2 = L i p.1 ∨ p.2 = L i p.1 + s i →
        (L i).linear (miEmbed F z.1) = z.2 := by
      intro i hi
      have hiR : i ∈ R := Finset.mem_union.mpr
        (hi.imp (hI i).mpr (hJ i).mpr)
      have hh := congrFun hz (⟨i, hiR⟩ : R)
      change (L i).linear (miEmbed F z.1) - z.2 = 0 at hh
      exact sub_eq_zero.mp hh
    obtain ⟨hz₁, hz₂⟩ :=
      mi_rigid L s p hp (miEmbed F z.1) z.2 (hfree z.1) hvel
    apply Prod.ext
    · funext j
      have hh := congrFun hz₁ j.val
      rw [mi_embed_apply] at hh
      exact hh
    · exact hz₂
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  have hcard : F.card + 1 ≤ R.card := by
    simpa [Module.finrank_prod] using hdim
  have hfm : F.card ≤ m - 1 := by omega
  have hind : IntervalColsIndep L F := by
    unfold IntervalColsIndep
    rw [Fintype.linearIndependent_iff]
    intro z hz j
    let u := miEmbed F z
    have hlin (i : Fin m) : (L i).linear u = ∑ k : F, z k * intervalSlope L i k.val := by
      simp only [u, miEmbed, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        map_smul, smul_eq_mul, intervalSlope]
    have hall (i : Fin m) : (L i).linear u = (L 0).linear u := by
      have hh := congrFun hz i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        mul_sub, Finset.sum_sub_distrib] at hh
      rw [hlin, hlin]
      exact sub_eq_zero.mp hh
    have hu := (mi_rigid L s p hp u ((L 0).linear u) (hfree z)
      (fun i _ => hall i)).1
    have hj := congrFun hu j.val
    change miEmbed F z j.val = 0 at hj
    rw [mi_embed_apply] at hj
    exact hj
  refine ⟨hind, hfm, by omega, ?_⟩
  intro hIn hJn
  obtain ⟨r, hr⟩ := hIn
  obtain ⟨l, hl⟩ := hJn
  by_cases hf : F.card ≤ m - 2
  · have hA : miA L p.1 = p.2 :=
      le_antisymm (mi_A_le L p.1 p.2 (fun i => (hpK.2 i).1))
        (by linarith [mi_le_A L p.1 r, (hI r).mp hr])
    have hB : miB L s p.1 = p.2 :=
      le_antisymm (by linarith [mi_B_le L s p.1 l, (hJ l).mp hl])
        (mi_le_B L s p.1 p.2 (fun i => (hpK.2 i).2))
    refine ⟨p.1, hpK.1, fun _ _ => rfl, hf, ?_, ?_, ?_⟩
    · intro i hi
      change miA L p.1 - L i p.1 = 0
      linarith [(hI i).mp hi]
    · intro j hj
      change L j p.1 + s j - miB L s p.1 = 0
      linarith [(hJ j).mp hj]
    · change 0 ≤ miA L p.1 - miB L s p.1
      linarith
  · have hfull : R.card = m := by omega
    have hRuniv : R = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ R)
      simpa using hfull.ge
    have hdim' : Module.finrank ℝ ((F → ℝ) × ℝ) = Module.finrank ℝ (R → ℝ) := by
      simp [Module.finrank_prod]
      omega
    have hsur := mi_surjective_of_dimension M hinj hdim'
    obtain ⟨z, hz⟩ := hsur (fun i : R => if i.val ∈ I then 1 else 0)
    let u := miEmbed F z.1
    have hvel (i : Fin m) :
        (L i).linear u - z.2 = if i ∈ I then 1 else 0 := by
      have hi : i ∈ R := by rw [hRuniv]; exact Finset.mem_univ _
      exact congrFun hz (⟨i, hi⟩ : R)
    have hvI (i : Fin m) (hi : i ∈ I) : (L i).linear u = z.2 + 1 := by
      have hh := hvel i
      rw [if_pos hi] at hh
      linarith
    have hvJ (i : Fin m) (hi : i ∈ J) : (L i).linear u = z.2 := by
      have hn : i ∉ I := fun h => Finset.disjoint_left.mp hdis h hi
      have hh := hvel i
      rw [if_neg hn] at hh
      exact sub_eq_zero.mp hh
    have hune : u ≠ 0 := by
      intro he
      have h₁ := hvI r hr
      have h₂ := hvJ l hl
      rw [he, map_zero] at h₁ h₂
      linarith
    obtain ⟨t, ht, hq, hqcard⟩ :=
      mi_stop p.1 u hpK.1 (hfree z.1) hune
    let q := p.1 + t • u
    let T := p.2 + t * z.2
    have hlow (i : Fin m) (hi : i ∈ I) : L i q = T + t := by
      unfold q T
      rw [mi_add, map_smul, smul_eq_mul, hvI i hi, (hI i).mp hi]
      ring
    have hupp (i : Fin m) (hi : i ∈ J) : L i q + s i = T := by
      unfold q T
      rw [mi_add, map_smul, smul_eq_mul, hvJ i hi, (hJ i).mp hi]
      ring
    have hall (i : Fin m) : i ∈ I ∨ i ∈ J := by
      apply Finset.mem_union.mp
      change i ∈ R
      rw [hRuniv]
      exact Finset.mem_univ _
    have hA : miA L q = T + t := by
      apply le_antisymm
      · apply mi_A_le
        intro i
        rcases hall i with hi | hi
        · exact (hlow i hi).le
        · linarith [hupp i hi, hNorm.1 i]
      · linarith [mi_le_A L q r, hlow r hr]
    have hB : miB L s q = T := by
      apply le_antisymm
      · linarith [mi_B_le L s q l, hupp l hl]
      · apply mi_le_B
        intro i
        rcases hall i with hi | hi
        · linarith [hlow i hi, hNorm.1 i]
        · exact (hupp i hi).ge
    refine ⟨q, hq, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have huj : u j = 0 := mi_embed_off F z.1 j hj
      simp [q, huj]
    · change (Finset.univ.filter fun j : Fin d' => 0 < q j ∧ q j < 1).card <
        F.card at hqcard
      omega
    · intro i hi
      change miA L q - L i q = 0
      linarith [hlow i hi]
    · intro i hi
      change L i q + s i - miB L s q = 0
      linarith [hupp i hi]
    · change 0 ≤ miA L q - miB L s q
      linarith

private lemma mi_compat_plus {d : ℕ}
    (L : Fin 4 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hs : ∀ i, 1 ≤ s i)
    (b : Fin d → Bool) (l : Fin 4) (I : Finset (Fin 4)) (hI : I.Nonempty)
    (h : ∀ i ∈ I, L l (cornerVec b) + s l - L i (cornerVec b) < 1) :
    ∃ w, ServesIntervalReqs L b I {l} w := by
  obtain ⟨p, hp, he⟩ := (hNorm.2.2.2 l).1
  apply mi_pair_direction L b I {l} hI (Finset.singleton_nonempty _) p.1 hp.1
  intro i hi j hj
  rw [Finset.mem_singleton.mp hj]
  linarith [h i hi, (hp.2 i).1, hs l]

private lemma mi_compat_minus {d : ℕ}
    (L : Fin 4 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hs : ∀ i, 1 ≤ s i)
    (b : Fin d → Bool) (r : Fin 4) (J : Finset (Fin 4)) (hJ : J.Nonempty)
    (h : ∀ j ∈ J, L j (cornerVec b) + s j - L r (cornerVec b) < 1) :
    ∃ w, ServesIntervalReqs L b {r} J w := by
  obtain ⟨p, hp, he⟩ := (hNorm.2.2.2 r).2
  apply mi_pair_direction L b {r} J (Finset.singleton_nonempty _) hJ p.1 hp.1
  intro i hi j hj
  rw [Finset.mem_singleton.mp hi]
  linarith [h j hj, (hp.2 j).2, hs r]

private lemma mi_compat_double {d : ℕ}
    (L : Fin 4 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hs : ∀ i, 1 ≤ s i)
    (b : Fin d → Bool) (r l i j : Fin 4)
    (hr : L r (cornerVec b) = miA L (cornerVec b))
    (hl : L l (cornerVec b) + s l = miB L s (cornerVec b))
    (hcross : 0 ≤ intervalGap L s (cornerVec b))
    (hij : L j (cornerVec b) + s j - L i (cornerVec b) < 1) :
    ∃ w, ServesIntervalReqs L b {r, i} {l, j} w := by
  classical
  let x := cornerVec b
  change L r x = miA L x at hr
  change L l x + s l = miB L s x at hl
  change 0 ≤ miA L x - miB L s x at hcross
  change L j x + s j - L i x < 1 at hij
  have hrl : r ≠ l := by
    intro he
    subst l
    linarith [hs r]
  have hir : L i x ≤ L r x := by linarith [mi_le_A L x i]
  have hlj : L l x + s l ≤ L j x + s j := by linarith [mi_B_le L s x j]
  have hne : i ≠ j := by
    intro he
    subst j
    linarith [hs i]
  have hil : i ≠ l := by
    intro he
    subst i
    linarith [hs l]
  have hrj : r ≠ j := by
    intro he
    subst j
    linarith [hs r]
  let T := max (miB L s x) (L i x)
  let α := T - L i x
  let β := max 0 (L j x + s j - T)
  have hT₁ : miB L s x ≤ T := le_max_left _ _
  have hT₂ : L i x ≤ T := le_max_right _ _
  have hT₃ : T ≤ miA L x :=
    max_le (by linarith) (mi_le_A L x i)
  have hα : 0 ≤ α := sub_nonneg.mpr hT₂
  have hβ : 0 ≤ β := le_max_left _ _
  have hαβ : α + β < 1 := by
    unfold α β
    rcases le_total 0 (L j x + s j - T) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      have hT : T ≤ max (L j x + s j) (L i x) :=
        max_le_max (mi_B_le L s x j) le_rfl
      rcases le_total (L j x + s j) (L i x) with h' | h'
      · rw [max_eq_right h'] at hT
        linarith
      · rw [max_eq_left h'] at hT
        linarith
  let a : Fin 4 → ℝ := fun k =>
    (if k = i then α else 0) + (if k = j then β else 0)
  have ha (k : Fin 4) : 0 ≤ a k := by
    unfold a
    split_ifs <;> linarith
  have hsum : ∑ k, a k < 1 := by
    simpa [a, Finset.sum_add_distrib] using hαβ
  have hai : a i = α := by simp [a, hne]
  have haj : a j = β := by simp [a, hne.symm]
  have hmul (k : Fin 4) : a k ≤ a k * s k := by
    exact le_mul_of_one_le_right (ha k) (hs k)
  apply mi_weight_direction L s hNorm b {r, i} {l, j} T a ha hsum
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    rcases hk with rfl | rfl
    · exact fun h => h.elim hrl hrj
    · exact fun h => h.elim hil hne
  · intro k hk
    change T - L k x ≤ a k * s k
    apply le_trans _ (hmul k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with he | he
    · rw [he]
      linarith [ha r]
    · rw [he]
      exact hai.ge
  · intro k hk
    change L k x + s k - T ≤ a k * s k
    apply le_trans _ (hmul k)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with he | he
    · rw [he]
      linarith [ha l]
    · rw [he, haj]
      exact le_max_right _ _

private lemma mi_four_indices :
    ∀ r l : Fin 4, r ≠ l →
      ∃ i j : Fin 4, i ≠ j ∧ i ≠ r ∧ i ≠ l ∧ j ≠ r ∧ j ≠ l ∧
        ∀ k : Fin 4, k = r ∨ k = l ∨ k = i ∨ k = j := by
  decide

private lemma mi_order_indices (f : Fin 4 → ℝ) (r l : Fin 4) (hrl : r ≠ l) :
    ∃ i j : Fin 4, f j ≤ f i ∧
      ∀ k : Fin 4, k = r ∨ k = l ∨ k = i ∨ k = j := by
  obtain ⟨i, j, _, _, _, _, _, h⟩ := mi_four_indices r l hrl
  rcases le_total (f j) (f i) with hji | hij
  · exact ⟨i, j, hji, h⟩
  · refine ⟨j, i, hij, fun k => ?_⟩
    rcases h k with hk | hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inr hk))
    · exact Or.inr (Or.inr (Or.inl hk))

private lemma mi_serves_mono {d m : ℕ}
    {L : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ} {b : Fin d → Bool}
    {I J I' J' : Finset (Fin m)} {w : (Fin d → ℝ) × ℝ}
    (h : ServesIntervalReqs L b I J w) (hi : I' ⊆ I) (hj : J' ⊆ J) :
    ServesIntervalReqs L b I' J' w :=
  ⟨h.1, fun i hmem => h.2.1 i (hi hmem), fun j hmem => h.2.2 j (hj hmem)⟩

/-- **Lemma 14.4 (`\label{AA:compat}`):** For `m = 4` with `intervalMinLen s = 1`, at any crossed
corner `b` (`g(b) ≥ 0`), there exist at most `3` directions (strictly inward at `b`) such that
every nonempty compatible pair `(I, J)` (`∀ i ∈ I, ∀ j ∈ J, L j b + s j - L i b < 1`) is served
by one of them. -/
theorem lemma_AA_compat {d' : ℕ}
    (L : Fin 4 → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (b : Fin d' → Bool) (hcross : 0 ≤ intervalGap L s (cornerVec b)) :
    ∃ W : Finset ((Fin d' → ℝ) × ℝ), W.card ≤ 3 ∧
      ∀ I J : Finset (Fin 4), I.Nonempty → J.Nonempty →
        (∀ i ∈ I, ∀ j ∈ J, L j (cornerVec b) + s j - L i (cornerVec b) < 1) →
        ∃ w ∈ W, ServesIntervalReqs L b I J w := by
  classical
  let x := cornerVec b
  have hs (i : Fin 4) : 1 ≤ s i := by
    rw [← hmin]
    exact mi_min_le s i
  obtain ⟨⟨r, hr⟩, ⟨l, hl⟩⟩ := mi_extrema L s x
  change 0 ≤ miA L x - miB L s x at hcross
  have hrl : r ≠ l := by
    intro he
    subst l
    linarith [hs r]
  obtain ⟨i, j, hji, hfour⟩ := mi_order_indices (fun k => L k x) r l hrl
  change L j x ≤ L i x at hji
  let P := Finset.univ.filter fun k => L l x + s l - L k x < 1
  let N := Finset.univ.filter fun k => L k x + s k - L r x < 1
  have hrP : r ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have hlN : l ∈ N :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  obtain ⟨w₁, hw₁⟩ := mi_compat_plus L s hNorm hs b l P ⟨r, hrP⟩
    (fun k hk => (Finset.mem_filter.mp hk).2)
  obtain ⟨w₂, hw₂⟩ := mi_compat_minus L s hNorm hs b r N ⟨l, hlN⟩
    (fun k hk => (Finset.mem_filter.mp hk).2)
  have hthird : ∃ w₃ : (Fin d' → ℝ) × ℝ,
      L j x + s j - L i x < 1 → ServesIntervalReqs L b {r, i} {l, j} w₃ := by
    by_cases h : L j x + s j - L i x < 1
    · obtain ⟨w, hw⟩ := mi_compat_double L s hNorm hs b r l i j hr hl hcross h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨w₁, fun hh => (h hh).elim⟩
  obtain ⟨w₃, hw₃⟩ := hthird
  refine ⟨{w₁, w₂, w₃}, ?_, ?_⟩
  · have h₁ := Finset.card_insert_le w₁ ({w₂, w₃} : Finset ((Fin d' → ℝ) × ℝ))
    have h₂ := Finset.card_insert_le w₂ ({w₃} : Finset ((Fin d' → ℝ) × ℝ))
    rw [Finset.card_singleton] at h₂
    omega
  · intro I J hI hJ hcompat
    change ∀ k ∈ I, ∀ n ∈ J, L n x + s n - L k x < 1 at hcompat
    obtain ⟨k₀, hk₀⟩ := hI
    obtain ⟨n₀, hn₀⟩ := hJ
    have hIP : I ⊆ P := by
      intro k hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linarith [hcompat k hk n₀ hn₀, mi_B_le L s x n₀]
    have hJN : J ⊆ N := by
      intro n hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      linarith [hcompat k₀ hk₀ n hn, mi_le_A L x k₀]
    by_cases hJl : J ⊆ {l}
    · exact ⟨w₁, by simp, mi_serves_mono hw₁ hIP hJl⟩
    by_cases hIr : I ⊆ {r}
    · exact ⟨w₂, by simp, mi_serves_mono hw₂ hIr hJN⟩
    obtain ⟨k, hk, hkr⟩ := Finset.not_subset.mp hIr
    obtain ⟨n, hn, hnl⟩ := Finset.not_subset.mp hJl
    have hkr' : k ≠ r := by simpa using hkr
    have hnl' : n ≠ l := by simpa using hnl
    have hIl (a : Fin 4) (ha : a ∈ I) : a ≠ l := by
      intro he
      subst a
      have hh := (Finset.mem_filter.mp (hIP ha)).2
      linarith [hs l]
    have hJr (a : Fin 4) (ha : a ∈ J) : a ≠ r := by
      intro he
      subst a
      have hh := (Finset.mem_filter.mp (hJN ha)).2
      linarith [hs r]
    have horder (a : Fin 4) (ha : a ∈ I) (a' : a ≠ r)
        (c : Fin 4) (hc : c ∈ J) (c' : c ≠ l) : a = i ∧ c = j := by
      have hlt : L c x < L a x := by linarith [hcompat a ha c hc, hs c]
      have haij : a = i ∨ a = j := by
        rcases hfour a with he | he | he | he
        · exact (a' he).elim
        · exact (hIl a ha he).elim
        · exact Or.inl he
        · exact Or.inr he
      have hcij : c = i ∨ c = j := by
        rcases hfour c with he | he | he | he
        · exact (hJr c hc he).elim
        · exact (c' he).elim
        · exact Or.inl he
        · exact Or.inr he
      rcases haij with ha' | ha' <;> rcases hcij with hc' | hc'
      · rw [ha', hc'] at hlt
        exact (lt_irrefl _ hlt).elim
      · exact ⟨ha', hc'⟩
      · rw [ha', hc'] at hlt
        exact (not_lt_of_ge hji hlt).elim
      · rw [ha', hc'] at hlt
        exact (lt_irrefl _ hlt).elim
    obtain ⟨hki, hnj⟩ := horder k hk hkr' n hn hnl'
    have hij : L j x + s j - L i x < 1 := by
      rw [← hki, ← hnj]
      exact hcompat k hk n hn
    have hIsub : I ⊆ {r, i} := by
      intro a ha
      by_cases he : a = r
      · simp [he]
      · have hai := (horder a ha he n hn hnl').1
        simp [hai]
    have hJsub : J ⊆ {l, j} := by
      intro c hc
      by_cases he : c = l
      · simp [he]
      · have hcj := (horder k hk hkr' c hc he).2
        simp [hcj]
    exact ⟨w₃, by simp, mi_serves_mono (hw₃ hij) hIsub hJsub⟩

end SlabsIllumination
