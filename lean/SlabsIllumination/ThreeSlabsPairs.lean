-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.ThreeSlabsCore
import Mathlib.Tactic

/-!
# Family VW (Appendix B `V:pairsec`): Three Slabs — Two Largest Moduli in Each Row (`Theorem 1.11(ii)`)

Proves `theorem_1_11_part_ii`: for every normalized three-slab cube body `K` (`\eqref{slabs}`,
`m = 3`) with `|a_{ij}| < 1` and `|a_{ij}| + |a_{ik}| ≤ 1` (`j ≠ k`), `I(K) ≤ 2^d`, with equality
iff `K = C`, and when `K ≠ C`, omitting any corner maximizing the greatest distance of the three
heights from `[0, 1]` leaves `2^d - 1` strictly inward orthant lights illuminating `K`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

namespace PairAux

open scoped Classical

variable {d : ℕ}

private abbrev Row := Fin 3 × Bool
private abbrev Corner (d : ℕ) := Fin d → Bool
private abbrev Point (d : ℕ) := Fin d → ℝ
private abbrev Heights (d : ℕ) := Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ

private def height (f : Heights d) (r : Row) : Point d →ᵃ[ℝ] ℝ :=
  reflectedHeight f r.1 r.2

private def peak (f : Heights d) (v : Corner d) : ℝ :=
  max (unitIntervalDist (f 0 (cornerVec v)))
    (max (unitIntervalDist (f 1 (cornerVec v)))
      (unitIntervalDist (f 2 (cornerVec v))))

private theorem dist_le_peak (f : Heights d) (v : Corner d) (i : Fin 3) :
    unitIntervalDist (f i (cornerVec v)) ≤ peak f v := by
  unfold peak
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

private theorem exists_peak (f : Heights d) :
    ∃ v₀ : Corner d, ∀ (v : Corner d) (i : Fin 3),
      unitIntervalDist (f i (cornerVec v)) ≤ peak f v₀ := by
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Corner d)) (peak f) Finset.univ_nonempty
  exact ⟨v₀, fun v i => (dist_le_peak f v i).trans (hv₀ v (Finset.mem_univ _))⟩

private theorem height_low (f : Heights d) (i : Fin 3) (x : Point d) :
    height f (i, false) x = f i x := by
  simp [height, reflectedHeight]

private theorem height_high (f : Heights d) (i : Fin 3) (x : Point d) :
    height f (i, true) x = 1 - f i x := by
  simp [height, reflectedHeight]

private theorem height_opposite (f : Heights d) (r s : Row)
    (he : r.1 = s.1) (hne : r ≠ s) (x : Point d) :
    height f r x + height f s x = 1 := by
  rcases r with ⟨i, a⟩
  rcases s with ⟨j, b⟩
  change i = j at he
  subst j
  cases a <;> cases b <;> simp_all [height, reflectedHeight]

private theorem height_mem (f : Heights d) {x : Point d}
    (hx : x ∈ slabCubeBody f) (r : Row) :
    height f r x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases r with ⟨i, s⟩
  have hi := hx.2 i
  cases s
  · rw [height_low]
    exact hi
  · rw [height_high]
    exact ⟨by linarith [hi.2], by linarith [hi.1]⟩

private theorem height_attains_one (f : Heights d)
    (hNorm : IsNormalizedSlabCube f) (r : Row) :
    ∃ x ∈ slabCubeBody f, height f r x = 1 := by
  rcases r with ⟨i, s⟩
  cases s
  · obtain ⟨x, hx, he⟩ := (hNorm.2.2.2 i).2
    exact ⟨x, hx, by rw [height_low, he]⟩
  · obtain ⟨x, hx, he⟩ := (hNorm.2.2.2 i).1
    exact ⟨x, hx, by rw [height_high, he]; norm_num⟩

private theorem height_coeff_abs (f : Heights d) (r : Row) (j : Fin d) :
    |(height f r).linear (Pi.single j (1 : ℝ))| = |slabCoeff f r.1 j| := by
  rcases r with ⟨i, s⟩
  cases s <;> simp [height, reflectedHeight, slabCoeff]

private theorem affine_sub (L : Point d →ᵃ[ℝ] ℝ) (x y : Point d) :
    L.linear (x - y) = L x - L y := by
  have h : L ((x - y) + y) = L.linear (x - y) + L y := by
    simpa [vadd_eq_add] using L.map_vadd y (x - y)
  rw [sub_add_cancel] at h
  linarith

private theorem linear_expand (L : Point d →ₗ[ℝ] ℝ) (x : Point d) :
    L x = ∑ i : Fin d, x i * L (Pi.single i (1 : ℝ)) := by
  have he : (∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : Point d)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    L x = L (∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : Point d)) :=
      congrArg L he.symm
    _ = _ := by simp [map_sum]

private theorem affine_expand (L : Point d →ᵃ[ℝ] ℝ) (x y : Point d) :
    L x - L y =
      ∑ i : Fin d, (x i - y i) * L.linear (Pi.single i (1 : ℝ)) := by
  rw [← affine_sub]
  simpa using linear_expand L.linear (x - y)

private theorem affine_corner_min (L : Point d →ᵃ[ℝ] ℝ) (x : Point d)
    (hx : x ∈ unitCube d) :
    ∃ b : Corner d, L (cornerVec b) ≤ L x := by
  let b : Corner d := fun i => decide (L.linear (Pi.single i (1 : ℝ)) < 0)
  refine ⟨b, sub_nonneg.mp ?_⟩
  rw [affine_expand]
  apply Finset.sum_nonneg
  intro i _
  have hi := hx i
  by_cases h : L.linear (Pi.single i (1 : ℝ)) < 0
  · have hb : cornerVec b i = 1 := by simp [cornerVec, b, h]
    rw [hb]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi.2) h.le
  · have hb : cornerVec b i = 0 := by simp [cornerVec, b, h]
    rw [hb, sub_zero]
    exact mul_nonneg hi.1 (le_of_not_gt h)

private theorem height_lower_of_dist (f : Heights d) (r : Row) (b : Corner d)
    {S : ℝ} (h : unitIntervalDist (f r.1 (cornerVec b)) ≤ S) :
    -S ≤ height f r (cornerVec b) := by
  rcases r with ⟨i, s⟩
  change unitIntervalDist (f i (cornerVec b)) ≤ S at h
  unfold unitIntervalDist unitIntervalExcess at h
  have h₁ := (le_max_left _ _).trans ((le_max_right _ _).trans h)
  have h₂ := (le_max_right _ _).trans ((le_max_right _ _).trans h)
  cases s
  · rw [height_low]
    linarith
  · rw [height_high]
    linarith

private theorem peak_pos (f : Heights d) (v : Corner d)
    (hmax : ∀ (b : Corner d) (i : Fin 3),
      unitIntervalDist (f i (cornerVec b)) ≤ peak f v)
    (hne : slabCubeBody f ≠ unitCube d) :
    0 < peak f v := by
  by_contra! hn
  apply hne
  apply Set.Subset.antisymm
  · exact fun _ hx => hx.1
  · intro x hx
    refine ⟨hx, fun i => ?_⟩
    have hlow : ∀ r : Row, 0 ≤ height f r x := by
      intro r
      obtain ⟨b, hb⟩ := affine_corner_min (height f r) x hx
      have h := height_lower_of_dist f r b (hmax b r.1)
      linarith
    have h₀ := hlow (i, false)
    have h₁ := hlow (i, true)
    rw [height_low] at h₀
    rw [height_high] at h₁
    exact ⟨h₀, by linarith⟩

private theorem peak_attained (f : Heights d) (v : Corner d)
    (hpos : 0 < peak f v) :
    ∃ a : Row, height f a (cornerVec v) = -peak f v := by
  have hi : ∃ i : Fin 3, unitIntervalDist (f i (cornerVec v)) = peak f v := by
    unfold peak
    rcases max_choice (unitIntervalDist (f 0 (cornerVec v)))
      (max (unitIntervalDist (f 1 (cornerVec v)))
        (unitIntervalDist (f 2 (cornerVec v)))) with h | h
    · exact ⟨0, h.symm⟩
    · rw [h]
      rcases max_choice (unitIntervalDist (f 1 (cornerVec v)))
        (unitIntervalDist (f 2 (cornerVec v))) with h' | h'
      · exact ⟨1, h'.symm⟩
      · exact ⟨2, h'.symm⟩
  obtain ⟨i, hi⟩ := hi
  unfold unitIntervalDist unitIntervalExcess at hi
  rcases max_choice (0 : ℝ)
    (max (-(f i (cornerVec v))) (f i (cornerVec v) - 1)) with h | h
  · linarith
  · rw [h] at hi
    rcases max_choice (-(f i (cornerVec v))) (f i (cornerVec v) - 1) with h' | h'
    · refine ⟨(i, false), ?_⟩
      rw [height_low]
      linarith
    · refine ⟨(i, true), ?_⟩
      rw [height_high]
      linarith

private structure Setup (d : ℕ) where
  f : Heights d
  norm : IsNormalizedSlabCube f
  indiv : ∀ i j, |slabCoeff f i j| < 1
  pair : ∀ i j k, j ≠ k → |slabCoeff f i j| + |slabCoeff f i k| ≤ 1
  v : Corner d
  a : Row
  S : ℝ
  pos : 0 < S
  at_v : height f a (cornerVec v) = -S
  lower : ∀ r : Row, ∀ x ∈ unitCube d, -S ≤ height f r x

private abbrev Setup.Y (D : Setup d) (r : Row) := height D.f r

private def Setup.y (D : Setup d) (r : Row) (b : Corner d) : ℝ :=
  D.Y r (cornerVec b)

private theorem Setup.min_corner (D : Setup d) (r : Row) (b : Corner d) :
    -D.S ≤ D.y r b :=
  D.lower r _ (cornerVec_mem_unitCube b)

private theorem Setup.base (D : Setup d) : D.y D.a D.v = -D.S :=
  D.at_v

private theorem Setup.base_neg (D : Setup d) : D.y D.a D.v < 0 := by
  rw [D.base]
  exact neg_neg_of_pos D.pos

private theorem Setup.outside (D : Setup d) :
    cornerVec D.v ∉ slabCubeBody D.f := by
  intro h
  exact (not_le_of_gt D.base_neg) (height_mem D.f h D.a).1

private def flip (b : Corner d) (i : Fin d) : Corner d :=
  Function.update b i (!b i)

private theorem flip_self (b : Corner d) (i : Fin d) :
    flip b i i = !b i := by
  simp [flip]

private theorem flip_other (b : Corner d) {i j : Fin d} (h : j ≠ i) :
    flip b i j = b j := by
  simp [flip, h]

private theorem flip_ne (b : Corner d) (i : Fin d) : flip b i ≠ b := by
  intro h
  have he := congrFun h i
  rw [flip_self] at he
  cases hb : b i <;> simp [hb] at he

private theorem flip_flip (b : Corner d) (i : Fin d) :
    flip (flip b i) i = b := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, h]

private def Adj (v b : Corner d) : Prop :=
  ∃ i : Fin d, b = flip v i

private theorem adj_ne {v b : Corner d} (h : Adj v b) : b ≠ v := by
  obtain ⟨i, rfl⟩ := h
  exact flip_ne v i

private theorem flip_step (L : Point d →ᵃ[ℝ] ℝ) (b : Corner d) (i : Fin d) :
    |L (cornerVec (flip b i)) - L (cornerVec b)| =
      |L.linear (Pi.single i (1 : ℝ))| := by
  rw [affine_expand]
  rw [Finset.sum_eq_single i]
  · cases h : b i <;> simp [cornerVec, flip, h]
  · intro j _ hji
    simp [cornerVec, flip, hji]
  · simp

private theorem Setup.step_lt (D : Setup d) (r : Row) (b : Corner d) (i : Fin d) :
    |D.y r (flip b i) - D.y r b| < 1 := by
  unfold Setup.y
  rw [flip_step, height_coeff_abs]
  exact D.indiv _ _

private theorem Setup.step_pair (D : Setup d) (r : Row) (b : Corner d)
    (i j : Fin d) (hij : i ≠ j) :
    |D.y r (flip b i) - D.y r b| + |D.y r (flip b j) - D.y r b| ≤ 1 := by
  unfold Setup.y
  rw [flip_step, flip_step, height_coeff_abs, height_coeff_abs]
  exact D.pair _ _ _ hij

private theorem Setup.adj_step (D : Setup d) (r : Row) {b : Corner d}
    (hb : Adj D.v b) : |D.y r b - D.y r D.v| < 1 := by
  obtain ⟨i, rfl⟩ := hb
  exact D.step_lt r _ _

private theorem Setup.adj_base (D : Setup d) {b : Corner d}
    (hb : Adj D.v b) : D.y D.a b < 1 - D.S := by
  have h := (abs_lt.mp (D.adj_step D.a hb)).2
  rw [D.base] at h
  linarith

private def Active (f : Heights d) (p : Point d) : Finset Row :=
  Finset.univ.filter fun r => height f r p = 0

private theorem mem_active (f : Heights d) (p : Point d) (r : Row) :
    r ∈ Active f p ↔ height f r p = 0 := by
  simp [Active]

private theorem rows_card_le (R : Finset Row)
    (h : ∀ r ∈ R, ∀ s ∈ R, r.1 = s.1 → r = s) :
    R.card ≤ 3 := by
  have hinj : Set.InjOn (fun r : Row => r.1) (R : Set Row) := by
    intro r hr s hs he
    exact h r hr s hs he
  have he := Finset.card_image_of_injOn hinj
  calc
    R.card = (R.image fun r => r.1).card := he.symm
    _ ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
    _ = 3 := by simp

private theorem active_card (f : Heights d) (p : Point d) :
    (Active f p).card ≤ 3 := by
  apply rows_card_le
  intro r hr s hs he
  by_contra hn
  have h := height_opposite f r s he hn p
  rw [(mem_active f p r).mp hr, (mem_active f p s).mp hs] at h
  norm_num at h

private def Exterior (D : Setup d) (b : Corner d) : Prop :=
  ∃ r : Row, D.y r b ≤ 0

private def Ordinary (D : Setup d) (b : Corner d) : Finset Row :=
  Finset.univ.filter fun r => D.y r b < 1 / 2

private def Request (D : Setup d) (b : Corner d) (r : Row) : Prop :=
  D.y r D.v ≤ 0 ∨
    (D.y r D.v < 1 ∧
      (D.y r b < 1 / 2 ∨ (D.y r b ≤ 1 / 2 ∧ D.y r D.v < 1 / 2)))

private def Requests (D : Setup d) (b : Corner d) : Finset Row :=
  Finset.univ.filter (Request D b)

private theorem mem_ordinary (D : Setup d) (b : Corner d) (r : Row) :
    r ∈ Ordinary D b ↔ D.y r b < 1 / 2 := by
  simp [Ordinary]

private theorem mem_requests (D : Setup d) (b : Corner d) (r : Row) :
    r ∈ Requests D b ↔ Request D b r := by
  simp [Requests]

private theorem ordinary_card (D : Setup d) (b : Corner d) :
    (Ordinary D b).card ≤ 3 := by
  apply rows_card_le
  intro r hr s hs he
  by_contra hn
  have h : D.y r b + D.y s b = 1 :=
    height_opposite D.f r s he hn (cornerVec b)
  linarith [(mem_ordinary D b r).mp hr, (mem_ordinary D b s).mp hs]

private theorem request_card (D : Setup d) (b : Corner d) :
    (Requests D b).card ≤ 3 := by
  apply rows_card_le
  intro r hr s hs he
  by_contra hn
  have hv : D.y r D.v + D.y s D.v = 1 :=
    height_opposite D.f r s he hn (cornerVec D.v)
  have hb : D.y r b + D.y s b = 1 :=
    height_opposite D.f r s he hn (cornerVec b)
  have hr' := (mem_requests D b r).mp hr
  have hs' := (mem_requests D b s).mp hs
  unfold Request at hr' hs'
  rcases hr' with hr' | ⟨hrv, hr' | ⟨hr', hrv'⟩⟩ <;>
    rcases hs' with hs' | ⟨hsv, hs' | ⟨hs', hsv'⟩⟩ <;> linarith

private theorem base_requested (D : Setup d) (b : Corner d) :
    D.a ∈ Requests D b :=
  (mem_requests D b D.a).mpr (Or.inl D.base_neg.le)

private theorem request_lt_one (D : Setup d) {b : Corner d} (hb : Adj D.v b)
    {r : Row} (hr : r ∈ Requests D b) : D.y r b < 1 := by
  have hstep := (abs_lt.mp (D.adj_step r hb)).2
  rcases (mem_requests D b r).mp hr with h | ⟨_, h | ⟨h, _⟩⟩ <;> linarith

private theorem nonpos_requested (D : Setup d) {b : Corner d} (hb : Adj D.v b)
    {r : Row} (hr : D.y r b ≤ 0) : r ∈ Requests D b := by
  have hstep := (abs_lt.mp (D.adj_step r hb)).1
  exact (mem_requests D b r).mpr
    (Or.inr ⟨by linarith, Or.inl (by linarith)⟩)

private def Feasible (D : Setup d) (b : Corner d) (R : Finset Row) : Prop :=
  ∃ w : Point d, IsStrictlyInwardAtCorner b w ∧
    ∀ r ∈ R, 0 < (D.Y r).linear w

private theorem feasible_small (D : Setup d) (b : Corner d) (R : Finset Row)
    (h : ∑ r ∈ R, max (0 : ℝ) (D.y r b) < 1) :
    Feasible D b R := by
  exact slab_feasible_of_sum_pos_lt D.f D.norm b R h

private theorem ordinary_feasible (D : Setup d) (b : Corner d)
    (he : Exterior D b) : Feasible D b (Ordinary D b) := by
  obtain ⟨e, he⟩ := he
  have hem : e ∈ Ordinary D b :=
    (mem_ordinary D b e).mpr (by linarith)
  apply feasible_small
  rw [← Finset.add_sum_erase _ _ hem, max_eq_left he, zero_add]
  let T := (Ordinary D b).erase e
  have hc : T.card ≤ 2 := by
    have hc' := ordinary_card D b
    have hcard : T.card = (Ordinary D b).card - 1 :=
      Finset.card_erase_of_mem hem
    omega
  change ∑ r ∈ T, max (0 : ℝ) (D.y r b) < 1
  by_cases ht : T.Nonempty
  · have hstrict : (∑ r ∈ T, max (0 : ℝ) (D.y r b)) < ∑ _r ∈ T, (1 / 2 : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty ht
      intro r hr
      have hr' := (mem_ordinary D b r).mp (Finset.mem_erase.mp hr).2
      exact max_lt (by norm_num) hr'
    have hcast : (T.card : ℝ) ≤ 2 := by exact_mod_cast hc
    rw [Finset.sum_const, nsmul_eq_mul] at hstrict
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
    simp

private theorem feasible_empty (D : Setup d) (b : Corner d) :
    Feasible D b ∅ := by
  apply feasible_small
  simp

private theorem separated_neighbor (D : Setup d) {b : Corner d}
    (hb : Adj D.v b) (R : Finset Row) (hne : R.Nonempty)
    (hin : ¬Feasible D b R) :
    ∃ l : Row → ℝ,
      (∀ r ∈ R, 0 ≤ l r) ∧
      (∃ r ∈ R, l r = 1) ∧
      (∀ r ∈ R, l r ≤ 1) ∧
      (∀ x ∈ unitCube d,
        ∑ r ∈ R, l r * D.Y r x ≤ ∑ r ∈ R, l r * D.y r b) ∧
      1 ≤ ∑ r ∈ R, l r * D.y r b ∧
      0 ≤ ∑ r ∈ R, l r * D.y r D.v := by
  obtain ⟨l, hl, hone, hu, hm, hw⟩ :=
    slab_infeasible_sep D.f D.norm b R hne hin
  refine ⟨l, hl, hone, hu, hm, hw, ?_⟩
  obtain ⟨i, hi⟩ := hb
  have hx : ∃ x ∈ slabCubeBody D.f, x i = cornerVec D.v i := by
    cases hv : D.v i
    · simpa [cornerVec, hv] using (D.norm.2.2.1 i).1
    · simpa [cornerVec, hv] using (D.norm.2.2.1 i).2
  obtain ⟨x, hx, hxi⟩ := hx
  let z : Point d := x + (cornerVec b - cornerVec D.v)
  have hz : z ∈ unitCube d := by
    intro j
    by_cases hj : j = i
    · subst j
      have he : z i = cornerVec b i := by
        simp only [z, Pi.add_apply, Pi.sub_apply]
        rw [hxi]
        ring
      rw [he]
      exact cornerVec_mem_unitCube b i
    · have he : cornerVec b j = cornerVec D.v j := by
        rw [hi]
        simp [cornerVec, flip, hj]
      have he' : z j = x j := by simp [z, he]
      rw [he']
      exact hx.1 j
  have hbalance : ∀ r : Row,
      D.Y r z + D.y r D.v = D.Y r x + D.y r b := by
    intro r
    have h₁ := affine_sub (D.Y r) z x
    have h₂ := affine_sub (D.Y r) (cornerVec b) (cornerVec D.v)
    have he : z - x = cornerVec b - cornerVec D.v := by
      unfold z
      abel
    rw [he, h₂] at h₁
    unfold Setup.y
    linarith
  have hsum :
      (∑ r ∈ R, l r * D.Y r z) + (∑ r ∈ R, l r * D.y r D.v) =
        (∑ r ∈ R, l r * D.Y r x) + (∑ r ∈ R, l r * D.y r b) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rw [← mul_add, ← mul_add, hbalance]
  have hxsum : 0 ≤ ∑ r ∈ R, l r * D.Y r x := by
    apply Finset.sum_nonneg
    intro r hr
    exact mul_nonneg (hl r hr) (height_mem D.f hx r).1
  have hzsum : ∑ r ∈ R, l r * D.Y r z ≤ ∑ r ∈ R, l r * D.y r b := hm z hz
  linarith

private def Negative (D : Setup d) : Finset Row :=
  Finset.univ.filter fun r => D.y r D.v < 0

private theorem negative_feasible (D : Setup d) {b : Corner d}
    (hb : Adj D.v b) : Feasible D b (Negative D) := by
  by_contra hin
  have ha : D.a ∈ Negative D := by simp [Negative, D.base_neg]
  obtain ⟨l, hl, ⟨r, hr, hr1⟩, _, _, _, hzero⟩ :=
    separated_neighbor D hb (Negative D) ⟨D.a, ha⟩ hin
  have hneg : ∑ s ∈ Negative D, l s * D.y s D.v < 0 := by
    apply Finset.sum_neg'
    · intro s hs
      have hs' : D.y s D.v < 0 := (Finset.mem_filter.mp hs).2
      exact mul_nonpos_of_nonneg_of_nonpos (hl s hs) hs'.le
    · refine ⟨r, hr, ?_⟩
      rw [hr1, one_mul]
      exact (Finset.mem_filter.mp hr).2
  exact (not_lt_of_ge hzero) hneg

private theorem opposite_lower (D : Setup d) (r : Row) :
    1 - D.S - D.y r D.v ≤ D.Y r (1 - cornerVec D.v) := by
  obtain ⟨x, hx, hx1⟩ := height_attains_one D.f D.norm r
  have hcx : (1 : Point d) - x ∈ unitCube d := by
    intro i
    have hi := hx.1 i
    simp only [Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
    constructor <;> linarith [hi.1, hi.2]
  have hlow := D.lower r _ hcx
  have h₁ := affine_sub (D.Y r) (1 - cornerVec D.v) (1 - x)
  have h₂ := affine_sub (D.Y r) x (cornerVec D.v)
  have he : (1 : Point d) - cornerVec D.v - (1 - x) = x - cornerVec D.v := by
    abel
  rw [he, h₂] at h₁
  change D.Y r x = 1 at hx1
  unfold Setup.y
  linarith

private theorem two_positive {R : Finset Row} {z : Row → ℝ}
    (hlt : ∀ r ∈ R, z r < 1)
    (hs : 1 ≤ ∑ r ∈ R, max (0 : ℝ) (z r)) :
    ∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧ 0 < z r ∧ 0 < z s := by
  have hp : ∃ r ∈ R, 0 < z r := by
    by_contra! hn
    have hz : ∑ r ∈ R, max (0 : ℝ) (z r) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      exact max_eq_left (hn r hr)
    linarith
  obtain ⟨r, hr, hrp⟩ := hp
  by_contra! hn
  have hz : ∑ s ∈ R, max (0 : ℝ) (z s) = max 0 (z r) := by
    apply Finset.sum_eq_single r
    · intro s hs hsr
      apply max_eq_left
      by_contra! hsp
      exact (not_lt_of_ge (hn r hr s hs (Ne.symm hsr) hrp)) hsp
    · exact fun h => (h hr).elim
  rw [hz, max_eq_right hrp.le] at hs
  exact (not_lt_of_ge hs) (hlt r hr)

private theorem triple_of_infeasible (D : Setup d) {b : Corner d}
    (hb : Adj D.v b) (he : Exterior D b)
    (hin : ¬Feasible D b (Requests D b)) :
    ∃ x y e : Row,
      x ≠ y ∧ x ≠ e ∧ y ≠ e ∧
      Requests D b = {x, y, e} ∧
      0 < D.y x b ∧ 0 < D.y y b ∧ D.y e b ≤ 0 ∧
      1 ≤ D.y x b + D.y y b := by
  obtain ⟨e, he⟩ := he
  have hem := nonpos_requested D hb he
  have hs : 1 ≤ ∑ r ∈ Requests D b, max (0 : ℝ) (D.y r b) := by
    by_contra! h
    exact hin (feasible_small D b _ h)
  obtain ⟨x, hx, y, hy, hxy, hxp, hyp⟩ :=
    two_positive (z := fun r => D.y r b) (fun _ hr => request_lt_one D hb hr) hs
  have hxe : x ≠ e := by
    intro h
    subst x
    linarith
  have hye : y ≠ e := by
    intro h
    subst y
    linarith
  have hsub : ({x, y, e} : Finset Row) ⊆ Requests D b := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have hc : ({x, y, e} : Finset Row).card = 3 := by
    simp [hxy, hxe, hye]
  have heq : Requests D b = {x, y, e} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hc]
    exact request_card D b
  refine ⟨x, y, e, hxy, hxe, hye, heq, hxp, hyp, he, ?_⟩
  rw [heq] at hs
  simpa [hxy, hxe, hye, max_eq_right hxp.le, max_eq_right hyp.le,
    max_eq_left he] using hs

private structure Loss (D : Setup d) (b : Corner d) (g h : Row)
    (l m n : ℝ) : Prop where
  adj : Adj D.v b
  ag : D.a ≠ g
  ah : D.a ≠ h
  gh : g ≠ h
  rows : Requests D b = {D.a, g, h}
  gp : 0 < D.y g b
  cases :
    (0 < D.y D.a b ∧ D.y h b ≤ 0 ∧ 1 ≤ D.y D.a b + D.y g b) ∨
    (D.y D.a b ≤ 0 ∧ 0 < D.y h b ∧ D.y h b ≤ D.y g b ∧
      1 ≤ D.y g b + D.y h b ∧
      (D.y h b = D.y g b → D.y h D.v ≤ 0 → D.y g D.v ≤ 0))
  l0 : 0 ≤ l
  m0 : 0 ≤ m
  n0 : 0 ≤ n
  l1 : l ≤ 1
  m1 : m ≤ 1
  n1 : n ≤ 1
  at_b : 1 ≤ l * D.y D.a b + m * D.y g b + n * D.y h b
  at_v : 0 ≤ l * D.y D.a D.v + m * D.y g D.v + n * D.y h D.v
  at_opp :
    l * D.Y D.a (1 - cornerVec D.v) + m * D.Y g (1 - cornerVec D.v) +
      n * D.Y h (1 - cornerVec D.v) ≤
        l * D.y D.a b + m * D.y g b + n * D.y h b

private theorem loss_g_mem {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n) :
    g ∈ Requests D b := by
  rw [L.rows]
  simp

private theorem loss_h_mem {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n) :
    h ∈ Requests D b := by
  rw [L.rows]
  simp

private theorem loss_g_lt {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n) :
    D.y g b < 1 :=
  request_lt_one D L.adj (loss_g_mem L)

private theorem loss_h_lt {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n) :
    D.y h b < 1 :=
  request_lt_one D L.adj (loss_h_mem L)

private theorem loss_m_pos {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n) : 0 < m := by
  by_contra! hm
  have hm0 := le_antisymm hm L.m0
  have hw := L.at_b
  rw [hm0, zero_mul] at hw
  rcases L.cases with ⟨ha, hh, _⟩ | ⟨ha, hh, _, _, _⟩
  · have h₁ := mul_le_mul_of_nonneg_right L.l1 ha.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos L.n0 hh
    linarith [D.adj_base L.adj, D.pos]
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos L.l0 ha
    have h₂ := mul_le_mul_of_nonneg_right L.n1 hh.le
    linarith [loss_h_lt L]

private theorem loss_l_pos {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n)
    (ha : 0 < D.y D.a b) : 0 < l := by
  have hh : D.y h b ≤ 0 := by
    rcases L.cases with h₁ | h₂
    · exact h₁.2.1
    · exact (not_lt_of_ge h₂.1 ha).elim
  by_contra! hl
  have hl0 := le_antisymm hl L.l0
  have hw := L.at_b
  rw [hl0, zero_mul] at hw
  have h₁ := mul_le_mul_of_nonneg_right L.m1 L.gp.le
  have h₂ := mul_nonpos_of_nonneg_of_nonpos L.n0 hh
  linarith [loss_g_lt L]

private theorem loss_n_pos {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n)
    (ha : D.y D.a b ≤ 0) : 0 < n := by
  by_contra! hn
  have hn0 := le_antisymm hn L.n0
  have hw := L.at_b
  rw [hn0, zero_mul] at hw
  have h₁ := mul_nonpos_of_nonneg_of_nonpos L.l0 ha
  have h₂ := mul_le_mul_of_nonneg_right L.m1 L.gp.le
  linarith [loss_g_lt L]

private theorem loss_large {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n) :
    (0 < D.y D.a b ∧ D.S < D.y g b) ∨ 1 / 2 ≤ D.y g b := by
  rcases L.cases with ⟨ha, _, hs⟩ | ⟨_, _, hle, hs, _⟩
  · exact Or.inl ⟨ha, by linarith [D.adj_base L.adj]⟩
  · exact Or.inr (by linarith)

private theorem order_bracket {S r A B : ℝ}
    (hS : 0 < S) (hr : 0 ≤ r) (hrS : r ≤ S)
    (hA : 0 < A) (hAS : A < 1 - S)
    (hB : 0 < B) (hbad : S * B ≤ r * A) :
    0 < 1 - S + r - (1 + S) * B := by
  have hS1 : 0 < 1 - S := lt_trans hA hAS
  have hrp : 0 < r := by
    by_contra! hn
    have he := le_antisymm hn hr
    rw [he, zero_mul] at hbad
    exact (not_lt_of_ge hbad) (mul_pos hS hB)
  have h₁ : S * B < r * (1 - S) :=
    lt_of_le_of_lt hbad (mul_lt_mul_of_pos_left hAS hrp)
  have h₂ := mul_lt_mul_of_pos_left h₁ (show 0 < 1 + S by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr hrS) hS1.le
  have h₄ := mul_nonneg hr (sq_nonneg S)
  have h₅ : 0 < S * (1 - S + r - (1 + S) * B) := by
    nlinarith only [h₂, h₃, h₄]
  exact pos_of_mul_pos_right h₅ hS.le

private theorem loss_order {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n)
    (ha : 0 < D.y D.a b) (hgv : D.y g D.v ≤ 0) :
    (-D.y g D.v) * D.y D.a b < D.S * D.y g b := by
  have hh : D.y h b ≤ 0 := by
    rcases L.cases with h₁ | h₂
    · exact h₁.2.1
    · exact (not_lt_of_ge h₂.1 ha).elim
  have hl := loss_l_pos L ha
  have hm := loss_m_pos L
  have hAS := D.adj_base L.adj
  have hS := D.pos
  have h₁ : 1 ≤ l * D.y D.a b + m * D.y g b := by
    have h₀ := mul_nonpos_of_nonneg_of_nonpos L.n0 hh
    linarith [L.at_b]
  have hₐ : 1 ≤ D.Y D.a (1 - cornerVec D.v) := by
    have h := opposite_lower D D.a
    rw [D.base] at h
    linarith
  have h₉ := opposite_lower D g
  have hop : (1 : Point d) - cornerVec D.v ∈ unitCube d := by
    intro i
    have hi := cornerVec_mem_unitCube D.v i
    simp only [Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
    constructor <;> linarith [hi.1, hi.2]
  have hₕ := D.lower h _ hop
  have hout :
      l * (1 - D.y D.a b) +
        m * (1 - D.y g b - D.S - D.y g D.v) - n * D.S ≤ 0 := by
    have h₂ := mul_le_mul_of_nonneg_left hₐ L.l0
    have h₃ := mul_le_mul_of_nonneg_left h₉ L.m0
    have h₄ := mul_le_mul_of_nonneg_left hₕ L.n0
    have h₅ := mul_nonpos_of_nonneg_of_nonpos L.n0 hh
    linarith only [h₂, h₃, h₄, h₅, L.at_opp]
  have hn : n ≤ l * D.y D.a b + m * D.y g b := L.n1.trans h₁
  have hns := mul_le_mul_of_nonneg_right hn hS.le
  have hcomb :
      l * (1 - (1 + D.S) * D.y D.a b) +
        m * (1 - D.S - D.y g D.v - (1 + D.S) * D.y g b) ≤ 0 := by
    linarith only [hout, hns]
  have hfirst : 0 < 1 - (1 + D.S) * D.y D.a b := by
    have ht := mul_lt_mul_of_pos_left hAS (show 0 < 1 + D.S by linarith)
    nlinarith only [ht, sq_nonneg D.S]
  by_contra! hbad
  have hr : -D.y g D.v ≤ D.S := by linarith [D.min_corner g D.v]
  have hsecond : 0 < 1 - D.S - D.y g D.v - (1 + D.S) * D.y g b := by
    have ht := order_bracket hS (neg_nonneg.mpr hgv) hr ha hAS L.gp hbad
    linarith
  exact (not_lt_of_ge hcomb)
    (add_pos (mul_pos hl hfirst) (mul_pos hm hsecond))

private theorem loss_edge_impossible {D : Setup d} {b : Corner d} {g h : Row}
    {l m n : ℝ} (L : Loss D b g h l m n)
    (ha : 0 < D.y D.a b) (hgv : D.y g D.v ≤ 0)
    {q : Point d} {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hmix : ∀ r : Row, D.Y r q = (1 - t) * D.y r D.v + t * D.y r b)
    (hg : D.Y g q ≤ 0) (hh : D.Y h q ≤ 0) : False := by
  have horder := loss_order L ha hgv
  have hf : D.Y D.a q ≤ 0 := by
    have h₁ := mul_le_mul_of_nonneg_left horder.le (sub_nonneg.mpr ht1)
    have h₂ := mul_le_mul_of_nonneg_left hg ha.le
    have h₃ : D.y g b * D.Y D.a q ≤ 0 := by
      rw [hmix D.a, D.base]
      rw [hmix g] at h₂
      nlinarith only [h₁, h₂]
    exact nonpos_of_mul_nonpos_right h₃ L.gp
  have hq : l * D.Y D.a q + m * D.Y g q + n * D.Y h q ≤ 0 := by
    exact add_nonpos
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos L.l0 hf)
        (mul_nonpos_of_nonneg_of_nonpos L.m0 hg))
      (mul_nonpos_of_nonneg_of_nonpos L.n0 hh)
  have hv := mul_nonneg (sub_nonneg.mpr ht1) L.at_v
  have hb := mul_le_mul_of_nonneg_left L.at_b ht.le
  rw [hmix D.a, hmix g, hmix h] at hq
  nlinarith only [hq, hv, hb, ht]

private theorem make_loss (D : Setup d) {b : Corner d}
    (hb : Adj D.v b) (hin : ¬Feasible D b (Requests D b))
    {g h : Row} (hag : D.a ≠ g) (hah : D.a ≠ h) (hgh : g ≠ h)
    (hrows : Requests D b = {D.a, g, h})
    (hgp : 0 < D.y g b)
    (hcases :
      (0 < D.y D.a b ∧ D.y h b ≤ 0 ∧ 1 ≤ D.y D.a b + D.y g b) ∨
      (D.y D.a b ≤ 0 ∧ 0 < D.y h b ∧ D.y h b ≤ D.y g b ∧
        1 ≤ D.y g b + D.y h b ∧
        (D.y h b = D.y g b → D.y h D.v ≤ 0 → D.y g D.v ≤ 0))) :
    ∃ l m n : ℝ, Loss D b g h l m n := by
  have ham := base_requested D b
  have hgm : g ∈ Requests D b := by rw [hrows]; simp
  have hhm : h ∈ Requests D b := by rw [hrows]; simp
  obtain ⟨c, hc, _, hu, hmax, h₁, h₀⟩ :=
    separated_neighbor D hb _ ⟨D.a, ham⟩ hin
  have hop : (1 : Point d) - cornerVec D.v ∈ unitCube d := by
    intro i
    have hi := cornerVec_mem_unitCube D.v i
    simp only [Pi.sub_apply, Pi.one_apply, Set.mem_Icc]
    constructor <;> linarith [hi.1, hi.2]
  have h₂ := hmax _ hop
  refine ⟨c D.a, c g, c h, hb, hag, hah, hgh, hrows, hgp, hcases,
    hc _ ham, hc _ hgm, hc _ hhm, hu _ ham, hu _ hgm, hu _ hhm, ?_, ?_, ?_⟩
  · rw [hrows] at h₁
    simpa [hag, hah, hgh, add_assoc] using h₁
  · rw [hrows] at h₀
    simpa [hag, hah, hgh, add_assoc] using h₀
  · rw [hrows] at h₂
    simpa [hag, hah, hgh, add_assoc] using h₂

private theorem discard_exists (D : Setup d) {b : Corner d}
    (hb : Adj D.v b) (he : Exterior D b)
    (hin : ¬Feasible D b (Requests D b)) :
    ∃ g h : Row, ∃ l m n : ℝ, Loss D b g h l m n := by
  obtain ⟨x, y, e, hxy, hxe, hye, hrows, hxp, hyp, hep, hs⟩ :=
    triple_of_infeasible D hb he hin
  have ha := base_requested D b
  rw [hrows] at ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with hax | hay | hae
  · subst x
    exact ⟨y, e, make_loss D hb hin hxy hxe hye hrows hyp
      (Or.inl ⟨hxp, hep, hs⟩)⟩
  · subst y
    have hr : Requests D b = {D.a, x, e} := by
      rw [hrows]
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact ⟨x, e, make_loss D hb hin hxy.symm hye hxe hr hxp
      (Or.inl ⟨hyp, hep, by linarith⟩)⟩
  · subst e
    by_cases hchoose : D.y y b < D.y x b ∨
        (D.y y b = D.y x b ∧ (D.y y D.v ≤ 0 → D.y x D.v ≤ 0))
    · have hr : Requests D b = {D.a, x, y} := by
        rw [hrows]
        ext r
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      refine ⟨x, y, make_loss D hb hin hxe.symm hye.symm hxy hr hxp
        (Or.inr ⟨hep, hyp, ?_, hs, ?_⟩)⟩
      · rcases hchoose with h | h
        · exact h.le
        · exact h.1.le
      · intro heq
        rcases hchoose with h | h
        · exact (ne_of_lt h heq).elim
        · exact h.2
    · have hr : Requests D b = {D.a, y, x} := by
        rw [hrows]
        ext r
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      refine ⟨y, x, make_loss D hb hin hye.symm hxe.symm hxy.symm hr hyp
        (Or.inr ⟨hep, hxp, ?_, by linarith, ?_⟩)⟩
      · exact le_of_not_gt (fun h => hchoose (Or.inl h))
      · intro heq hx
        exact (hchoose (Or.inr ⟨heq.symm, fun _ => hx⟩)).elim

private theorem feasible_after_discard {D : Setup d} {b : Corner d}
    {g h : Row} {l m n : ℝ} (L : Loss D b g h l m n) :
    Feasible D b {D.a, h} := by
  apply feasible_small
  rw [Finset.sum_insert (by simpa using L.ah : D.a ∉ ({h} : Finset Row)),
    Finset.sum_singleton]
  rcases L.cases with ⟨ha, hh, _⟩ | ⟨ha, hh, _, _, _⟩
  · rw [max_eq_right ha.le, max_eq_left hh, add_zero]
    linarith [D.adj_base L.adj, D.pos]
  · rw [max_eq_left ha, max_eq_right hh.le, zero_add]
    exact loss_h_lt L

private structure Good (D : Setup d) (b : Corner d) (w : Point d) : Prop where
  inward : IsStrictlyInwardAtCorner b w
  ordinary : ¬Adj D.v b → Exterior D b →
    ∀ r : Row, D.y r b < 1 / 2 → 0 < (D.Y r).linear w
  inside : Adj D.v b → ¬Exterior D b →
    ∀ r : Row, D.y r D.v < 0 → 0 < (D.Y r).linear w
  neighbor : Adj D.v b → Exterior D b →
    ∀ r ∈ Requests D b, 0 < (D.Y r).linear w ∨
      ∃ h : Row, ∃ l m n : ℝ, Loss D b r h l m n

private theorem good_exists (D : Setup d) (b : Corner d) :
    ∃ w : Point d, Good D b w := by
  by_cases hb : Adj D.v b
  · by_cases he : Exterior D b
    · by_cases hf : Feasible D b (Requests D b)
      · obtain ⟨w, hw, hwr⟩ := hf
        exact ⟨w, hw, fun h => (h hb).elim, fun _ h => (h he).elim,
          fun _ _ r hr => Or.inl (hwr r hr)⟩
      · obtain ⟨g, h, l, m, n, L⟩ := discard_exists D hb he hf
        obtain ⟨w, hw, hwr⟩ := feasible_after_discard L
        refine ⟨w, hw, fun h' => (h' hb).elim, fun _ h' => (h' he).elim, ?_⟩
        intro _ _ r hr
        rw [L.rows] at hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact Or.inl (hwr _ (by simp))
        · exact Or.inr ⟨h, l, m, n, L⟩
        · exact Or.inl (hwr _ (by simp))
    · obtain ⟨w, hw, hwr⟩ := negative_feasible D hb
      refine ⟨w, hw, fun h => (h hb).elim, ?_, fun _ h => (he h).elim⟩
      intro _ _ r hr
      exact hwr r (by simp [Negative, hr])
  · by_cases he : Exterior D b
    · obtain ⟨w, hw, hwr⟩ := ordinary_feasible D b he
      refine ⟨w, hw, ?_, fun h => (hb h).elim, fun h => (hb h).elim⟩
      intro _ _ r hr
      exact hwr r ((mem_ordinary D b r).mpr hr)
    · obtain ⟨w, hw, _⟩ := feasible_empty D b
      exact ⟨w, hw, fun _ h => (he h).elim,
        fun h => (hb h).elim, fun h => (hb h).elim⟩

private def Fits (p : Point d) (b : Corner d) : Prop :=
  ∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)

private def Free (q : Point d) : Finset (Fin d) :=
  Finset.univ.filter fun i => q i ≠ 0 ∧ q i ≠ 1

private def distTo (b : Corner d) (q : Point d) (i : Fin d) : ℝ :=
  if b i then 1 - q i else q i

private theorem dist_nonneg {q : Point d} (hq : q ∈ unitCube d)
    (b : Corner d) (i : Fin d) : 0 ≤ distTo b q i := by
  unfold distTo
  split
  · exact sub_nonneg.mpr (hq i).2
  · exact (hq i).1

private theorem dist_le_one {q : Point d} (hq : q ∈ unitCube d)
    (b : Corner d) (i : Fin d) : distTo b q i ≤ 1 := by
  unfold distTo
  split
  · linarith [(hq i).1]
  · exact (hq i).2

private theorem dist_zero_of_fixed {q : Point d} {b : Corner d}
    (hb : Fits q b) {i : Fin d} (hi : i ∉ Free q) :
    distTo b q i = 0 := by
  simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
  by_cases h : q i = 0
  · simp [distTo, (hb i).1 h, h]
  · have h' : q i = 1 := by
      by_contra hn
      exact hi h hn
    simp [distTo, (hb i).2 h', h']

private theorem dist_pos_of_free {q : Point d} (hq : q ∈ unitCube d)
    (b : Corner d) {i : Fin d} (hi : i ∈ Free q) :
    0 < distTo b q i := by
  have h := (Finset.mem_filter.mp hi).2
  unfold distTo
  split
  · exact sub_pos.mpr (lt_of_le_of_ne (hq i).2 h.2)
  · exact lt_of_le_of_ne (hq i).1 (Ne.symm h.1)

private theorem nearest_fits {q : Point d} {b : Corner d}
    (h : ∀ i, distTo b q i ≤ 1 / 2) : Fits q b := by
  intro i
  constructor
  · intro hi
    cases hb : b i
    · rfl
    · have ht := h i
      simp [distTo, hb, hi] at ht
      norm_num at ht
  · intro hi
    cases hb : b i
    · have ht := h i
      simp [distTo, hb, hi] at ht
      norm_num at ht
    · rfl

private theorem expand_from_corner (L : Point d →ᵃ[ℝ] ℝ)
    (q : Point d) (b : Corner d) :
    L q - L (cornerVec b) =
      ∑ i : Fin d, distTo b q i *
        (L (cornerVec (flip b i)) - L (cornerVec b)) := by
  rw [affine_expand L q (cornerVec b)]
  apply Finset.sum_congr rfl
  intro i _
  rw [affine_expand L (cornerVec (flip b i)) (cornerVec b)]
  rw [Finset.sum_eq_single i]
  · cases hb : b i <;> simp [cornerVec, flip, distTo, hb] <;> ring
  · intro j _ hji
    simp [cornerVec, flip, hji]
  · simp

private theorem expand_free (D : Setup d) (r : Row) {q : Point d}
    {b : Corner d} (hb : Fits q b) :
    D.Y r q - D.y r b =
      ∑ i ∈ Free q, distTo b q i * (D.y r (flip b i) - D.y r b) := by
  have h := expand_from_corner (D.Y r) q b
  unfold Setup.y
  rw [h]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [dist_zero_of_fixed hb hi, zero_mul]

private theorem edge_expand (D : Setup d) (r : Row) {q : Point d}
    {b : Corner d} (hb : Fits q b) {i : Fin d} (hi : Free q = {i}) :
    D.Y r q = (1 - distTo b q i) * D.y r b +
      distTo b q i * D.y r (flip b i) := by
  have h := expand_free D r hb
  rw [hi, Finset.sum_singleton] at h
  linarith

private theorem square_expand (D : Setup d) (r : Row) {q : Point d}
    {b : Corner d} (hb : Fits q b) {i j : Fin d}
    (hij : i ≠ j) (hij' : Free q = {i, j}) :
    D.Y r q = (1 - distTo b q i - distTo b q j) * D.y r b +
      distTo b q i * D.y r (flip b i) + distTo b q j * D.y r (flip b j) := by
  have h := expand_free D r hb
  rw [hij'] at h
  simp only [Finset.sum_insert (by simpa using hij : i ∉ ({j} : Finset (Fin d))),
    Finset.sum_singleton] at h
  linarith

private theorem flip_fits {p : Point d} {b : Corner d} (hb : Fits p b)
    {i : Fin d} (hi : i ∈ Free p) : Fits p (flip b i) := by
  intro j
  by_cases h : j = i
  · subst j
    have ht := (Finset.mem_filter.mp hi).2
    exact ⟨fun h => (ht.1 h).elim, fun h => (ht.2 h).elim⟩
  · rw [flip_other b h]
    exact hb j

private theorem exists_fitting_neighbor (D : Setup d) {p : Point d}
    (hp : p ∈ slabCubeBody D.f) (hv : Fits p D.v) :
    ∃ b : Corner d, Adj D.v b ∧ Fits p b := by
  have hne : Free p ≠ ∅ := by
    intro he
    have heq : p = cornerVec D.v := by
      ext i
      have hz := dist_zero_of_fixed hv (i := i) (by simp [he])
      cases h : D.v i <;> simp [distTo, cornerVec, h] at hz ⊢ <;> linarith
    apply D.outside
    rw [← heq]
    exact hp
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact ⟨flip D.v i, ⟨i, rfl⟩, flip_fits hv hi⟩

private theorem exists_fitting_other (D : Setup d) {p : Point d}
    (hp : p ∈ slabCubeBody D.f) :
    ∃ b : Corner d, b ≠ D.v ∧ Fits p b := by
  let b : Corner d := fun i => decide (p i = 1)
  have hb : Fits p b := by
    intro i
    constructor
    · intro h
      simp [b, h]
    · intro h
      simp [b, h]
  by_cases he : b = D.v
  · rw [he] at hb
    obtain ⟨c, hc, hcp⟩ := exists_fitting_neighbor D hp hb
    exact ⟨c, adj_ne hc, hcp⟩
  · exact ⟨b, he, hb⟩

private structure Reduced (D : Setup d) (p q : Point d) : Prop where
  cube : q ∈ unitCube d
  face : ∀ i, (p i = 0 → q i = 0) ∧ (p i = 1 → q i = 1)
  low : ∀ r ∈ Active D.f p, D.Y r q ≤ 0
  few : (Free q).card < (Active D.f p).card
  exterior : ∀ b : Corner d, Fits q b → Exterior D b

private theorem Reduced.fits {D : Setup d} {p q : Point d}
    (H : Reduced D p q) {b : Corner d} (hb : Fits q b) : Fits p b := by
  intro i
  exact ⟨fun h => (hb i).1 ((H.face i).1 h),
    fun h => (hb i).2 ((H.face i).2 h)⟩

private theorem Reduced.dim {D : Setup d} {p q : Point d}
    (H : Reduced D p q) : (Free q).card ≤ 2 := by
  have h := H.few
  have h' := active_card D.f p
  omega

private theorem ray_endpoint {x u : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧
      (∀ s : ℝ, 0 ≤ s → s ≤ t → x + s * u ∈ Set.Icc (0 : ℝ) 1) ∧
      (x + t * u = 0 ∨ x + t * u = 1) := by
  rcases lt_or_gt_of_ne hu with hn | hp
  · have ht : 0 < x / (-u) := div_pos hx (neg_pos.mpr hn)
    have he : x + x / (-u) * u = 0 := by
      have h := div_mul_cancel₀ x (neg_ne_zero.mpr hu)
      linarith
    refine ⟨x / (-u), ht, ?_, Or.inl he⟩
    intro s hs hst
    have h₁ := mul_le_mul_of_nonpos_right hst hn.le
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hs hn.le
    exact ⟨by linarith, by linarith⟩
  · have ht : 0 < (1 - x) / u := div_pos (sub_pos.mpr hx') hp
    have he : x + (1 - x) / u * u = 1 := by
      rw [div_mul_cancel₀ _ hu]
      ring
    refine ⟨(1 - x) / u, ht, ?_, Or.inr he⟩
    intro s hs hst
    have h₁ := mul_le_mul_of_nonneg_right hst hp.le
    have h₂ := mul_nonneg hs hp.le
    exact ⟨by linarith, by linarith⟩

private theorem shorten_face {q u : Point d} (hq : q ∈ unitCube d)
    (hsupp : ∀ i, i ∉ Free q → u i = 0) (hu : u ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ q + t • u ∈ unitCube d ∧
      (Free (q + t • u)).card < (Free q).card := by
  let T := Finset.univ.filter fun i => u i ≠ 0
  have hne : T.Nonempty := by
    by_contra hn
    apply hu
    funext i
    by_contra hi
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hfree : ∀ i ∈ T, i ∈ Free q := by
    intro i hi
    by_contra hn
    exact (Finset.mem_filter.mp hi).2 (hsupp i hn)
  have htimes : ∀ i : Fin d, ∃ t : ℝ, i ∈ T →
      0 < t ∧ (∀ s : ℝ, 0 ≤ s → s ≤ t →
        q i + s * u i ∈ Set.Icc (0 : ℝ) 1) ∧
      (q i + t * u i = 0 ∨ q i + t * u i = 1) := by
    intro i
    by_cases hi : i ∈ T
    · have hf := (Finset.mem_filter.mp (hfree i hi)).2
      obtain ⟨t, ht⟩ := ray_endpoint
        (lt_of_le_of_ne (hq i).1 (Ne.symm hf.1))
        (lt_of_le_of_ne (hq i).2 hf.2) (Finset.mem_filter.mp hi).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨1, fun h => (hi h).elim⟩
  choose t ht using htimes
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image T t hne
  have htk := (ht k hk).1
  have hfix : ∀ i, i ∉ Free q → (q + t k • u) i = q i := by
    intro i hi
    simp [hsupp i hi]
  refine ⟨t k, htk, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ T
    · exact (ht i hi).2.1 (t k) htk.le (hmin i hi)
    · have hz : u i = 0 := by
        by_contra hn
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      simpa [hz] using hq i
  · apply Finset.card_lt_card
    constructor
    · intro i hi
      by_contra hn
      have h := (Finset.mem_filter.mp hi).2
      rw [hfix i hn] at h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro hsub
      have h := (Finset.mem_filter.mp (hsub (hfree k hk))).2
      change q k + t k * u k ≠ 0 ∧ q k + t k * u k ≠ 1 at h
      rcases (ht k hk).2.2 with he | he
      · exact h.1 he
      · exact h.2 he

private theorem descent_dimension (D : Setup d) (R : Finset Row)
    (hne : R.Nonempty) (q : Point d)
    (hstop : ∀ u : Point d, (∀ i, i ∉ Free q → u i = 0) →
      (∀ r ∈ R, (D.Y r).linear u ≤ 0) → u = 0) :
    (Free q).card < R.card := by
  by_contra! hcard
  have hsubset : ∀ n : ℕ, n ≤ (Free q).card →
      ∃ T : Finset (Fin d), T ⊆ Free q ∧ T.card = n := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨∅, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨T, hT, hc⟩ := ih (by omega)
      have hex : ∃ i ∈ Free q, i ∉ T := by
        by_contra! h
        have hsub : Free q ⊆ T := fun i hi => h i hi
        have hle := Finset.card_le_card hsub
        omega
      obtain ⟨i, hi, hiT⟩ := hex
      refine ⟨insert i T, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact hi
        · exact hT hj'
      · simp [hiT, hc]
  obtain ⟨T, hT, hTc⟩ := hsubset R.card hcard
  let E : (T → ℝ) →ₗ[ℝ] Point d :=
    { toFun := fun x i => if hi : i ∈ T then x ⟨i, hi⟩ else 0
      map_add' := by
        intro x y
        funext i
        by_cases hi : i ∈ T <;> simp [hi]
      map_smul' := by
        intro c x
        funext i
        by_cases hi : i ∈ T <;> simp [hi] }
  let M : (T → ℝ) →ₗ[ℝ] (R → ℝ) :=
    { toFun := fun x r => (D.Y r.val).linear (E x)
      map_add' := by
        intro x y
        funext r
        simp
      map_smul' := by
        intro c x
        funext r
        simp }
  have hzero : ∀ x : T → ℝ, (∀ r : R, M x r ≤ 0) → x = 0 := by
    intro x hx
    have he : E x = 0 := by
      apply hstop
      · intro i hi
        have hi' : i ∉ T := fun h => hi (hT h)
        simp [E, hi']
      · intro r hr
        exact hx ⟨r, hr⟩
    funext i
    have hi := congrFun he i.val
    simpa [E, i.property] using hi
  have hinj : Function.Injective M := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    intro r
    simp [hxy]
  have hiff : Function.Injective M ↔ Function.Surjective M := by
    apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    simp [Module.finrank_pi, hTc]
  obtain ⟨x, hx⟩ := hiff.mp hinj (fun _ => -1)
  have hx0 : x = 0 := by
    apply hzero
    intro r
    rw [hx]
    norm_num
  obtain ⟨r, hr⟩ := hne
  have he := congrFun hx (⟨r, hr⟩ : R)
  rw [hx0, map_zero] at he
  norm_num at he

private theorem reduced_exists (D : Setup d) (p : Point d)
    (hp : p ∈ slabCubeBody D.f) (ha : (Active D.f p).Nonempty) :
    ∃ q : Point d, Reduced D p q := by
  let P : Point d → Prop := fun x =>
    x ∈ unitCube d ∧
    (∀ i, (p i = 0 → x i = 0) ∧ (p i = 1 → x i = 1)) ∧
    ∀ r ∈ Active D.f p, D.Y r x ≤ 0
  have hpP : P p := by
    refine ⟨hp.1, fun _ => ⟨id, id⟩, ?_⟩
    intro r hr
    exact ((mem_active D.f p r).mp hr).le
  have hex : ∃ n : ℕ, ∃ x : Point d, P x ∧ (Free x).card = n :=
    ⟨_, p, hpP, rfl⟩
  obtain ⟨q, hq, hqc⟩ := Nat.find_spec hex
  have hmin : ∀ x : Point d, P x → (Free q).card ≤ (Free x).card := by
    intro x hx
    rw [hqc]
    exact Nat.find_min' hex ⟨x, hx, rfl⟩
  have hstop : ∀ u : Point d, (∀ i, i ∉ Free q → u i = 0) →
      (∀ r ∈ Active D.f p, (D.Y r).linear u ≤ 0) → u = 0 := by
    intro u hsupp hlow
    by_contra hu
    obtain ⟨t, ht, hcube, hlt⟩ := shorten_face hq.1 hsupp hu
    apply (not_lt_of_ge (hmin (q + t • u) ?_)) hlt
    refine ⟨hcube, ?_, ?_⟩
    · intro i
      constructor
      · intro hi
        have hz := (hq.2.1 i).1 hi
        have hfix : i ∉ Free q := by simp [Free, hz]
        simp [hsupp i hfix, hz]
      · intro hi
        have hz := (hq.2.1 i).2 hi
        have hfix : i ∉ Free q := by simp [Free, hz]
        simp [hsupp i hfix, hz]
    · intro r hr
      have hdiff := affine_sub (D.Y r) (q + t • u) q
      have he : q + t • u - q = t • u := by abel
      rw [he, map_smul, smul_eq_mul] at hdiff
      have hs := mul_nonpos_of_nonneg_of_nonpos ht.le (hlow r hr)
      linarith only [hdiff, hs, hq.2.2 r hr]
  refine ⟨q, hq.1, hq.2.1, hq.2.2,
    descent_dimension D _ ha q hstop, ?_⟩
  intro b hb
  by_contra hn
  have hpos : ∀ r : Row, 0 < D.y r b := by
    intro r
    by_contra! hr
    exact hn ⟨r, hr⟩
  have he : q - cornerVec b = 0 := by
    apply hstop
    · intro i hi
      have hz := dist_zero_of_fixed hb hi
      cases h : b i <;>
        simp [distTo, cornerVec, h] at hz ⊢ <;> linarith
    · intro r hr
      rw [affine_sub]
      change D.Y r q - D.y r b ≤ 0
      linarith [hq.2.2 r hr, hpos r]
  obtain ⟨r, hr⟩ := ha
  have hl := hq.2.2 r hr
  rw [sub_eq_zero.mp he] at hl
  exact (not_lt_of_ge hl) (hpos r)

private structure Rounded (D : Setup d) (p q : Point d) (b : Corner d) : Prop where
  nearest : ∀ i, distTo b q i ≤ 1 / 2
  low : ∀ r ∈ Active D.f p, D.y r b < 1 / 2
  safe : Adj D.v b → ∀ r ∈ Active D.f p, D.y r D.v < 1

private theorem Rounded.fits {D : Setup d} {p q : Point d} {b : Corner d}
    (H : Rounded D p q b) : Fits q b :=
  nearest_fits H.nearest

private theorem Rounded.request {D : Setup d} {p q : Point d} {b : Corner d}
    (H : Rounded D p q b) (hb : Adj D.v b) :
    Active D.f p ⊆ Requests D b := by
  intro r hr
  exact (mem_requests D b r).mpr (Or.inr ⟨H.safe hb r hr, Or.inl (H.low r hr)⟩)

private def Blocked (D : Setup d) (b : Corner d) (r : Row) : Prop :=
  1 / 2 ≤ D.y r b ∨ (Adj D.v b ∧ 1 ≤ D.y r D.v)

private theorem blocking_threshold (D : Setup d) (b : Corner d) (r : Row)
    (hbad : Blocked D b r) :
    ∃ R : ℝ, 0 < R ∧ R ≤ D.y r b ∧
      (∀ i, D.y r b - D.y r (flip b i) < 2 * R) ∧
      ∀ i j, i ≠ j →
        (D.y r b - D.y r (flip b i)) +
          (D.y r b - D.y r (flip b j)) ≤ 2 * R := by
  rcases hbad with hbad | ⟨hb, hv⟩
  · refine ⟨1 / 2, by norm_num, hbad, ?_, ?_⟩
    · intro i
      linarith [(abs_lt.mp (D.step_lt r b i)).1]
    · intro i j hij
      have h := D.step_pair r b i j hij
      linarith only [h, neg_le_abs (D.y r (flip b i) - D.y r b),
        neg_le_abs (D.y r (flip b j) - D.y r b)]
  · let R := 1 - (D.y r D.v - D.y r b)
    have hp : 0 < R := by
      dsimp [R]
      linarith [(abs_lt.mp (D.adj_step r hb)).1]
    have hR : R ≤ D.y r b := by
      dsimp [R]
      linarith
    obtain ⟨k, hk⟩ := hb
    have he : flip b k = D.v := by rw [hk, flip_flip]
    have hstep : ∀ i, D.y r b - D.y r (flip b i) ≤ R := by
      intro i
      dsimp [R]
      by_cases hi : i = k
      · subst i
        rw [he]
        linarith
      · have h := D.step_pair r b i k hi
        rw [he] at h
        linarith only [h, neg_le_abs (D.y r (flip b i) - D.y r b),
          le_abs_self (D.y r D.v - D.y r b)]
    refine ⟨R, hp, hR, ?_, ?_⟩
    · intro i
      linarith [hstep i]
    · intro i j _
      linarith [hstep i, hstep j]

private theorem tied_square_numbers {R a b t s : ℝ}
    (ha : a < 2 * R) (hb : b < 2 * R) (hab : a + b ≤ 2 * R)
    (ht : 0 < t) (hs : 0 < s) (ht' : t ≤ 1 / 2) (hs' : s ≤ 1 / 2)
    (h : R ≤ t * a + s * b) (hR : 0 < R) :
    (t = 1 / 2 ∧ 0 < a) ∧ (s = 1 / 2 ∧ 0 < b) := by
  have hta : t * a < R := by
    have h₁ := mul_lt_mul_of_pos_left ha ht
    have h₂ := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 2 * R by linarith)
    linarith
  have hsb : s * b < R := by
    have h₁ := mul_lt_mul_of_pos_left hb hs
    have h₂ := mul_le_mul_of_nonneg_right hs' (show 0 ≤ 2 * R by linarith)
    linarith
  have hap : 0 < a :=
    pos_of_mul_pos_right (show 0 < t * a by linarith) ht.le
  have hbp : 0 < b :=
    pos_of_mul_pos_right (show 0 < s * b by linarith) hs.le
  have h₁ := mul_le_mul_of_nonneg_right ht' hap.le
  have h₂ := mul_le_mul_of_nonneg_right hs' hbp.le
  refine ⟨⟨le_antisymm ht' ?_, hap⟩, ⟨le_antisymm hs' ?_, hbp⟩⟩
  · by_contra! hn
    linarith [mul_lt_mul_of_pos_right hn hap]
  · by_contra! hn
    linarith [mul_lt_mul_of_pos_right hn hbp]

private theorem blocking_square (D : Setup d) {p q : Point d}
    (H : Reduced D p q) {b : Corner d}
    (hn : ∀ i, distTo b q i ≤ 1 / 2)
    {r : Row} (hr : r ∈ Active D.f p) (hbad : Blocked D b r) :
    (Free q).card = 2 ∧
      ∀ i ∈ Free q, distTo b q i = 1 / 2 ∧ D.y r (flip b i) < D.y r b := by
  obtain ⟨R, hR, hRb, hstep, hpair⟩ := blocking_threshold D b r hbad
  let a : Fin d → ℝ := fun i => D.y r b - D.y r (flip b i)
  have hsum : R ≤ ∑ i ∈ Free q, distTo b q i * a i := by
    have he : (∑ i ∈ Free q, distTo b q i * a i) =
        -(D.Y r q - D.y r b) := by
      rw [expand_free D r (nearest_fits hn), ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a]
      ring
    rw [he]
    linarith [H.low r hr]
  have hc : (Free q).card = 2 := by
    have hd := H.dim
    by_contra hne
    have hsmall : (Free q).card = 0 ∨ (Free q).card = 1 := by omega
    rcases hsmall with h₀ | h₁
    · rw [Finset.card_eq_zero.mp h₀, Finset.sum_empty] at hsum
      exact (not_lt_of_ge hsum) hR
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h₁
      have ht := dist_pos_of_free H.cube b (i := i) (by simp [hi])
      rw [hi, Finset.sum_singleton] at hsum
      have h₁ := mul_lt_mul_of_pos_left (hstep i) ht
      have h₂ := mul_le_mul_of_nonneg_right (hn i)
        (show 0 ≤ 2 * R by linarith)
      dsimp [a] at hsum
      linarith
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hc
  have hi : i ∈ Free q := by simp [he]
  have hj : j ∈ Free q := by simp [he]
  rw [he, Finset.sum_insert (by simpa using hij : i ∉ ({j} : Finset (Fin d))),
    Finset.sum_singleton] at hsum
  have ht := tied_square_numbers (hstep i) (hstep j) (hpair i j hij)
    (dist_pos_of_free H.cube b hi) (dist_pos_of_free H.cube b hj)
    (hn i) (hn j) hsum hR
  refine ⟨hc, ?_⟩
  intro k hk
  rw [he] at hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact ⟨ht.1.1, sub_pos.mp ht.1.2⟩
  · exact ⟨ht.2.1, sub_pos.mp ht.2.2⟩

private theorem strict_corner_max (D : Setup d) {q : Point d} {r : Row}
    {b c : Corner d} (hb : Fits q b) (hc : Fits q c)
    (hdec : ∀ i ∈ Free q, D.y r (flip b i) < D.y r b)
    (hne : b ≠ c) :
    D.y r c < D.y r b := by
  have hfree : ∀ i, b i ≠ c i → i ∈ Free q := by
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hz
      exact hi (((hb i).1 hz).trans ((hc i).1 hz).symm)
    · intro hz
      exact hi (((hb i).2 hz).trans ((hc i).2 hz).symm)
  have hdist : ∀ i, distTo b (cornerVec c) i =
      if b i = c i then 0 else 1 := by
    intro i
    cases h₁ : b i <;> cases h₂ : c i <;>
      simp [distTo, cornerVec, h₁, h₂]
  have hex : ∃ i, b i ≠ c i := by
    by_contra! h
    exact hne (funext h)
  have hsum : (∑ i : Fin d, distTo b (cornerVec c) i *
      (D.y r (flip b i) - D.y r b)) < 0 := by
    apply Finset.sum_neg'
    · intro i _
      rw [hdist]
      by_cases hi : b i = c i
      · simp [hi]
      · rw [if_neg hi, one_mul]
        exact sub_nonpos.mpr (hdec i (hfree i hi)).le
    · obtain ⟨i, hi⟩ := hex
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [hdist, if_neg hi, one_mul]
      exact sub_neg.mpr (hdec i (hfree i hi))
  apply sub_neg.mp
  unfold Setup.y at hsum ⊢
  rw [expand_from_corner]
  exact hsum

private theorem rounded_exists (D : Setup d) {p q : Point d}
    (H : Reduced D p q) :
    ∃ b : Corner d, Rounded D p q b := by
  by_contra hnone
  have hbad : ∀ b : Corner d, (∀ i, distTo b q i ≤ 1 / 2) →
      ∃ r ∈ Active D.f p, Blocked D b r := by
    intro b hn
    by_contra h
    apply hnone
    refine ⟨b, hn, ?_, ?_⟩
    · intro r hr
      by_contra! hge
      exact h ⟨r, hr, Or.inl hge⟩
    · intro hb r hr
      by_contra! hge
      exact h ⟨r, hr, Or.inr ⟨hb, hge⟩⟩
  let b : Corner d := fun i => decide (1 / 2 < q i)
  have hn : ∀ i, distTo b q i ≤ 1 / 2 := by
    intro i
    by_cases h : 1 / 2 < q i
    · have he : b i = true := by simpa [b] using h
      simp only [distTo, he, if_true]
      linarith
    · have he : b i = false := by simpa [b] using h
      simpa [distTo, he] using le_of_not_gt h
  obtain ⟨r, hr, hbr⟩ := hbad b hn
  obtain ⟨hc, ht⟩ := blocking_square D H hn hr hbr
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp hc
  have htie : ∀ k ∈ Free q, q k = 1 / 2 := by
    intro k hk
    have hk' := (ht k hk).1
    cases h : b k <;> simp [distTo, h] at hk' <;> linarith
  have hi := htie i (by simp [he])
  have hj := htie j (by simp [he])
  let c : Bool × Bool → Corner d := fun s k =>
    if k = i then s.1 else if k = j then s.2 else b k
  have hci : ∀ s, c s i = s.1 := by
    intro s
    simp [c]
  have hcj : ∀ s, c s j = s.2 := by
    intro s
    simp [c, hij.symm]
  have hcn : ∀ s, ∀ k, distTo (c s) q k ≤ 1 / 2 := by
    intro s k
    by_cases hki : k = i
    · subst k
      rw [show distTo (c s) q i = 1 / 2 by
        unfold distTo
        split <;> linarith]
    · by_cases hkj : k = j
      · subst k
        rw [show distTo (c s) q j = 1 / 2 by
          unfold distTo
          split <;> linarith]
      · have hck : c s k = b k := by simp [c, hki, hkj]
        simpa only [distTo, hck] using hn k
  have hcinj : Function.Injective c := by
    intro s t h
    apply Prod.ext
    · have h' := congrFun h i
      rw [hci, hci] at h'
      exact h'
    · have h' := congrFun h j
      rw [hcj, hcj] at h'
      exact h'
  have hblocks : ∀ s : Bool × Bool, ∃ r ∈ Active D.f p,
      ∀ k ∈ Free q, D.y r (flip (c s) k) < D.y r (c s) := by
    intro s
    obtain ⟨r, hr, hb⟩ := hbad (c s) (hcn s)
    have hs := (blocking_square D H (hcn s) hr hb).2
    exact ⟨r, hr, fun k hk => (hs k hk).2⟩
  choose R hR hdec using hblocks
  let F : Bool × Bool → ↥(Active D.f p) := fun s => ⟨R s, hR s⟩
  have hinj : Function.Injective F := by
    intro s t h
    have hst : R s = R t := congrArg Subtype.val h
    by_contra hne
    have hne' : c s ≠ c t := fun h => hne (hcinj h)
    have h₁ := strict_corner_max D (nearest_fits (hcn s))
      (nearest_fits (hcn t)) (hdec s) hne'
    have h₂ := strict_corner_max D (nearest_fits (hcn t))
      (nearest_fits (hcn s)) (hdec t) hne'.symm
    rw [hst] at h₁
    exact (not_lt_of_ge h₁.le) h₂
  have hfour : 4 ≤ (Active D.f p).card := by
    simpa using Fintype.card_le_of_injective F hinj
  have hthree := active_card D.f p
  omega

private def Serves (D : Setup d) (w : Corner d → Point d)
    (p : Point d) (b : Corner d) : Prop :=
  ∀ r ∈ Active D.f p, 0 < (D.Y r).linear (w b)

private def Covered (D : Setup d) (w : Corner d → Point d) (p : Point d) : Prop :=
  ∃ b : Corner d, b ≠ D.v ∧ Fits p b ∧ Serves D w p b

private theorem covered_of_ordinary (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) {p : Point d} {b : Corner d}
    (hne : b ≠ D.v) (hfit : Fits p b) (hfar : ¬Adj D.v b)
    (he : Exterior D b) (hlow : ∀ r ∈ Active D.f p, D.y r b < 1 / 2) :
    Covered D w p := by
  refine ⟨b, hne, hfit, ?_⟩
  intro r hr
  exact (hw b).ordinary hfar he r (hlow r hr)

private theorem loss_of_not_served (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) {p : Point d} {b : Corner d}
    (hb : Adj D.v b) (he : Exterior D b)
    (hreq : Active D.f p ⊆ Requests D b)
    (hbad : ¬Serves D w p b) :
    ∃ g ∈ Active D.f p, ∃ h : Row, ∃ l m n : ℝ, Loss D b g h l m n := by
  unfold Serves at hbad
  push_neg at hbad
  obtain ⟨g, hg, hng⟩ := hbad
  rcases (hw b).neighbor hb he g (hreq hg) with h | h
  · exact (not_lt_of_ge hng h).elim
  · exact ⟨g, hg, h⟩

private theorem retained_loss_shape {D : Setup d} {p q : Point d} {b : Corner d}
    (H : Reduced D p q) (B : Rounded D p q b)
    {g h : Row} {l m n : ℝ} (L : Loss D b g h l m n)
    (hg : g ∈ Active D.f p) :
    D.S < D.y g b ∧ 1 / 2 < D.y D.a b ∧ D.y h b ≤ 0 ∧
      Active D.f p = {g, h} ∧ ∃ i : Fin d, Free q = {i} := by
  have hgb := B.low g hg
  have ha : 0 < D.y D.a b := by
    rcases loss_large L with ha | ha
    · exact ha.1
    · linarith
  have hcases := L.cases
  have h₀ : D.y h b ≤ 0 ∧ 1 ≤ D.y D.a b + D.y g b := by
    rcases hcases with h₀ | h₀
    · exact h₀.2
    · exact (not_lt_of_ge h₀.1 ha).elim
  have hS : D.S < D.y g b := by linarith [D.adj_base L.adj, h₀.2]
  have hab : 1 / 2 < D.y D.a b := by linarith [h₀.2]
  have hana : D.a ∉ Active D.f p := by
    intro ham
    exact (not_lt_of_ge hab.le) (B.low _ ham)
  have hsub : Active D.f p ⊆ {g, h} := by
    intro r hr
    have hr' := B.request L.adj hr
    rw [L.rows] at hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr' ⊢
    rcases hr' with he | he
    · subst r
      exact (hana hr).elim
    · exact he
  have hc : (Active D.f p).card ≤ 2 := by
    have hc' := Finset.card_le_card hsub
    simpa [L.gh] using hc'
  have hf : (Free q).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hex := expand_free D g B.fits
    rw [he, Finset.sum_empty] at hex
    linarith [H.low g hg, L.gp]
  have hfc := Finset.card_pos.mpr hf
  have hdim := H.few
  have hca : (Active D.f p).card = 2 := by omega
  have hcf : (Free q).card = 1 := by omega
  have heq : Active D.f p = {g, h} := by
    apply Finset.eq_of_subset_of_card_le hsub
    simp [L.gh, hca]
  exact ⟨hS, hab, h₀.1, heq, Finset.card_eq_one.mp hcf⟩

private theorem crossing_bound {S B C H K t : ℝ}
    (hS : 0 < S) (hSB : S < B) (hB : B < 1 / 2)
    (hC : -S ≤ C) (hH : -S ≤ H)
    (ht : 0 < t) (ht1 : t ≤ 1 / 2)
    (hg : (1 - t) * B + t * C ≤ 0)
    (hh : (1 - t) * H + t * K ≤ 0) :
    C < 0 ∧ K < 1 / 2 := by
  have hu : 0 < 1 - t := by linarith
  have hBp : 0 < B := hS.trans hSB
  have hCn : C < 0 := by
    by_contra! h
    have h₁ := mul_pos hu hBp
    have h₂ := mul_nonneg ht.le h
    linarith
  have h₁ := mul_le_mul_of_nonneg_left hC ht.le
  have h₂ := mul_le_mul_of_nonneg_left hH hu.le
  have h₃ := mul_lt_mul_of_pos_left hSB hu
  have h₄ : (1 - t) * S < t * S := by
    linarith
  have h₅ := mul_le_mul_of_nonneg_right
    (show t ≤ 1 - t by linarith) hS.le
  exact (not_lt_of_ge h₅ h₄).elim

private theorem retained_edge_crossing {S B C H K t : ℝ}
    (hS : 0 < S) (hSB : S < B) (hB : B < 1 / 2)
    (hC : -S ≤ C) (hH : -S ≤ H)
    (ht : 0 < t) (ht1 : t < 1)
    (hg : (1 - t) * B + t * C ≤ 0)
    (hh : (1 - t) * H + t * K ≤ 0) :
    C < 0 ∧ K < 1 / 2 := by
  have hu := sub_pos.mpr ht1
  have hBp := hS.trans hSB
  have hCn : C < 0 := by
    by_contra! hn
    linarith [mul_pos hu hBp, mul_nonneg ht.le hn]
  refine ⟨hCn, ?_⟩
  by_contra! hK
  have hKp : 0 < K := by linarith
  have h₁ := mul_le_mul_of_nonneg_left hg hKp.le
  have h₂ := mul_le_mul_of_nonneg_left hh (neg_nonneg.mpr hCn.le)
  have h₃ : (1 - t) * (B * K - C * H) ≤ 0 := by
    nlinarith only [h₁, h₂]
  have h₄ : B * K ≤ C * H := by
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₃ hu)
  have h₅ : C * H ≤ S * S := by
    have h₆ := mul_le_mul_of_nonpos_left hH hCn.le
    have h₇ := mul_le_mul_of_nonpos_right hC (neg_nonpos.mpr hS.le)
    nlinarith only [h₆, h₇]
  have h₈ := mul_lt_mul_of_pos_right hSB hS
  have h₉ := mul_lt_mul_of_pos_left (show S < K by linarith) hBp
  linarith

private theorem retained_covered (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) {p q : Point d} {b : Corner d}
    (H : Reduced D p q) (B : Rounded D p q b) (hne : b ≠ D.v) :
    Covered D w p := by
  have he := H.exterior b B.fits
  have hfit := H.fits B.fits
  by_cases hb : Adj D.v b
  · by_cases hs : Serves D w p b
    · exact ⟨b, hne, hfit, hs⟩
    obtain ⟨g, hg, h, l, m, n, L⟩ :=
      loss_of_not_served D w hw hb he (B.request hb) hs
    obtain ⟨hS, _, _, _, i, hi⟩ := retained_loss_shape H B L hg
    have hgi := edge_expand D g B.fits hi
    have hqg := H.low g hg
    rw [hgi] at hqg
    have ht := B.nearest i
    have ht0 := dist_nonneg H.cube b i
    have h₁ := mul_le_mul_of_nonneg_left (D.min_corner g (flip b i)) ht0
    have h₂ := mul_lt_mul_of_pos_left hS
      (show 0 < 1 - distTo b q i by linarith)
    have h₃ := mul_le_mul_of_nonneg_right
      (show distTo b q i ≤ 1 - distTo b q i by linarith) D.pos.le
    exfalso
    linarith only [hqg, h₁, h₂, h₃]
  · exact covered_of_ordinary D w hw hne hfit hb he B.low

private theorem compare_neighbor (D : Setup d) {p : Point d}
    (hp : p ∈ slabCubeBody D.f) (hv : Fits p D.v)
    {g : Row} (hg : g ∈ Active D.f p) (hgv : D.y g D.v ≤ 0) :
    ∃ b : Corner d, Adj D.v b ∧ Fits p b ∧
      D.S * D.y g b ≤ (-D.y g D.v) * D.y D.a b := by
  have hne : (Free p).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hex := expand_free D D.a hv
    rw [he, Finset.sum_empty, D.base] at hex
    have hlow : 0 ≤ D.Y D.a p := (height_mem D.f hp D.a).1
    linarith [D.pos]
  by_contra hbad
  have hall : ∀ i ∈ Free p,
      (-D.y g D.v) * D.y D.a (flip D.v i) <
        D.S * D.y g (flip D.v i) := by
    intro i hi
    by_contra! hn
    exact hbad ⟨flip D.v i, ⟨i, rfl⟩, flip_fits hv hi, hn⟩
  have hsum :
      (∑ i ∈ Free p, distTo D.v p i *
        ((-D.y g D.v) * (D.y D.a (flip D.v i) - D.y D.a D.v))) <
      ∑ i ∈ Free p, distTo D.v p i *
        (D.S * (D.y g (flip D.v i) - D.y g D.v)) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro i hi
    apply mul_lt_mul_of_pos_left _ (dist_pos_of_free hp.1 D.v hi)
    rw [D.base]
    linarith only [hall i hi]
  have he₁ :
      (∑ i ∈ Free p, distTo D.v p i *
        ((-D.y g D.v) * (D.y D.a (flip D.v i) - D.y D.a D.v))) =
      (-D.y g D.v) * (D.Y D.a p - D.y D.a D.v) := by
    rw [expand_free D D.a hv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he₂ :
      (∑ i ∈ Free p, distTo D.v p i *
        (D.S * (D.y g (flip D.v i) - D.y g D.v))) =
      D.S * (D.Y g p - D.y g D.v) := by
    rw [expand_free D g hv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he₁, he₂, D.base] at hsum
  have hgp : D.Y g p = 0 := (mem_active D.f p g).mp hg
  rw [hgp] at hsum
  have hnonneg := mul_nonneg (neg_nonneg.mpr hgv)
    (show 0 ≤ D.Y D.a p from (height_mem D.f hp D.a).1)
  linarith only [hsum, hnonneg]

private theorem nonpositive_covered (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) {p : Point d}
    (hp : p ∈ slabCubeBody D.f) (hv : Fits p D.v)
    (hn : ∀ r ∈ Active D.f p, D.y r D.v ≤ 0) :
    Covered D w p := by
  let T := (Active D.f p).erase D.a
  by_cases ht : T.Nonempty
  · obtain ⟨g, hgt, hmax⟩ :=
      Finset.exists_max_image T (fun r => D.y r D.v) ht
    have hg := (Finset.mem_erase.mp hgt).2
    have hga := (Finset.mem_erase.mp hgt).1
    have hgv := hn g hg
    obtain ⟨b, hb, hfit, hcomp⟩ := compare_neighbor D hp hv hg hgv
    have hreq : Active D.f p ⊆ Requests D b := by
      intro r hr
      exact (mem_requests D b r).mpr (Or.inl (hn r hr))
    refine ⟨b, adj_ne hb, hfit, ?_⟩
    by_cases he : Exterior D b
    · by_contra hs
      obtain ⟨g', hg', h, l, m, n, L⟩ :=
        loss_of_not_served D w hw hb he hreq hs
      have hgv' := hn g' hg'
      by_cases hgg : g = g'
      · subst g'
        rcases L.cases with hpos | hnonpos
        · exact (not_lt_of_ge hcomp) (loss_order L hpos.1 hgv)
        · have h₁ := mul_nonpos_of_nonneg_of_nonpos
            (neg_nonneg.mpr hgv) hnonpos.1
          exact (not_lt_of_ge (hcomp.trans h₁)) (mul_pos D.pos L.gp)
      · have hgh : g = h := by
          have hgm := hreq hg
          rw [L.rows] at hgm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hgm
          exact hgm.resolve_left hga |>.resolve_left hgg
        subst h
        have h₁ := mul_nonpos_of_nonneg_of_nonpos L.l0 D.base_neg.le
        have h₂ := mul_nonpos_of_nonneg_of_nonpos L.m0 hgv'
        have h₃ := mul_nonpos_of_nonneg_of_nonpos L.n0 hgv
        have hzero : D.y g' D.v = 0 := by
          apply le_antisymm hgv'
          by_contra! hneg
          have hstrict := mul_neg_of_pos_of_neg (loss_m_pos L) hneg
          linarith only [L.at_v, h₁, h₃, hstrict]
        have hg't : g' ∈ T := Finset.mem_erase.mpr ⟨Ne.symm L.ag, hg'⟩
        have hgz : D.y g D.v = 0 := by
          have hle := hmax g' hg't
          linarith
        rw [hgz, neg_zero, zero_mul] at hcomp
        have hgb : D.y g b ≤ 0 :=
          nonpos_of_mul_nonpos_right hcomp D.pos
        have hapos : 0 < D.y D.a b := by
          rcases L.cases with h₀ | h₀
          · exact h₀.1
          · exact (not_lt_of_ge hgb h₀.2.1).elim
        have hstrict := mul_neg_of_pos_of_neg (loss_l_pos L hapos) D.base_neg
        linarith only [L.at_v, hstrict, h₂, h₃]
    · intro r hr
      apply (hw b).inside hb he r
      by_cases hra : r = D.a
      · subst r
        exact D.base_neg
      have hrt : r ∈ T := Finset.mem_erase.mpr ⟨hra, hr⟩
      have hle := hmax r hrt
      have hgneg : D.y g D.v < 0 := by
        by_contra! hge
        have hgz := le_antisymm hgv hge
        rw [hgz, neg_zero, zero_mul] at hcomp
        exact he ⟨g, nonpos_of_mul_nonpos_right hcomp D.pos⟩
      exact lt_of_le_of_lt hle hgneg
  · obtain ⟨b, hb, hfit⟩ := exists_fitting_neighbor D hp hv
    refine ⟨b, adj_ne hb, hfit, ?_⟩
    intro r hr
    have hra : r = D.a := by
      by_contra hne
      exact ht ⟨r, Finset.mem_erase.mpr ⟨hne, hr⟩⟩
    subst r
    by_cases he : Exterior D b
    · rcases (hw b).neighbor hb he D.a (base_requested D b) with h | h
      · exact h
      · obtain ⟨_, _, _, _, L⟩ := h
        exact (L.ag rfl).elim
    · exact (hw b).inside hb he _ D.base_neg

private theorem positive_edge_covered (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) {p q : Point d}
    (H : Reduced D p q) (B : Rounded D p q D.v)
    (hpos : ∃ r ∈ Active D.f p, 0 < D.y r D.v)
    {i : Fin d} (hi : Free q = {i}) :
    Covered D w p := by
  let b := flip D.v i
  have hb : Adj D.v b := ⟨i, rfl⟩
  have hi' : i ∈ Free q := by simp [hi]
  have hfit := flip_fits B.fits hi'
  have he : Exterior D b := H.exterior b hfit
  have ht := dist_pos_of_free H.cube D.v hi'
  have ht1 := B.nearest i
  have hmix : ∀ r : Row, D.Y r q =
      (1 - distTo D.v q i) * D.y r D.v + distTo D.v q i * D.y r b :=
    fun r => edge_expand D r B.fits hi
  have hlow : ∀ r ∈ Active D.f p, 0 < D.y r D.v → D.y r b ≤ 0 := by
    intro r hr hrp
    have hq := H.low r hr
    rw [hmix r] at hq
    have h₁ := mul_pos (show 0 < 1 - distTo D.v q i by linarith) hrp
    exact nonpos_of_mul_nonpos_right (by linarith : distTo D.v q i * D.y r b ≤ 0) ht
  have hreq : Active D.f p ⊆ Requests D b := by
    intro r hr
    by_cases h : D.y r D.v ≤ 0
    · exact (mem_requests D b r).mpr (Or.inl h)
    · exact nonpos_requested D hb (hlow r hr (lt_of_not_ge h))
  refine ⟨b, adj_ne hb, H.fits hfit, ?_⟩
  by_contra hs
  obtain ⟨g, hg, h, l, m, n, L⟩ :=
    loss_of_not_served D w hw hb he hreq hs
  have hgv : D.y g D.v ≤ 0 := by
    by_contra! hgp
    exact (not_lt_of_ge (hlow g hg hgp)) L.gp
  obtain ⟨r, hr, hrp⟩ := hpos
  have hrm := hreq hr
  rw [L.rows] at hrm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrm
  have hrh : r = h := by
    rcases hrm with hra | hrg | hrh
    · subst r
      exact (not_lt_of_ge D.base_neg.le hrp).elim
    · subst r
      exact (not_lt_of_ge hgv hrp).elim
    · exact hrh
  subst r
  have hhb := hlow h hr hrp
  have ha : 0 < D.y D.a b := by
    rcases L.cases with h₀ | h₀
    · exact h₀.1
    · exact (not_lt_of_ge hhb h₀.2.1).elim
  exact loss_edge_impossible L ha hgv ht (by linarith) hmix (H.low g hg) (H.low h hr)

private theorem square_first_bound {a b V U Z S : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) (hab : a + b ≤ 1)
    (hS : 0 < S) (hV : 0 < V) (hZ : -S ≤ Z)
    (hpair : U - Z ≤ 1)
    (hmix : (1 - a - b) * V + a * U + b * Z ≤ 0) :
    U ≤ S ∧ U ≤ 1 / 2 := by
  have h₀ := mul_nonneg (show 0 ≤ 1 - a - b by linarith) hV.le
  have h₁ := mul_le_mul_of_nonneg_left hZ hb.le
  have h₂ := mul_le_mul_of_nonneg_right hba hS.le
  constructor
  · apply le_of_mul_le_mul_left _ ha
    linarith only [h₀, h₁, h₂, hmix]
  · by_contra! hu
    have h₃ := mul_lt_mul_of_pos_left hu ha
    have h₄ := mul_lt_mul_of_pos_left hu hb
    have h₅ := mul_le_mul_of_nonneg_left hpair hb.le
    linarith only [h₀, h₃, h₄, h₅, hmix, hba]

private theorem square_other_negative {a b V U Z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b ≤ 1)
    (hV : 0 ≤ V) (hU : 0 < U)
    (hmix : (1 - a - b) * V + a * U + b * Z ≤ 0) :
    Z < 0 := by
  by_contra! hz
  have h₀ := mul_nonneg (show 0 ≤ 1 - a - b by linarith) hV
  have h₁ := mul_pos ha hU
  have h₂ := mul_nonneg hb.le hz
  linarith

private theorem square_weight_negative {D : Setup d} {u z : Corner d}
    {g h : Row} {l m n : ℝ} (L : Loss D u g h l m n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hba : b ≤ a) (hab : a + b ≤ 1)
    (hmix : ∀ r ∈ Requests D u,
      (1 - a - b) * D.y r D.v + a * D.y r u + b * D.y r z ≤ 0) :
    l * D.y D.a z + m * D.y g z + n * D.y h z ≤ -1 := by
  have h₁ := mul_nonpos_of_nonneg_of_nonpos L.l0
    (hmix D.a (base_requested D u))
  have h₂ := mul_nonpos_of_nonneg_of_nonpos L.m0
    (hmix g (loss_g_mem L))
  have h₃ := mul_nonpos_of_nonneg_of_nonpos L.n0
    (hmix h (loss_h_mem L))
  have h₄ := mul_nonneg (show 0 ≤ 1 - a - b by linarith) L.at_v
  have h₅ := mul_le_mul_of_nonneg_left L.at_b ha.le
  apply le_of_mul_le_mul_left _ hb
  linarith only [h₁, h₂, h₃, h₄, h₅, hba]

private theorem square_rescue {D : Setup d} {u z : Corner d}
    {g h : Row} {l m n : ℝ} (L : Loss D u g h l m n)
    (hneg : l * D.y D.a z + m * D.y g z + n * D.y h z ≤ -1)
    (hfirst : 0 < D.y g D.v → D.y g u ≤ D.S ∧ D.y g u ≤ 1 / 2)
    (hsecond : ∀ r ∈ Requests D u, 0 ≤ D.y r D.v →
      0 < D.y r u → D.y r z < 0)
    (hpair : ∀ r : Row,
      |D.y r u - D.y r D.v| + |D.y r z - D.y r D.v| ≤ 1) :
    D.y g z < 1 / 2 ∧ D.y g z ≤ D.S ∧ D.y h z < 0 := by
  by_cases hs : D.S < 1 / 2
  · have hbound : ∀ (t : ℝ) (r : Row), 0 ≤ t → t ≤ 1 →
        -D.S ≤ t * D.y r z := by
      intro t r ht ht'
      have h₁ := mul_le_mul_of_nonneg_left (D.min_corner r z) ht
      have h₂ := mul_le_mul_of_nonneg_right ht' D.pos.le
      linarith
    have ha := hbound l D.a L.l0 L.l1
    have hg := hbound m g L.m0 L.m1
    have hh := hbound n h L.n0 L.n1
    have hgz : D.y g z < 0 := by
      by_contra! hn
      have h₀ := mul_nonneg L.m0 hn
      linarith
    have hhz : D.y h z < 0 := by
      by_contra! hn
      have h₀ := mul_nonneg L.n0 hn
      linarith
    exact ⟨by linarith, hgz.le.trans D.pos.le, hhz⟩
  · have hS : 1 / 2 ≤ D.S := le_of_not_gt hs
    have hgu : D.y g u + D.y g z - 2 * D.y g D.v ≤ 1 := by
      linarith only [hpair g, le_abs_self (D.y g u - D.y g D.v),
        le_abs_self (D.y g z - D.y g D.v)]
    have hgap : D.y g u - 1 ≤ D.y g z := by
      linarith only [hpair g, le_abs_self (D.y g u - D.y g D.v),
        neg_le_abs (D.y g z - D.y g D.v)]
    rcases L.cases with ⟨ha, hh, hsum⟩ | ⟨ha, hh, hle, hsum, htie⟩
    · have hgs : D.S < D.y g u := by
        linarith [D.adj_base L.adj]
      have hgv : D.y g D.v ≤ 0 := by
        by_contra! hp
        exact (not_lt_of_ge (hfirst hp).1) hgs
      have hgz : D.y g z < 1 / 2 := by linarith
      have hhz : D.y h z < 0 := by
        by_contra! hz
        have h₁ : D.y D.a u - 1 < D.y D.a z := by
          linarith [D.adj_base L.adj, D.min_corner D.a z]
        have h₂ := mul_lt_mul_of_pos_left h₁ (loss_l_pos L ha)
        have h₃ := mul_le_mul_of_nonneg_left hgap L.m0
        have h₄ := mul_le_mul_of_nonneg_left (hh.trans hz) L.n0
        linarith only [h₂, h₃, h₄, hneg, L.at_b, L.l1, L.m1]
      exact ⟨hgz, hgz.le.trans hS, hhz⟩
    · have hgu' : 1 / 2 ≤ D.y g u := by linarith
      have hhv : 0 ≤ D.y h D.v := by
        by_contra! hn
        have hgv : 0 < D.y g D.v := by
          by_contra! hn'
          have h₁ := mul_nonpos_of_nonneg_of_nonpos L.l0 D.base_neg.le
          have h₂ := mul_nonpos_of_nonneg_of_nonpos L.m0 hn'
          have h₃ := mul_neg_of_pos_of_neg (loss_n_pos L ha) hn
          linarith only [h₁, h₂, h₃, L.at_v]
        have hgeq : D.y h u = D.y g u := by
          linarith [(hfirst hgv).2]
        exact (not_lt_of_ge (htie hgeq hn.le)) hgv
      have hhz := hsecond h (loss_h_mem L) hhv hh
      have hgz : D.y g z < 1 / 2 := by
        by_cases hgv : 0 ≤ D.y g D.v
        · have h₀ := hsecond g (loss_g_mem L) hgv L.gp
          linarith
        · linarith
      exact ⟨hgz, hgz.le.trans hS, hhz⟩

private theorem positive_square_covered (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) {p q : Point d}
    (H : Reduced D p q) (B : Rounded D p q D.v)
    (hpos : ∃ r ∈ Active D.f p, 0 < D.y r D.v)
    {i j : Fin d} (hij : i ≠ j) (hfree : Free q = {i, j})
    (horder : distTo D.v q j ≤ distTo D.v q i) :
    Covered D w p := by
  let u := flip D.v i
  let z := flip D.v j
  let a := distTo D.v q i
  let b := distTo D.v q j
  have hu : Adj D.v u := ⟨i, rfl⟩
  have hz : Adj D.v z := ⟨j, rfl⟩
  have hi : i ∈ Free q := by simp [hfree]
  have hj : j ∈ Free q := by simp [hfree]
  have hufit : Fits q u := flip_fits B.fits hi
  have hzfit : Fits q z := flip_fits B.fits hj
  have ha : 0 < a := dist_pos_of_free H.cube D.v hi
  have hb : 0 < b := dist_pos_of_free H.cube D.v hj
  have hba : b ≤ a := horder
  have hab : a + b ≤ 1 := by
    dsimp [a, b]
    linarith [B.nearest i, B.nearest j]
  have hpair : ∀ r : Row,
      |D.y r u - D.y r D.v| + |D.y r z - D.y r D.v| ≤ 1 :=
    fun r => D.step_pair r D.v i j hij
  have hmix : ∀ r ∈ Active D.f p,
      (1 - a - b) * D.y r D.v + a * D.y r u + b * D.y r z ≤ 0 := by
    intro r hr
    have h := H.low r hr
    rw [square_expand D r B.fits hij hfree] at h
    exact h
  have hfirst : ∀ r ∈ Active D.f p, 0 < D.y r D.v →
      D.y r u ≤ D.S ∧ D.y r u ≤ 1 / 2 := by
    intro r hr hp
    have hgap : D.y r u - D.y r z ≤ 1 := by
      linarith only [hpair r, le_abs_self (D.y r u - D.y r D.v),
        neg_le_abs (D.y r z - D.y r D.v)]
    exact square_first_bound ha hb hba hab D.pos hp
      (D.min_corner r z) hgap (hmix r hr)
  have hreq : Active D.f p ⊆ Requests D u := by
    intro r hr
    apply (mem_requests D u r).mpr
    by_cases hv : D.y r D.v ≤ 0
    · exact Or.inl hv
    · have hv' := B.low r hr
      exact Or.inr ⟨by linarith,
        Or.inr ⟨(hfirst r hr (lt_of_not_ge hv)).2, hv'⟩⟩
  by_cases hs : Serves D w p u
  · exact ⟨u, adj_ne hu, H.fits hufit, hs⟩
  obtain ⟨g, hg, h, l, m, n, L⟩ :=
    loss_of_not_served D w hw hu (H.exterior u hufit) hreq hs
  have hcard : (Active D.f p).card = 3 := by
    have h₁ := H.few
    have h₂ := active_card D.f p
    have h₃ : (Free q).card = 2 := by simp [hfree, hij]
    omega
  have heq : Active D.f p = Requests D u := by
    apply Finset.eq_of_subset_of_card_le hreq
    rw [hcard]
    exact request_card D u
  have hmix' : ∀ r ∈ Requests D u,
      (1 - a - b) * D.y r D.v + a * D.y r u + b * D.y r z ≤ 0 := by
    rw [← heq]
    exact hmix
  have hneg := square_weight_negative L ha hb hba hab hmix'
  have hsecond : ∀ r ∈ Requests D u, 0 ≤ D.y r D.v →
      0 < D.y r u → D.y r z < 0 := by
    intro r hr hv hp
    exact square_other_negative ha hb hab hv hp (hmix' r hr)
  obtain ⟨hgz, hgS, hhz⟩ :=
    square_rescue L hneg (hfirst g hg) hsecond hpair
  have hez : Exterior D z := ⟨h, hhz.le⟩
  have hgzreq : g ∈ Requests D z := by
    apply (mem_requests D z g).mpr
    exact Or.inr ⟨by linarith [B.low g hg], Or.inl hgz⟩
  have hhzreq := nonpos_requested D hz hhz.le
  refine ⟨z, adj_ne hz, H.fits hzfit, ?_⟩
  intro r hr
  have hr' := hreq hr
  rw [L.rows] at hr'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
  rcases hr' with hra | hrg | hrh
  · subst r
    rcases (hw z).neighbor hz hez D.a (base_requested D z) with hgood | hbad
    · exact hgood
    · obtain ⟨_, _, _, _, L'⟩ := hbad
      exact (L'.ag rfl).elim
  · subst r
    rcases (hw z).neighbor hz hez g hgzreq with hgood | hbad
    · exact hgood
    · obtain ⟨_, _, _, _, L'⟩ := hbad
      rcases loss_large L' with hlarge | hlarge
      · exact (not_lt_of_ge hgS hlarge.2).elim
      · exact (not_lt_of_ge hlarge hgz).elim
  · subst r
    rcases (hw z).neighbor hz hez h hhzreq with hgood | hbad
    · exact hgood
    · obtain ⟨_, _, _, _, L'⟩ := hbad
      exact (not_lt_of_ge hhz.le L'.gp).elim

private theorem positive_covered (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) {p q : Point d}
    (H : Reduced D p q) (B : Rounded D p q D.v)
    (hpos : ∃ r ∈ Active D.f p, 0 < D.y r D.v) :
    Covered D w p := by
  have hne : (Free q).Nonempty := by
    obtain ⟨r, hr, hrp⟩ := hpos
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hex := expand_free D r B.fits
    rw [he, Finset.sum_empty] at hex
    linarith [H.low r hr]
  have hc := Finset.card_pos.mpr hne
  have hdim := H.dim
  by_cases h1 : (Free q).card = 1
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    exact positive_edge_covered D w hw H B hpos hi
  · have h2 : (Free q).card = 2 := by omega
    obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp h2
    rcases le_total (distTo D.v q j) (distTo D.v q i) with h | h
    · exact positive_square_covered D w hw H B hpos hij he h
    · have he' : Free q = {j, i} := by
        rw [he]
        ext k
        simp [or_comm]
      exact positive_square_covered D w hw H B hpos hij.symm he' h

private theorem all_covered (D : Setup d) (w : Corner d → Point d)
    (hw : ∀ b, Good D b (w b)) (p : Point d)
    (hp : p ∈ slabCubeBody D.f) :
    Covered D w p := by
  by_cases ha : (Active D.f p).Nonempty
  · obtain ⟨q, H⟩ := reduced_exists D p hp ha
    obtain ⟨b, B⟩ := rounded_exists D H
    by_cases he : b = D.v
    · subst b
      by_cases hn : ∀ r ∈ Active D.f p, D.y r D.v ≤ 0
      · exact nonpositive_covered D w hw hp (H.fits B.fits) hn
      · push_neg at hn
        exact positive_covered D w hw H B hn
    · exact retained_covered D w hw H B he
  · obtain ⟨b, hb, hfit⟩ := exists_fitting_other D hp
    exact ⟨b, hb, hfit, fun r hr => (ha ⟨r, hr⟩).elim⟩

private theorem slab_closed (f : Heights d) : IsClosed (slabCubeBody f) := by
  have he : slabCubeBody f =
      unitCube d ∩ ⋂ i : Fin 3, (f i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [slabCubeBody]
  rw [he]
  apply (isConvexBody_unitCube d).isClosed.inter
  apply isClosed_iInter
  intro i
  have hc : Continuous (f i) := by
    have hlin : Continuous (f i).linear := (f i).linear.continuous_of_finiteDimensional
    have heq : (fun x => f i x) = fun x => (f i).linear x + f i 0 := by
      funext x
      have h := affine_sub (f i) x 0
      rw [sub_zero] at h
      linarith
    change Continuous (fun x => f i x)
    rw [heq]
    exact hlin.add continuous_const
  exact isClosed_Icc.preimage hc

private theorem setup_lights (D : Setup d) :
    ∃ w : {v : Corner d // v ≠ D.v} → Point d,
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      Illuminates (slabCubeBody D.f) (Set.range w) := by
  choose w hw using good_exists D
  let W : {v : Corner d // v ≠ D.v} → Point d := fun v => w v.val
  refine ⟨W, fun v => (hw v.val).inward, ?_⟩
  intro p hp
  rw [intrinsicFrontier_eq_sdiff (slab_closed D.f)] at hp
  obtain ⟨b, hb, hfit, hs⟩ := all_covered D w hw p hp.1
  refine ⟨w b, ⟨⟨b, hb⟩, rfl⟩, ?_⟩
  apply slab_illuminatesBy_of_active D.f D.norm p hp.1 b hfit (w b) (hw b).inward
  intro i s hi
  exact hs (i, s) ((mem_active D.f p (i, s)).mpr hi)

private theorem omission (f : Heights d)
    (hNorm : IsNormalizedSlabCube f)
    (hlt1 : ∀ i j, |slabCoeff f i j| < 1)
    (hpair : ∀ i j k, j ≠ k → |slabCoeff f i j| + |slabCoeff f i k| ≤ 1)
    (hne : slabCubeBody f ≠ unitCube d)
    (v₀ : Corner d)
    (hmax : ∀ (v : Corner d) (i : Fin 3),
      unitIntervalDist (f i (cornerVec v)) ≤ peak f v₀) :
    ∃ w : {v : Corner d // v ≠ v₀} → Point d,
      (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w) := by
  have hpos := peak_pos f v₀ hmax hne
  obtain ⟨a, ha⟩ := peak_attained f v₀ hpos
  have hlower : ∀ r : Row, ∀ x ∈ unitCube d, -peak f v₀ ≤ height f r x := by
    intro r x hx
    obtain ⟨b, hb⟩ := affine_corner_min (height f r) x hx
    exact (height_lower_of_dist f r b (hmax b r.1)).trans hb
  let D : Setup d := ⟨f, hNorm, hlt1, hpair, v₀, a, peak f v₀, hpos, ha, hlower⟩
  exact setup_lights D

private theorem strict_of_omission (f : Heights d)
    (hNorm : IsNormalizedSlabCube f)
    (v₀ : Corner d)
    (w : {v : Corner d // v ≠ v₀} → Point d)
    (hw : Illuminates (slabCubeBody f) (Set.range w)) :
    illuminationNumber (slabCubeBody f) < 2 ^ d := by
  let I := {v : Corner d // v ≠ v₀}
  let V : Finset (Point d) := Finset.univ.image w
  have hV : Illuminates (slabCubeBody f) (V : Set (Point d)) := by
    have he : (V : Set (Point d)) = Set.range w := by
      ext x
      simp [V]
    rw [he]
    exact hw
  have hd := hNorm.1
  let i : Fin d := ⟨0, by omega⟩
  let u : I := ⟨flip v₀ i, flip_ne v₀ i⟩
  have hne : V.Nonempty :=
    ⟨w u, Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩⟩
  have hnum := illuminationNumber_le_of_illuminates_body hV hne
  have hcard : V.card ≤ Fintype.card I := by
    simpa [V, I] using
      (Finset.card_image_le (s := (Finset.univ : Finset I)) (f := w))
  have hlt : Fintype.card I < Fintype.card (Corner d) := by
    apply Fintype.card_lt_of_injective_not_surjective
      (fun u : I => u.val) (fun _ _ h => Subtype.ext h)
    intro h
    obtain ⟨u', hu'⟩ := h v₀
    exact u'.property hu'
  have hcube : Fintype.card (Corner d) = 2 ^ d := by
    simp [Corner, Fintype.card_fun]
  exact lt_of_le_of_lt (hnum.trans hcard) (hlt.trans_eq hcube)

end PairAux

/-- **Theorem 1.11(ii) (`\label{V:strict}`(ii), App. B):** Three slabs with `|a_{ij}| < 1` and
`|a_{ij}| + |a_{ik}| ≤ 1` (`j ≠ k`), including equality iff `K = C` and omission of any
maximizing-distance corner's orthant when `K ≠ C`. -/
theorem theorem_1_11_part_ii {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (hlt1 : ∀ i j, |slabCoeff f i j| < 1)
    (hpair : ∀ i j k, j ≠ k → |slabCoeff f i j| + |slabCoeff f i k| ≤ 1) :
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d ∧
    (illuminationNumber (slabCubeBody f) = 2 ^ d ↔ slabCubeBody f = unitCube d) ∧
    (slabCubeBody f ≠ unitCube d →
      ∀ v₀ : Fin d → Bool,
        (∀ (v : Fin d → Bool) (i : Fin 3),
          unitIntervalDist (f i (cornerVec v)) ≤
            max (unitIntervalDist (f 0 (cornerVec v₀)))
              (max (unitIntervalDist (f 1 (cornerVec v₀)))
                (unitIntervalDist (f 2 (cornerVec v₀))))) →
        ∃ w : {v : Fin d → Bool // v ≠ v₀} → (Fin d → ℝ),
          (∀ v, IsStrictlyInwardAtCorner v.1 (w v)) ∧
          Illuminates (slabCubeBody f) (Set.range w)) := by
  refine ⟨?_, ?_, PairAux.omission f hNorm hlt1 hpair⟩
  · by_cases he : slabCubeBody f = unitCube d
    · rw [he, illuminationNumber_unitCube]
    · obtain ⟨v₀, hv₀⟩ := PairAux.exists_peak f
      obtain ⟨w, _, hw⟩ := PairAux.omission f hNorm hlt1 hpair he v₀ hv₀
      exact (PairAux.strict_of_omission f hNorm v₀ w hw).le
  · constructor
    · intro h
      by_contra he
      obtain ⟨v₀, hv₀⟩ := PairAux.exists_peak f
      obtain ⟨w, _, hw⟩ := PairAux.omission f hNorm hlt1 hpair he v₀ hv₀
      exact (ne_of_lt (PairAux.strict_of_omission f hNorm v₀ w hw)) h
    · intro he
      rw [he, illuminationNumber_unitCube]

end SlabsIllumination
