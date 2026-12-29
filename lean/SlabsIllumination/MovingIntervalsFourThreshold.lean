-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.MovingIntervalsCore
import Mathlib.Tactic

/-!
# Family AAZ (Appendix E `AA:app`): Four Moving Intervals at the Spread Threshold (`Theorem 1.13(a)`)

Proves `theorem_1_13_part_a`: for a normalized moving-interval polytope with `m = 4` and inclusive
spreads `c_j ≤ min_i s_i`, `(H)` holds (`I(K) ≤ 2^d`, equality iff `IsParallelotope K`) and
`I(K) ≤ 2^d - ⌈h / 6 + f_0 / 8⌉`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open scoped Classical

private abbrev AAForms (d : ℕ) :=
  Fin 4 → (Fin d → ℝ) →ᵃ[ℝ] ℝ

private abbrev AAPoint (d : ℕ) := (Fin d → ℝ) × ℝ

private abbrev AACorner (d : ℕ) := Fin d → Bool

private abbrev AAReq := Finset (Fin 4) × Finset (Fin 4)

private abbrev AAChoice := Bool × Bool × Fin 4

private def aaReq {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (p : AAPoint d) : AAReq :=
  (Finset.univ.filter fun i => p.2 = L i p.1,
   Finset.univ.filter fun j => p.2 = L j p.1 + s j)

private def aaFrac {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < x i ∧ x i < 1

private def aaFace {d : ℕ} (x : Fin d → ℝ) (b : AACorner d) : Prop :=
  ∀ j, (x j = 0 → b j = false) ∧ (x j = 1 → b j = true)

private theorem aa_corner_of_no_frac {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (hf : (aaFrac x).card = 0) :
    ∃ b : AACorner d, aaFace x b ∧ cornerVec b = x := by
  let b : AACorner d := fun i => decide (x i = 1)
  refine ⟨b, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      simp [b, h]
    · intro h
      simp [b, h]
  · funext i
    by_cases h : x i = 1
    · simp [cornerVec, b, h]
    · have hz : x i = 0 := by
        by_contra hn
        have hi : i ∈ aaFrac x := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,
            lt_of_le_of_ne (hx i).1 (Ne.symm hn),
            lt_of_le_of_ne (hx i).2 h⟩
        have hpos := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      simp [cornerVec, b, hz]

private theorem aa_affine_mix {d : ℕ} (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (a b : ℝ) (x y : Fin d → ℝ) (hab : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have he (z : Fin d → ℝ) : f z = f.linear z + f 0 := by
    simpa [vadd_eq_add] using f.map_vadd (0 : Fin d → ℝ) z
  rw [he (a • x + b • y), he x, he y, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  rw [show b = 1 - a by linarith]
  ring

/-! ## Extending a tight set to a vertex -/

private theorem aa_maximal_tight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι]
    (K : Set E) (A : ι → E → ℝ)
    (hK : ∀ x, x ∈ K ↔ ∀ i, 0 ≤ A i x)
    (hA : ∀ i a b x y, a + b = (1 : ℝ) →
      A i (a • x + b • y) = a * A i x + b * A i y)
    (hsep : ∀ x y, (∀ i, A i y ≤ A i x) → y = x)
    (p : E) (hp : p ∈ K) :
    ∃ x, IsVertex K x ∧ ∀ i, A i p = 0 → A i x = 0 := by
  classical
  let mask (x : E) := Finset.univ.filter fun i => A i x = 0
  let S := (Finset.univ : Finset (Finset ι)).filter fun u =>
    mask p ⊆ u ∧ ∃ x ∈ K, mask x = u
  have hS : S.Nonempty := by
    refine ⟨mask p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact ⟨Finset.Subset.refl _, p, hp, rfl⟩
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨hsub, x, hx, hxu⟩ := (Finset.mem_filter.mp hu).2
  subst u
  have hxx := (hK x).mp hx
  have hterminal (y : E) (hy : ∀ i, A i x = 0 → A i y = 0) : y = x := by
    apply hsep x y
    intro j
    by_contra! hj
    let T := Finset.univ.filter fun i => A i x < A i y
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    let ratio (i : ι) := A i x / (A i y - A i x)
    obtain ⟨k, hk, hmin⟩ :=
      Finset.exists_min_image T ratio ⟨j, hjT⟩
    have hkt : A k x < A k y := (Finset.mem_filter.mp hk).2
    have hkx : 0 < A k x := by
      apply lt_of_le_of_ne (hxx k)
      intro he
      have hey := hy k he.symm
      linarith
    let t := ratio k
    have ht : 0 < t := div_pos hkx (sub_pos.mpr hkt)
    let z := (1 + t) • x + (-t) • y
    have hzt (i : ι) :
        A i z = A i x - t * (A i y - A i x) := by
      unfold z
      rw [hA i (1 + t) (-t) x y (by ring)]
      ring
    have hz : z ∈ K := by
      apply (hK z).mpr
      intro i
      rw [hzt]
      apply sub_nonneg.mpr
      by_cases hi : A i x < A i y
      · have him : i ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hh : t ≤ A i x / (A i y - A i x) := hmin i him
        exact (le_div_iff₀ (sub_pos.mpr hi)).mp hh
      · have hn := mul_nonpos_of_nonneg_of_nonpos ht.le
          (sub_nonpos.mpr (not_lt.mp hi))
        exact hn.trans (hxx i)
    have hmx : mask x ⊆ mask z := by
      intro i hi
      have hi0 : A i x = 0 := (Finset.mem_filter.mp hi).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hzt, hi0, hy i hi0]
      ring
    have hkz : k ∈ mask z := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hzt]
      change A k x - (A k x / (A k y - A k x)) * (A k y - A k x) = 0
      rw [div_mul_cancel₀ _ (sub_pos.mpr hkt).ne', sub_self]
    have hstrict : mask x ⊂ mask z := by
      refine ⟨hmx, ?_⟩
      intro h
      have he : A k x = 0 := (Finset.mem_filter.mp (h hkz)).2
      exact hkx.ne' he
    have hzS : mask z ∈ S := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hsub.trans hmx, z, hz, rfl⟩
    exact (not_lt_of_ge (hmax (mask z) hzS)) (Finset.card_lt_card hstrict)
  refine ⟨x, ?_, ?_⟩
  · refine ⟨hx, ?_⟩
    intro y hy z hz hseg
    obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
    have hboth (i : ι) (hi : A i x = 0) : A i y = 0 ∧ A i z = 0 := by
      have hiy := (hK y).mp hy i
      have hiz := (hK z).mp hz i
      rw [← he, hA i a b y z hab] at hi
      have hay := mul_nonneg ha.le hiy
      have hbz := mul_nonneg hb.le hiz
      constructor
      · have hzero : a * A i y = 0 := by linarith
        exact (mul_eq_zero.mp hzero).resolve_left ha.ne'
      · have hzero : b * A i z = 0 := by linarith
        exact (mul_eq_zero.mp hzero).resolve_left hb.ne'
    have ey := hterminal y (fun i hi => (hboth i hi).1)
    have ez := hterminal z (fun i hi => (hboth i hi).2)
    simp [ey, ez]
  · intro i hi
    have him : i ∈ mask p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact (Finset.mem_filter.mp (hsub him)).2

private def aaSlack {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ) :
    Bool × (Fin d ⊕ Fin 4) → AAPoint d → ℝ
  | (false, .inl i), p => p.1 i
  | (true, .inl i), p => 1 - p.1 i
  | (false, .inr i), p => p.2 - L i p.1
  | (true, .inr i), p => L i p.1 + s i - p.2

private theorem aa_tight_vertex {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (p : AAPoint d) (hp : p ∈ movingIntervalsBody L s) :
    ∃ x, IsVertex (movingIntervalsBody L s) x ∧
      (∀ b, aaFace x.1 b → aaFace p.1 b) ∧ aaReq L s p ≤ aaReq L s x := by
  have hK (x : AAPoint d) :
      x ∈ movingIntervalsBody L s ↔ ∀ i, 0 ≤ aaSlack L s i x := by
    constructor
    · intro hx
      rintro ⟨b, i⟩
      cases i with
      | inl j =>
        cases b
        · exact (hx.1 j).1
        · exact sub_nonneg.mpr (hx.1 j).2
      | inr j =>
        cases b
        · exact sub_nonneg.mpr (hx.2 j).1
        · exact sub_nonneg.mpr (hx.2 j).2
    · intro hx
      constructor
      · intro j
        exact ⟨hx (false, .inl j), sub_nonneg.mp (hx (true, .inl j))⟩
      · intro j
        exact ⟨sub_nonneg.mp (hx (false, .inr j)),
          sub_nonneg.mp (hx (true, .inr j))⟩
  have hA : ∀ i a b (x y : AAPoint d), a + b = (1 : ℝ) →
      aaSlack L s i (a • x + b • y) =
        a * aaSlack L s i x + b * aaSlack L s i y := by
    rintro ⟨sign, i⟩ a b x y hab
    cases i with
    | inl j =>
      cases sign
      · change a * x.1 j + b * y.1 j = a * x.1 j + b * y.1 j
        rfl
      · change 1 - (a * x.1 j + b * y.1 j) =
          a * (1 - x.1 j) + b * (1 - y.1 j)
        rw [show b = 1 - a by linarith]
        ring
    | inr j =>
      cases sign
      · change a * x.2 + b * y.2 - L j (a • x.1 + b • y.1) =
          a * (x.2 - L j x.1) + b * (y.2 - L j y.1)
        rw [aa_affine_mix (L j) a b x.1 y.1 hab]
        ring
      · change L j (a • x.1 + b • y.1) + s j - (a * x.2 + b * y.2) =
          a * (L j x.1 + s j - x.2) + b * (L j y.1 + s j - y.2)
        rw [aa_affine_mix (L j) a b x.1 y.1 hab]
        rw [show b = 1 - a by linarith]
        ring
  have hsep (x y : AAPoint d)
      (h : ∀ i, aaSlack L s i y ≤ aaSlack L s i x) : y = x := by
    have hb : y.1 = x.1 := by
      funext j
      have hlo := h (false, .inl j)
      have hhi := h (true, .inl j)
      change y.1 j ≤ x.1 j at hlo
      change 1 - y.1 j ≤ 1 - x.1 j at hhi
      linarith
    apply Prod.ext hb
    have hlo := h (false, .inr 0)
    have hhi := h (true, .inr 0)
    change y.2 - L 0 y.1 ≤ x.2 - L 0 x.1 at hlo
    change L 0 y.1 + s 0 - y.2 ≤ L 0 x.1 + s 0 - x.2 at hhi
    rw [hb] at hlo hhi
    linarith
  obtain ⟨x, hx, ht⟩ :=
    aa_maximal_tight (movingIntervalsBody L s) (aaSlack L s) hK hA hsep p hp
  refine ⟨x, hx, ?_, ?_⟩
  · intro b hb j
    constructor
    · intro hj
      exact (hb j).1 (ht (false, .inl j) hj)
    · intro hj
      have hh := ht (true, .inl j) (by
        change 1 - p.1 j = 0
        rw [hj, sub_self])
      change 1 - x.1 j = 0 at hh
      exact (hb j).2 (by linarith)
  · constructor
    · intro i hi
      have he : p.2 = L i p.1 := (Finset.mem_filter.mp hi).2
      have hh := ht (false, .inr i) (sub_eq_zero.mpr he)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp hh⟩
    · intro i hi
      have he : p.2 = L i p.1 + s i := (Finset.mem_filter.mp hi).2
      have hh := ht (true, .inr i) (sub_eq_zero.mpr he.symm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sub_eq_zero.mp hh).symm⟩

/-! ## Corner lists and their costs -/

private structure AAData where
  g : ℝ
  D : Fin 4 → ℝ
  E : Fin 4 → ℝ
  even : Bool

private def aaAt {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (b : AACorner d) : AAData where
  g := intervalGap L s (cornerVec b)
  D := fun i => intervalLowerSlack L i (cornerVec b)
  E := fun j => intervalUpperSlack L s j (cornerVec b)
  even := decide ((Finset.univ.filter fun j => b j = true).card % 2 = 0)

private def aaDouble (f : Fin 4 → ℝ) : Prop :=
  2 ≤ (Finset.univ.filter fun i => f i = 0).card

private def aaTied (a : AAData) : Bool :=
  decide (aaDouble a.D ∨ aaDouble a.E)

private def aaColor (a : AAData) : Fin 4 :=
  if a.even then
    Classical.choose
      (Finset.exists_min_image Finset.univ a.D ⟨0, Finset.mem_univ _⟩)
  else
    Classical.choose
      (Finset.exists_min_image Finset.univ a.E ⟨0, Finset.mem_univ _⟩)

private def aaWide (g x : ℝ) : Prop :=
  x < 1 ∨ (1 ≤ g ∧ x ≤ 1)

private def aaNarrow (g x : ℝ) : Prop :=
  (g < 1 ∧ x ≤ g) ∨ (g = 1 ∧ x < 1) ∨ (1 < g ∧ x ≤ 1)

private def aaPlus (a : AAData) : AAReq :=
  (Finset.univ.filter fun i => aaWide a.g (a.D i),
   Finset.univ.filter fun j => aaNarrow a.g (a.E j))

private def aaMinus (a : AAData) : AAReq :=
  (Finset.univ.filter fun i => aaNarrow a.g (a.D i),
   Finset.univ.filter fun j => aaWide a.g (a.E j))

private def aaPurePlus : AAReq := (Finset.univ, ∅)

private def aaPureMinus : AAReq := (∅, Finset.univ)

private def aaNested (a : AAData) : Prop :=
  aaPlus a ≤ aaMinus a ∨ aaMinus a ≤ aaPlus a

private def aaPick (a : AAData) : AAReq :=
  if aaMinus a ≤ aaPlus a then aaPlus a
  else if aaPlus a ≤ aaMinus a then aaMinus a
  else if 2 ≤ ((aaPlus a).2 ∩ (aaMinus a).2).card then aaPlus a
  else aaMinus a

private def aaExtra (a : AAData) : AAReq :=
  if aaDouble a.D then
    (Finset.univ.filter fun i => a.D i = 0,
     Finset.univ.filter fun j => a.E j ≤ 1)
  else
    (Finset.univ.filter fun i => a.D i ≤ 1,
     Finset.univ.filter fun j => a.E j = 0)

private def aaFlatLine (a : AAData) : AAReq :=
  if a.even then aaMinus a else aaPlus a

private def aaFlatPure (a : AAData) : AAReq :=
  if a.even then aaPurePlus else aaPureMinus

private def aaPrice (g : ℝ) (nested : Prop) (parity tied : Bool)
    (color : Fin 4) (second : Bool) (c : AAChoice) : ℕ :=
  if g < 0 then 2
  else if g = 0 then
    if second = false ∨ (parity = c.1 ∧ tied = c.2.1) then
      if c.2.2 = color then 1 else 2
    else 2
  else if nested then
    if parity = c.1 then 1 else if second = true then 3 else 2
  else if second = true ∧ parity = c.1 ∧ tied = c.2.1 then 1
  else 2

private def aaFee (a : AAData) (second : Bool) (c : AAChoice) : ℕ :=
  aaPrice a.g (aaNested a) a.even (aaTied a) (aaColor a) second c

private theorem aa_fee_pos (a : AAData) (second : Bool) (c : AAChoice) :
    1 ≤ aaFee a second c := by
  unfold aaFee aaPrice
  split_ifs <;> omega

private theorem aa_fee_open (a : AAData) (second : Bool) (c : AAChoice)
    (hg : a.g < 0) : aaFee a second c = 2 := by
  simp [aaFee, aaPrice, hg]

private inductive AAMenu where
  | one (r : AAReq)
  | two (r t : AAReq)
  | full

private def aaMenu (a : AAData) (n : ℕ) : AAMenu :=
  if a.g < 0 then .two aaPurePlus aaPureMinus
  else if a.g = 0 then
    if n = 1 then .one (aaFlatLine a)
    else .two (aaFlatLine a) (aaFlatPure a)
  else if n = 1 then .one (aaPick a)
  else if n = 3 then .full
  else if aaNested a then .two (aaPick a) (aaExtra a)
  else .two (aaPlus a) (aaMinus a)

private def aaSize : AAMenu → ℕ
  | .one _ => 1
  | .two _ _ => 2
  | .full => 3

private def aaFits (a : AAData) (r : AAReq) : Prop :=
  ∀ i ∈ r.1, ∀ j ∈ r.2, a.D i + a.E j < 1 + a.g

private def aaValid (a : AAData) : AAMenu → Prop
  | .one r => aaFits a r
  | .two r t => aaFits a r ∧ aaFits a t
  | .full => 0 ≤ a.g

private def aaAccept (a : AAData) (m : AAMenu) (q : AAReq) : Prop :=
  match m with
  | .one r => q ≤ r
  | .two r t => q ≤ r ∨ q ≤ t
  | .full =>
    ∃ r : AAReq, q ≤ r ∧ r.1.Nonempty ∧ r.2.Nonempty ∧ aaFits a r

private theorem aa_menu_size (a : AAData) (second : Bool) (c : AAChoice) :
    aaSize (aaMenu a (aaFee a second c)) ≤ aaFee a second c := by
  have hp := aa_fee_pos a second c
  by_cases hg : a.g < 0
  · simp [aaMenu, hg, aaSize, aa_fee_open a second c hg]
  · unfold aaMenu
    split_ifs <;> simp only [aaSize] <;> omega

private theorem aa_wide_narrow {g x y : ℝ}
    (hx : aaWide g x) (hy : aaNarrow g y) :
    x + y < 1 + g := by
  rcases hx with hx | ⟨hxg, hx⟩ <;>
    rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
    linarith

private theorem aa_plus_fits (a : AAData) : aaFits a (aaPlus a) := by
  intro i hi j hj
  exact aa_wide_narrow (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

private theorem aa_minus_fits (a : AAData) : aaFits a (aaMinus a) := by
  intro i hi j hj
  rw [add_comm (a.D i) (a.E j)]
  exact aa_wide_narrow (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2

private theorem aa_pick_fits (a : AAData) : aaFits a (aaPick a) := by
  unfold aaPick
  split_ifs <;> first | exact aa_plus_fits a | exact aa_minus_fits a

private theorem aa_extra_fits (a : AAData) (hg : 0 < a.g) :
    aaFits a (aaExtra a) := by
  unfold aaExtra
  split
  · intro i hi j hj
    have h1 : a.D i = 0 := (Finset.mem_filter.mp hi).2
    have h2 : a.E j ≤ 1 := (Finset.mem_filter.mp hj).2
    linarith
  · intro i hi j hj
    have h1 : a.D i ≤ 1 := (Finset.mem_filter.mp hi).2
    have h2 : a.E j = 0 := (Finset.mem_filter.mp hj).2
    linarith

private theorem aa_pure_plus_fits (a : AAData) : aaFits a aaPurePlus := by
  simp [aaFits, aaPurePlus]

private theorem aa_pure_minus_fits (a : AAData) : aaFits a aaPureMinus := by
  simp [aaFits, aaPureMinus]

private theorem aa_flat_line_fits (a : AAData) : aaFits a (aaFlatLine a) := by
  unfold aaFlatLine
  split
  · exact aa_minus_fits a
  · exact aa_plus_fits a

private theorem aa_flat_pure_fits (a : AAData) : aaFits a (aaFlatPure a) := by
  unfold aaFlatPure
  split
  · exact aa_pure_plus_fits a
  · exact aa_pure_minus_fits a

private theorem aa_menu_valid (a : AAData) (n : ℕ) :
    aaValid a (aaMenu a n) := by
  unfold aaMenu
  split
  · exact ⟨aa_pure_plus_fits a, aa_pure_minus_fits a⟩
  next hneg =>
    split
    · split
      · exact aa_flat_line_fits a
      · exact ⟨aa_flat_line_fits a, aa_flat_pure_fits a⟩
    next hzero =>
      have hg : 0 < a.g := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hzero)
      split
      · exact aa_pick_fits a
      · split
        · exact hg.le
        · split
          · exact ⟨aa_pick_fits a, aa_extra_fits a hg⟩
          · exact ⟨aa_plus_fits a, aa_minus_fits a⟩

private theorem aa_price_sum (g : ℝ) (nested : Prop) (p t : Bool) (k : Fin 4) :
    (∑ c : AAChoice, aaPrice g nested p t k false c) +
      2 * (∑ c : AAChoice, aaPrice g nested p t k true c) +
      (if 0 < g then 8 else 0) + (if g = 0 then 6 else 0) = 96 := by
  have hcolor : (∑ i : Fin 4, if i = k then 1 else 2 : ℕ) = 7 := by
    have h :
        (∑ i : Fin 4, if i = k then 1 else 2 : ℕ) +
          (∑ i : Fin 4, if i = k then 1 else 0 : ℕ) =
          ∑ _i : Fin 4, (2 : ℕ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = k <;> simp [hi]
    simp at h
    omega
  rcases lt_trichotomy g 0 with hg | hg | hg
  · simp [aaPrice, hg, hg.ne, not_lt.mpr hg.le, AAChoice]
  · subst g
    cases p <;> cases t <;>
      simp [aaPrice, AAChoice, Fintype.sum_prod_type, Fintype.sum_bool, hcolor]
  · by_cases hn : nested
    · cases p <;> cases t <;>
        simp [aaPrice, AAChoice, Fintype.sum_prod_type, Fintype.sum_bool,
          hg, hg.ne', not_lt.mpr hg.le, hn]
    · cases p <;> cases t <;>
        simp [aaPrice, AAChoice, Fintype.sum_prod_type, Fintype.sum_bool,
          hg, hg.ne', not_lt.mpr hg.le, hn]

private theorem aa_fee_sum (a : AAData) :
    (∑ c : AAChoice, aaFee a false c) +
      2 * (∑ c : AAChoice, aaFee a true c) +
      (if 0 < a.g then 8 else 0) + (if a.g = 0 then 6 else 0) = 96 := by
  exact aa_price_sum a.g (aaNested a) a.even (aaTied a) (aaColor a)

/-! ## Realizing the lists by directions -/

private theorem aa_serves_mono {d : ℕ} (L : AAForms d) (b : AACorner d)
    {q r : AAReq} {w : AAPoint d} (hqr : q ≤ r)
    (h : ServesIntervalReqs L b r.1 r.2 w) :
    ServesIntervalReqs L b q.1 q.2 w := by
  exact ⟨h.1, fun i hi => h.2.1 i (hqr.1 hi),
    fun j hj => h.2.2 j (hqr.2 hj)⟩

private theorem aa_pure_directions {d : ℕ} (L : AAForms d) (b : AACorner d) :
    (∃ w : AAPoint d, ServesIntervalReqs L b aaPurePlus.1 aaPurePlus.2 w) ∧
    (∃ w : AAPoint d, ServesIntervalReqs L b aaPureMinus.1 aaPureMinus.2 w) := by
  let u : Fin d → ℝ := fun i => if b i then -1 else 1
  have hu : IsStrictlyInwardAtCorner b u := by
    intro i
    cases h : b i <;> simp [u, h]
  let f := fun i : Fin 4 => (L i).linear u
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  constructor
  · refine ⟨(u, f i + 1), hu, ?_, ?_⟩
    · intro k _
      change f k < f i + 1
      linarith [hi k (Finset.mem_univ k)]
    · simp [aaPurePlus]
  · refine ⟨(u, f j - 1), hu, ?_, ?_⟩
    · simp [aaPureMinus]
    · intro k _
      change f j - 1 < f k
      linarith [hj k (Finset.mem_univ k)]

private theorem aa_fits_compat {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (b : AACorner d) (r : AAReq) (h : aaFits (aaAt L s b) r) :
    ∀ i ∈ r.1, ∀ j ∈ r.2, L j (cornerVec b) + s j - L i (cornerVec b) < 1 := by
  intro i hi j hj
  have hh := h i hi j hj
  simp only [aaAt, intervalLowerSlack, intervalUpperSlack, intervalGap] at hh
  linarith only [hh]

private theorem aa_full_directions {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (b : AACorner d) (hg : 0 ≤ (aaAt L s b).g) :
    ∃ W : Finset (AAPoint d), W.card ≤ 3 ∧
      ∀ q : AAReq, aaAccept (aaAt L s b) .full q →
        ∃ w ∈ W, ServesIntervalReqs L b q.1 q.2 w := by
  obtain ⟨W, hcard, hW⟩ := lemma_AA_compat L s hNorm hmin b hg
  refine ⟨W, hcard, ?_⟩
  intro q hq
  obtain ⟨r, hqr, hr1, hr2, hfit⟩ := hq
  obtain ⟨w, hw, hs⟩ :=
    hW r.1 r.2 hr1 hr2 (aa_fits_compat L s b r hfit)
  exact ⟨w, hw, aa_serves_mono L b hqr hs⟩

private theorem aa_one_direction {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (b : AACorner d) (r : AAReq) (hfit : aaFits (aaAt L s b) r)
    (hcross : r.1.Nonempty → r.2.Nonempty → 0 ≤ (aaAt L s b).g) :
    ∃ w : AAPoint d, ServesIntervalReqs L b r.1 r.2 w := by
  by_cases hi : r.1.Nonempty
  · by_cases hj : r.2.Nonempty
    · obtain ⟨W, _, hW⟩ := aa_full_directions L s hNorm hmin b (hcross hi hj)
      obtain ⟨w, _, hw⟩ := hW r ⟨r, le_rfl, hi, hj, hfit⟩
      exact ⟨w, hw⟩
    · obtain ⟨w, hw⟩ := (aa_pure_directions L b).1
      refine ⟨w, aa_serves_mono L b (r := aaPurePlus) ?_ hw⟩
      exact ⟨Finset.subset_univ _, by simp [aaPurePlus,
        Finset.not_nonempty_iff_eq_empty.mp hj]⟩
  · obtain ⟨w, hw⟩ := (aa_pure_directions L b).2
    refine ⟨w, aa_serves_mono L b (r := aaPureMinus) ?_ hw⟩
    exact ⟨by simp [aaPureMinus, Finset.not_nonempty_iff_eq_empty.mp hi],
      Finset.subset_univ _⟩

private theorem aa_realize_crossed {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (b : AACorner d) (hg : 0 ≤ (aaAt L s b).g)
    (m : AAMenu) (hm : aaValid (aaAt L s b) m) :
    ∃ W : Finset (AAPoint d), W.card ≤ aaSize m ∧
      ∀ q : AAReq, aaAccept (aaAt L s b) m q →
        ∃ w ∈ W, ServesIntervalReqs L b q.1 q.2 w := by
  cases m with
  | one r =>
    obtain ⟨w, hw⟩ :=
      aa_one_direction L s hNorm hmin b r hm (fun _ _ => hg)
    refine ⟨{w}, by simp [aaSize], ?_⟩
    intro q hq
    exact ⟨w, Finset.mem_singleton_self _, aa_serves_mono L b hq hw⟩
  | two r t =>
    obtain ⟨w, hw⟩ :=
      aa_one_direction L s hNorm hmin b r hm.1 (fun _ _ => hg)
    obtain ⟨v, hv⟩ :=
      aa_one_direction L s hNorm hmin b t hm.2 (fun _ _ => hg)
    refine ⟨{w, v}, ?_, ?_⟩
    · have h := Finset.card_insert_le w ({v} : Finset (AAPoint d))
      simpa [aaSize] using h
    · intro q hq
      rcases hq with hq | hq
      · exact ⟨w, by simp, aa_serves_mono L b hq hw⟩
      · exact ⟨v, by simp, aa_serves_mono L b hq hv⟩
  | full =>
    exact aa_full_directions L s hNorm hmin b hg

private theorem aa_realize {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (second : Bool) (c : AAChoice) (b : AACorner d) :
    ∃ W : Finset (AAPoint d), W.card ≤ aaFee (aaAt L s b) second c ∧
      ∀ q : AAReq, aaAccept (aaAt L s b)
        (aaMenu (aaAt L s b) (aaFee (aaAt L s b) second c)) q →
        ∃ w ∈ W, ServesIntervalReqs L b q.1 q.2 w := by
  let a := aaAt L s b
  by_cases hg : a.g < 0
  · obtain ⟨⟨w, hw⟩, ⟨v, hv⟩⟩ := aa_pure_directions L b
    refine ⟨{w, v}, ?_, ?_⟩
    · change ({w, v} : Finset (AAPoint d)).card ≤ aaFee a second c
      rw [aa_fee_open a second c hg]
      simpa using Finset.card_insert_le w ({v} : Finset (AAPoint d))
    · intro q hq
      change aaAccept a (aaMenu a (aaFee a second c)) q at hq
      simp only [aaMenu, if_pos hg, aaAccept] at hq
      rcases hq with hq | hq
      · exact ⟨w, by simp, aa_serves_mono L b hq hw⟩
      · exact ⟨v, by simp, aa_serves_mono L b hq hv⟩
  · obtain ⟨W, hW, hserve⟩ :=
      aa_realize_crossed L s hNorm hmin b (not_lt.mp hg)
        (aaMenu a (aaFee a second c)) (aa_menu_valid a _)
    exact ⟨W, hW.trans (aa_menu_size a second c), hserve⟩

/-! ## Requests at corners and on small faces -/

private def aaHit {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (second : Bool) (c : AAChoice) (x : Fin d → ℝ) (r : AAReq) : Prop :=
  ∃ b : AACorner d, aaFace x b ∧
    aaAccept (aaAt L s b) (aaMenu (aaAt L s b) (aaFee (aaAt L s b) second c)) r

private theorem aa_accept_extreme (a : AAData) (n : ℕ) (r : AAReq)
    (hg : 0 ≤ a.g) (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hD : ∀ i ∈ r.1, a.D i = 0)
    (hE : ∀ j ∈ r.2, a.E j = 0) :
    aaAccept a (aaMenu a n) r := by
  have hw : aaWide a.g 0 := Or.inl zero_lt_one
  have hn : aaNarrow a.g 0 := by
    rcases lt_trichotomy a.g 1 with h | h | h
    · exact Or.inl ⟨h, hg⟩
    · exact Or.inr (Or.inl ⟨h, zero_lt_one⟩)
    · exact Or.inr (Or.inr ⟨h, zero_le_one⟩)
  have hp : r ≤ aaPlus a := by
    constructor
    · intro i h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hD i h]; exact hw⟩
    · intro j h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hE j h]; exact hn⟩
  have hm : r ≤ aaMinus a := by
    constructor
    · intro i h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hD i h]; exact hn⟩
    · intro j h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hE j h]; exact hw⟩
  have hflat : r ≤ aaFlatLine a := by
    unfold aaFlatLine
    split <;> assumption
  have hpick : r ≤ aaPick a := by
    unfold aaPick
    split_ifs <;> assumption
  have hfit : aaFits a r := by
    intro i hii j hjj
    rw [hD i hii, hE j hjj]
    linarith
  unfold aaMenu
  rw [if_neg (not_lt.mpr hg)]
  split
  · split
    · exact hflat
    · exact Or.inl hflat
  · split
    · exact hpick
    · split
      · exact ⟨r, le_rfl, hi, hj, hfit⟩
      · split
        · exact Or.inl hpick
        · exact Or.inl hp

private theorem aa_pure_open {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (p : AAPoint d) (hp : p ∈ movingIntervalsBody L s)
    (hpure : ¬(aaReq L s p).1.Nonempty ∨ ¬(aaReq L s p).2.Nonempty) :
    intervalGap L s p.1 < 0 := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun k => L k p.1) ⟨0, Finset.mem_univ _⟩
  obtain ⟨j, hj, hmin⟩ :=
    Finset.exists_min_image Finset.univ (fun k => L k p.1 + s k)
      ⟨0, Finset.mem_univ _⟩
  have ha :
      Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun k => L k p.1) ≤ L i p.1 := by
    apply Finset.sup'_le
    exact hmax
  have hb :
      L j p.1 + s j ≤
        Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun k => L k p.1 + s k) := by
    apply Finset.le_inf'
    exact hmin
  have hlt : L i p.1 < L j p.1 + s j := by
    apply lt_of_le_of_ne ((hp.2 i).1.trans (hp.2 j).2)
    intro he
    have h1 : p.2 = L i p.1 := by linarith [(hp.2 i).1, (hp.2 j).2]
    have h2 : p.2 = L j p.1 + s j := h1.trans he
    rcases hpure with h | h
    · exact h ⟨i, Finset.mem_filter.mpr ⟨hi, h1⟩⟩
    · exact h ⟨j, Finset.mem_filter.mpr ⟨hj, h2⟩⟩
  unfold intervalGap
  exact sub_neg.mpr (lt_of_le_of_lt ha (hlt.trans_le hb))

private theorem aa_pure_fixed {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (second : Bool) (c : AAChoice) (p : AAPoint d)
    (hp : p ∈ movingIntervalsBody L s)
    (hpure : ¬(aaReq L s p).1.Nonempty ∨ ¬(aaReq L s p).2.Nonempty)
    (hf : (aaFrac p.1).card = 0) :
    aaHit L s second c p.1 (aaReq L s p) := by
  obtain ⟨b, hb, he⟩ := aa_corner_of_no_frac p.1 hp.1 hf
  refine ⟨b, hb, ?_⟩
  have hg : (aaAt L s b).g < 0 := by
    change intervalGap L s (cornerVec b) < 0
    rw [he]
    exact aa_pure_open L s p hp hpure
  simp only [aaMenu, if_pos hg, aaAccept]
  rcases hpure with h | h
  · right
    exact ⟨by simp [aaPureMinus, Finset.not_nonempty_iff_eq_empty.mp h],
      Finset.subset_univ _⟩
  · left
    exact ⟨Finset.subset_univ _,
      by simp [aaPurePlus, Finset.not_nonempty_iff_eq_empty.mp h]⟩

private theorem aa_mixed_fixed {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (second : Bool) (c : AAChoice) (q : Fin d → ℝ) (r : AAReq)
    (hq : q ∈ unitCube d) (hf : (aaFrac q).card = 0)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hD : ∀ i ∈ r.1, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ r.2, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q) :
    aaHit L s second c q r := by
  obtain ⟨b, hb, he⟩ := aa_corner_of_no_frac q hq hf
  refine ⟨b, hb, ?_⟩
  apply aa_accept_extreme _ _ _ _ hi hj
  · intro i hii
    change intervalLowerSlack L i (cornerVec b) = 0
    rw [he]
    exact hD i hii
  · intro j hjj
    change intervalUpperSlack L s j (cornerVec b) = 0
    rw [he]
    exact hE j hjj
  · change 0 ≤ intervalGap L s (cornerVec b)
    rw [he]
    exact hg

private theorem aa_face_of_agree {d : ℕ} (x q : Fin d → ℝ)
    (he : ∀ j, j ∉ aaFrac x → q j = x j)
    (b : AACorner d) (hb : aaFace q b) : aaFace x b := by
  intro j
  constructor
  · intro hj
    have hn : j ∉ aaFrac x := by simp [aaFrac, hj]
    exact (hb j).1 ((he j hn).trans hj)
  · intro hj
    have hn : j ∉ aaFrac x := by simp [aaFrac, hj]
    exact (hb j).2 ((he j hn).trans hj)

private def aaDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ j, |y j - x j|

private theorem aa_slope_bound {d : ℕ} (L : AAForms d)
    (hLe : ∀ j, intervalSpread L j ≤ 1) (i k : Fin 4) (j : Fin d) :
    |intervalSlope L i j - intervalSlope L k j| ≤ 1 := by
  have hi := Finset.le_sup' (fun r => intervalSlope L r j)
    (Finset.mem_univ i)
  have hk := Finset.le_sup' (fun r => intervalSlope L r j)
    (Finset.mem_univ k)
  have hi' := Finset.inf'_le (fun r => intervalSlope L r j)
    (Finset.mem_univ i)
  have hk' := Finset.inf'_le (fun r => intervalSlope L r j)
    (Finset.mem_univ k)
  have hh := hLe j
  unfold intervalSpread at hh
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem aa_affine_displacement {d : ℕ} (L : AAForms d)
    (i : Fin 4) (x y : Fin d → ℝ) :
    L i y = L i x + ∑ j, (y j - x j) * intervalSlope L i j := by
  let u : Fin d → (Fin d → ℝ) :=
    fun j => (y j - x j) • Pi.single j (1 : ℝ)
  have hu : (∑ j, u j) = y - x := by
    funext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [u]
    · intro j _ hj
      simp [u, Pi.single_apply, hj, Ne.symm hj]
    · simp
  calc
    L i y = L i ((∑ j, u j) + x) := by rw [hu, sub_add_cancel]
    _ = (L i).linear (∑ j, u j) + L i x := by
      simpa only [vadd_eq_add] using (L i).map_vadd x (∑ j, u j)
    _ = _ := by
      rw [add_comm]
      simp only [u, map_sum, map_smul, smul_eq_mul, intervalSlope]

private theorem aa_gain {d : ℕ} (L : AAForms d)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (i k : Fin 4) (x y : Fin d → ℝ) :
    L i y - L k y ≤ L i x - L k x + aaDist x y := by
  have hsum :
      (∑ j, (y j - x j) * intervalSlope L i j) -
        (∑ j, (y j - x j) * intervalSlope L k j) ≤ aaDist x y := by
    rw [← Finset.sum_sub_distrib]
    unfold aaDist
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_sub]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (aa_slope_bound L hLe i k j)
  linarith only [hsum, aa_affine_displacement L i x y,
    aa_affine_displacement L k x y]

private theorem aa_slack_bound {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (x y : Fin d → ℝ) (i : Fin 4) :
    intervalLowerSlack L i y ≤ intervalLowerSlack L i x + aaDist x y ∧
    intervalUpperSlack L s i y ≤ intervalUpperSlack L s i x + aaDist x y := by
  constructor
  · unfold intervalLowerSlack
    apply sub_le_iff_le_add.mpr
    apply Finset.sup'_le
    intro k hk
    have h := Finset.le_sup' (fun r => L r x) hk
    linarith only [h, aa_gain L hLe k i x y]
  · unfold intervalUpperSlack
    have h :
        L i y + s i -
          (L i x + s i -
            Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun k => L k x + s k) +
            aaDist x y) ≤
          Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun k => L k y + s k) := by
      apply Finset.le_inf'
      intro k hk
      have hh := Finset.inf'_le (fun r => L r x + s r) hk
      linarith only [hh, aa_gain L hLe i k x y]
    linarith only [h]

private theorem aa_slack_nonneg {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (x : Fin d → ℝ) (i : Fin 4) :
    0 ≤ intervalLowerSlack L i x ∧ 0 ≤ intervalUpperSlack L s i x := by
  exact ⟨sub_nonneg.mpr (Finset.le_sup' (fun k => L k x) (Finset.mem_univ i)),
    sub_nonneg.mpr (Finset.inf'_le (fun k => L k x + s k) (Finset.mem_univ i))⟩

private theorem aa_tight_slacks {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (p : AAPoint d) (hp : p ∈ movingIntervalsBody L s) :
    (∀ i ∈ (aaReq L s p).1, intervalLowerSlack L i p.1 = 0) ∧
    (∀ j ∈ (aaReq L s p).2, intervalUpperSlack L s j p.1 = 0) := by
  constructor
  · intro i hi
    have he : p.2 = L i p.1 := (Finset.mem_filter.mp hi).2
    apply le_antisymm _ (aa_slack_nonneg L s p.1 i).1
    unfold intervalLowerSlack
    apply sub_nonpos.mpr
    apply Finset.sup'_le
    intro k _
    exact (hp.2 k).1.trans he.le
  · intro j hj
    have he : p.2 = L j p.1 + s j := (Finset.mem_filter.mp hj).2
    apply le_antisymm _ (aa_slack_nonneg L s p.1 j).2
    unfold intervalUpperSlack
    apply sub_nonpos.mpr
    apply Finset.le_inf'
    intro k _
    exact he.ge.trans (hp.2 k).2

private def aaSmall (a : AAData) (r : AAReq) : Prop :=
  (∀ i ∈ r.1, a.D i < 1) ∧ (∀ j ∈ r.2, a.E j < 1)

private theorem aa_small_of_close {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (x : Fin d → ℝ) (r : AAReq)
    (hD : ∀ i ∈ r.1, intervalLowerSlack L i x = 0)
    (hE : ∀ j ∈ r.2, intervalUpperSlack L s j x = 0)
    (b : AACorner d) (hb : aaDist x (cornerVec b) < 1) :
    aaSmall (aaAt L s b) r := by
  constructor
  · intro i hi
    change intervalLowerSlack L i (cornerVec b) < 1
    have hh := (aa_slack_bound L s hLe x (cornerVec b) i).1
    rw [hD i hi, zero_add] at hh
    exact hh.trans_lt hb
  · intro j hj
    change intervalUpperSlack L s j (cornerVec b) < 1
    have hh := (aa_slack_bound L s hLe x (cornerVec b) j).2
    rw [hE j hj, zero_add] at hh
    exact hh.trans_lt hb

private structure AARegular (a : AAData) : Prop where
  nonnegD : ∀ i, 0 ≤ a.D i
  nonnegE : ∀ j, 0 ≤ a.E j
  zeroD : ∃ i, a.D i = 0
  zeroE : ∃ j, a.E j = 0

private theorem aa_regular {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (b : AACorner d) : AARegular (aaAt L s b) := by
  let x := cornerVec b
  refine ⟨fun i => (aa_slack_nonneg L s x i).1,
    fun j => (aa_slack_nonneg L s x j).2, ?_, ?_⟩
  · obtain ⟨i, hi, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun k => L k x)
        ⟨0, Finset.mem_univ _⟩
    refine ⟨i, ?_⟩
    change intervalLowerSlack L i x = 0
    apply le_antisymm _ (aa_slack_nonneg L s x i).1
    unfold intervalLowerSlack
    apply sub_nonpos.mpr
    apply Finset.sup'_le
    exact hmax
  · obtain ⟨j, hj, hmin⟩ :=
      Finset.exists_min_image Finset.univ (fun k => L k x + s k)
        ⟨0, Finset.mem_univ _⟩
    refine ⟨j, ?_⟩
    change intervalUpperSlack L s j x = 0
    apply le_antisymm _ (aa_slack_nonneg L s x j).2
    unfold intervalUpperSlack
    apply sub_nonpos.mpr
    apply Finset.le_inf'
    exact hmin

private theorem aa_narrow_zero {g : ℝ} (hg : 0 ≤ g) : aaNarrow g 0 := by
  rcases lt_trichotomy g 1 with h | h | h
  · exact Or.inl ⟨h, hg⟩
  · exact Or.inr (Or.inl ⟨h, zero_lt_one⟩)
  · exact Or.inr (Or.inr ⟨h, zero_le_one⟩)

private theorem aa_narrow_of_small {g x : ℝ} (hx : x < 1) (h : x ≤ g) :
    aaNarrow g x := by
  rcases lt_trichotomy g 1 with hg | hg | hg
  · exact Or.inl ⟨hg, h⟩
  · exact Or.inr (Or.inl ⟨hg, hx⟩)
  · exact Or.inr (Or.inr ⟨hg, hx.le⟩)

private theorem aa_nested_pick (a : AAData) (hn : aaNested a) :
    aaPlus a ≤ aaPick a ∧ aaMinus a ≤ aaPick a := by
  by_cases hm : aaMinus a ≤ aaPlus a
  · rw [aaPick, if_pos hm]
    exact ⟨le_rfl, hm⟩
  · have hp : aaPlus a ≤ aaMinus a := hn.resolve_right hm
    rw [aaPick, if_neg hm, if_pos hp]
    exact ⟨hp, le_rfl⟩

private theorem aa_full_line (a : AAData) (ha : AARegular a)
    (hg : 0 ≤ a.g) (r : AAReq)
    (hline : r ≤ aaPlus a ∨ r ≤ aaMinus a) :
    aaAccept a .full r := by
  obtain ⟨i, hi⟩ := ha.zeroD
  obtain ⟨j, hj⟩ := ha.zeroE
  have hwi : aaWide a.g (a.D i) := by
    rw [hi]
    exact Or.inl zero_lt_one
  have hwj : aaWide a.g (a.E j) := by
    rw [hj]
    exact Or.inl zero_lt_one
  have hni : aaNarrow a.g (a.D i) := by
    rw [hi]
    exact aa_narrow_zero hg
  have hnj : aaNarrow a.g (a.E j) := by
    rw [hj]
    exact aa_narrow_zero hg
  rcases hline with h | h
  · exact ⟨aaPlus a, h,
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩⟩,
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnj⟩⟩,
      aa_plus_fits a⟩
  · exact ⟨aaMinus a, h,
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hni⟩⟩,
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩⟩,
      aa_minus_fits a⟩

private theorem aa_positive_line (a : AAData) (ha : AARegular a)
    (hg : 0 < a.g) (n : ℕ) (r : AAReq)
    (hline : r ≤ aaPlus a ∨ r ≤ aaMinus a)
    (hone : n = 1 → ¬aaNested a → r ≤ aaPlus a ∧ r ≤ aaMinus a) :
    aaAccept a (aaMenu a n) r := by
  have hnested (hn : aaNested a) : r ≤ aaPick a := by
    obtain ⟨hp, hm⟩ := aa_nested_pick a hn
    exact hline.elim (fun h => h.trans hp) (fun h => h.trans hm)
  unfold aaMenu
  rw [if_neg (not_lt.mpr hg.le), if_neg hg.ne']
  split
  next h =>
    change r ≤ aaPick a
    by_cases hn : aaNested a
    · exact hnested hn
    · obtain ⟨hp, hm⟩ := hone h hn
      unfold aaPick
      split_ifs <;> assumption
  next =>
    split
    · exact aa_full_line a ha hg.le r hline
    · split
      next hn => exact Or.inl (hnested hn)
      next => exact hline

private def aaStable (a : AAData) (second : Bool) (c : AAChoice) : Prop :=
  second = false ∨ a.even ≠ c.1

private theorem aa_stable_line (a : AAData) (ha : AARegular a)
    (hg : 0 < a.g) (second : Bool) (c : AAChoice)
    (hs : aaStable a second c) (r : AAReq)
    (hline : r ≤ aaPlus a ∨ r ≤ aaMinus a) :
    aaAccept a (aaMenu a (aaFee a second c)) r := by
  apply aa_positive_line a ha hg _ r hline
  intro hfee hn
  rcases hs with hs | hs
  · simp [aaFee, aaPrice, not_lt.mpr hg.le, hg.ne', hn, hs] at hfee
  · simp [aaFee, aaPrice, not_lt.mpr hg.le, hg.ne', hn, hs] at hfee

private theorem aa_pure_lists (r : AAReq)
    (hpure : ¬r.1.Nonempty ∨ ¬r.2.Nonempty) :
    r ≤ aaPurePlus ∨ r ≤ aaPureMinus := by
  rcases hpure with h | h
  · right
    exact ⟨by simp [aaPureMinus, Finset.not_nonempty_iff_eq_empty.mp h],
      Finset.subset_univ _⟩
  · left
    exact ⟨Finset.subset_univ _,
      by simp [aaPurePlus, Finset.not_nonempty_iff_eq_empty.mp h]⟩

private theorem aa_open_accept (a : AAData) (n : ℕ) (r : AAReq)
    (hg : a.g < 0) (hpure : ¬r.1.Nonempty ∨ ¬r.2.Nonempty) :
    aaAccept a (aaMenu a n) r := by
  rw [aaMenu, if_pos hg]
  exact aa_pure_lists r hpure

private def aaSafeParity (second : Bool) (c : AAChoice) (r : AAReq) : Bool :=
  if second then !c.1 else decide (¬r.1.Nonempty)

private theorem aa_pure_safe (a : AAData) (ha : AARegular a)
    (second : Bool) (c : AAChoice) (r : AAReq)
    (hpure : ¬r.1.Nonempty ∨ ¬r.2.Nonempty)
    (hsmall : aaSmall a r)
    (hpar : a.even = aaSafeParity second c r) :
    aaAccept a (aaMenu a (aaFee a second c)) r := by
  have hs : aaStable a second c := by
    cases second
    · exact Or.inl rfl
    · right
      simp [aaSafeParity] at hpar
      rw [hpar]
      cases c.1 <;> decide
  have hp (he : ¬r.2.Nonempty) : r ≤ aaPlus a := by
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hsmall.1 i hi)⟩
    · intro j hj
      exact (he ⟨j, hj⟩).elim
  have hm (he : ¬r.1.Nonempty) : r ≤ aaMinus a := by
    constructor
    · intro i hi
      exact (he ⟨i, hi⟩).elim
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hsmall.2 j hj)⟩
  rcases lt_trichotomy a.g 0 with hg | hg | hg
  · exact aa_open_accept a _ r hg hpure
  · rw [aaMenu, if_neg (not_lt.mpr hg.ge), if_pos hg]
    split
    next hfee =>
      have hfirst : second = false := by
        cases second
        · rfl
        · have hne : a.even ≠ c.1 := hs.resolve_left (by decide)
          simp [aaFee, aaPrice, hg, hne] at hfee
      rw [hfirst] at hpar
      by_cases hi : r.1.Nonempty
      · have hj := hpure.resolve_left (not_not.mpr hi)
        have hev : a.even = false := by
          simpa [aaSafeParity, hi] using hpar
        change r ≤ aaFlatLine a
        rw [aaFlatLine, if_neg (by simp [hev])]
        exact hp hj
      · have hev : a.even = true := by
          simpa [aaSafeParity, hi] using hpar
        change r ≤ aaFlatLine a
        rw [aaFlatLine, if_pos hev]
        exact hm hi
    next =>
      change r ≤ aaFlatLine a ∨ r ≤ aaFlatPure a
      cases hev : a.even
      · simp only [aaFlatLine, aaFlatPure, hev, Bool.false_eq_true, if_false]
        rcases hpure with hi | hj
        · exact Or.inr ⟨by simp [aaPureMinus,
            Finset.not_nonempty_iff_eq_empty.mp hi], Finset.subset_univ _⟩
        · exact Or.inl (hp hj)
      · simp only [aaFlatLine, aaFlatPure, hev, if_true]
        rcases hpure with hi | hj
        · exact Or.inl (hm hi)
        · exact Or.inr ⟨Finset.subset_univ _,
            by simp [aaPurePlus, Finset.not_nonempty_iff_eq_empty.mp hj]⟩
  · apply aa_stable_line a ha hg second c hs r
    exact hpure.elim (fun hi => Or.inr (hm hi)) (fun hj => Or.inl (hp hj))

private theorem aa_face_value {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (b : AACorner d) (hb : aaFace x b)
    (j : Fin d) (hj : j ∉ aaFrac x) :
    cornerVec b j = x j := by
  by_cases h0 : x j = 0
  · simp [cornerVec, (hb j).1 h0, h0]
  have h1 : x j = 1 := by
    by_contra hn
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_le_of_ne (hx j).1 (Ne.symm h0), lt_of_le_of_ne (hx j).2 hn⟩)
  simp [cornerVec, (hb j).2 h1, h1]

private theorem aa_dist_face {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (b : AACorner d) (hb : aaFace x b) :
    aaDist x (cornerVec b) = ∑ j ∈ aaFrac x, |cornerVec b j - x j| := by
  unfold aaDist
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [aa_face_value x hx b hb j hj, sub_self, abs_zero]

private def aaEnd {d : ℕ} (x : Fin d → ℝ) (k : Fin d) (z : Bool) :
    AACorner d :=
  fun j => if j = k then z else decide (1 / 2 < x j)

private theorem aa_end_face {d : ℕ} (x : Fin d → ℝ)
    (k : Fin d) (hk : k ∈ aaFrac x) (z : Bool) :
    aaFace x (aaEnd x k z) := by
  have hk' := (Finset.mem_filter.mp hk).2
  intro j
  by_cases hj : j = k
  · subst j
    exact ⟨fun he => (hk'.1.ne' he).elim, fun he => (hk'.2.ne he).elim⟩
  · constructor
    · intro he
      norm_num [aaEnd, hj, he]
    · intro he
      norm_num [aaEnd, hj, he]

private theorem aa_end_parity {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (x : Fin d → ℝ) (k : Fin d) :
    (aaAt L s (aaEnd x k false)).even ≠
      (aaAt L s (aaEnd x k true)).even := by
  let S := Finset.univ.filter fun j => aaEnd x k false j = true
  have hk : k ∉ S := by simp [S, aaEnd]
  have he :
      (Finset.univ.filter fun j => aaEnd x k true j = true) = insert k S := by
    ext j
    by_cases hj : j = k
    · simp [hj, aaEnd]
    · simp [S, aaEnd, hj]
  change decide (S.card % 2 = 0) ≠
    decide ((Finset.univ.filter fun j => aaEnd x k true j = true).card % 2 = 0)
  rw [he, Finset.card_insert_of_notMem hk]
  by_cases h : S.card % 2 = 0
  · have hn : (S.card + 1) % 2 ≠ 0 := by omega
    simp [h, hn]
  · have hh : (S.card + 1) % 2 = 0 := by omega
    simp [h, hh]

private theorem aa_bool_choice (u v z : Bool) (h : u ≠ v) :
    u = z ∨ v = z := by
  cases u <;> cases v <;> cases z <;> simp_all

private theorem aa_pure_near_pair {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice) (p : AAPoint d)
    (hp : p ∈ movingIntervalsBody L s)
    (hpure : ¬(aaReq L s p).1.Nonempty ∨ ¬(aaReq L s p).2.Nonempty)
    (k : Fin d) (hk : k ∈ aaFrac p.1)
    (hd : ∀ z : Bool, aaDist p.1 (cornerVec (aaEnd p.1 k z)) < 1) :
    aaHit L s second c p.1 (aaReq L s p) := by
  obtain ⟨hD, hE⟩ := aa_tight_slacks L s p hp
  have hgood (z : Bool)
      (hz : (aaAt L s (aaEnd p.1 k z)).even =
        aaSafeParity second c (aaReq L s p)) :
      aaHit L s second c p.1 (aaReq L s p) := by
    refine ⟨aaEnd p.1 k z, aa_end_face p.1 k hk z, ?_⟩
    exact aa_pure_safe _ (aa_regular L s _) second c _ hpure
      (aa_small_of_close L s hLe p.1 _ hD hE _ (hd z)) hz
  rcases aa_bool_choice _ _ (aaSafeParity second c (aaReq L s p))
      (aa_end_parity L s p.1 k) with h | h
  · exact hgood false h
  · exact hgood true h

private theorem aa_edge_dist {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (k : Fin d) (hf : aaFrac x = {k})
    (z : Bool) :
    aaDist x (cornerVec (aaEnd x k z)) < 1 := by
  have hk : k ∈ aaFrac x := by simp [hf]
  have ht := (Finset.mem_filter.mp hk).2
  rw [aa_dist_face x hx _ (aa_end_face x k hk z), hf, Finset.sum_singleton]
  cases z
  · simp only [cornerVec, aaEnd, if_true, Bool.false_eq_true, if_false,
      zero_sub, abs_neg, abs_of_pos ht.1]
    exact ht.2
  · simp only [cornerVec, aaEnd, if_true, abs_of_pos (sub_pos.mpr ht.2)]
    linarith [ht.1]

private theorem aa_edge_mix {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (k : Fin d) (hf : aaFrac x = {k}) :
    (1 - x k) • cornerVec (aaEnd x k false) +
      x k • cornerVec (aaEnd x k true) = x := by
  have hk : k ∈ aaFrac x := by simp [hf]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = k
  · subst j
    simp [cornerVec, aaEnd]
  · have hn : j ∉ aaFrac x := by simp [hf, hj]
    rw [aa_face_value x hx _ (aa_end_face x k hk false) j hn,
      aa_face_value x hx _ (aa_end_face x k hk true) j hn]
    ring

private def aaRad (t : ℝ) : ℝ := min t (1 - t)

private theorem aa_end_other {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (j k : Fin d) (hjk : j ≠ k) (z : Bool) :
    |cornerVec (aaEnd x k z) j - x j| = aaRad (x j) := by
  have h0 := (hx j).1
  have h1 := (hx j).2
  by_cases h : 1 / 2 < x j
  · have hh : 1 - x j ≤ x j := by linarith
    simp only [cornerVec, aaEnd, if_neg hjk, decide_eq_true_eq, if_pos h,
      aaRad, min_eq_right hh, abs_of_nonneg (sub_nonneg.mpr h1)]
  · have hh : x j ≤ 1 - x j := by linarith
    simp only [cornerVec, aaEnd, if_neg hjk, decide_eq_true_eq, if_neg h,
      aaRad, min_eq_left hh, zero_sub, abs_neg, abs_of_nonneg h0]

private theorem aa_square_dist {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (j k : Fin d) (hjk : j ≠ k)
    (hf : aaFrac x = {j, k}) (hjk' : aaRad (x j) < aaRad (x k))
    (z : Bool) :
    aaDist x (cornerVec (aaEnd x k z)) < 1 := by
  have hk : k ∈ aaFrac x := by simp [hf]
  have hk0 := (hx k).1
  have hk1 := (hx k).2
  rw [aa_dist_face x hx _ (aa_end_face x k hk z), hf,
    Finset.sum_insert (by simp [hjk]), Finset.sum_singleton,
    aa_end_other x hx j k hjk z]
  have h0 : aaRad (x j) < x k := hjk'.trans_le (min_le_left _ _)
  have h1 : aaRad (x j) < 1 - x k := hjk'.trans_le (min_le_right _ _)
  cases z
  · simp only [cornerVec, aaEnd, if_true, Bool.false_eq_true, if_false,
      zero_sub, abs_neg, abs_of_nonneg hk0]
    linarith
  · simp only [cornerVec, aaEnd, if_true, abs_of_nonneg (sub_nonneg.mpr hk1)]
    linarith

private def aaSide (e : Bool) (a : AAData) : Fin 4 → ℝ :=
  if e then a.D else a.E

private def aaOnly (e : Bool) (R : Finset (Fin 4)) : AAReq :=
  if e then (R, ∅) else (∅, R)

private def aaGoodParity (second : Bool) (c : AAChoice) (e : Bool) : Bool :=
  if second then !c.1 else !e

private structure AABlocked (s : Fin 4 → ℝ) (e : Bool) (R : Finset (Fin 4))
    (second : Bool) (c : AAChoice) (a : AAData) : Prop where
  cross : 0 ≤ a.g
  nonneg : ∀ i, 0 ≤ aaSide e a i
  otherNonneg : ∀ i, 0 ≤ aaSide (!e) a i
  zero : ∃ i, aaSide e a i = 0
  otherZero : ∃ i, aaSide (!e) a i = 0
  length : ∀ i, 1 + a.g ≤ aaSide e a i + aaSide (!e) a i
  miss : ∃ i ∈ R, 0 < aaSide e a i
  lost : (∀ i ∈ R, aaSide e a i < 1) →
    a.even ≠ aaGoodParity second c e ∧
    (a.g = 0 → a.even = e) ∧
    (second = false → a.g = 0) ∧
    (second = true → aaTied a = c.2.1)
  color : a.g = 0 → a.even = e →
    aaSide e a c.2.2 = 0 ∧ a.even ≠ aaGoodParity second c e

private theorem aa_side_regular (e : Bool) (a : AAData) (ha : AARegular a) :
    (∀ i, 0 ≤ aaSide e a i) ∧ ∃ i, aaSide e a i = 0 := by
  cases e
  · exact ⟨ha.nonnegE, ha.zeroE⟩
  · exact ⟨ha.nonnegD, ha.zeroD⟩

private theorem aa_side_color (e : Bool) (a : AAData) (ha : AARegular a)
    (he : a.even = e) : aaSide e a (aaColor a) = 0 := by
  cases e
  · obtain ⟨i, hi⟩ := ha.zeroE
    have hm := Classical.choose_spec
      (Finset.exists_min_image Finset.univ a.E ⟨0, Finset.mem_univ _⟩)
    simp only [aaSide, aaColor, he, Bool.false_eq_true, if_false]
    exact le_antisymm ((hm.2 i (Finset.mem_univ _)).trans hi.le) (ha.nonnegE _)
  · obtain ⟨i, hi⟩ := ha.zeroD
    have hm := Classical.choose_spec
      (Finset.exists_min_image Finset.univ a.D ⟨0, Finset.mem_univ _⟩)
    simp only [aaSide, aaColor, he, if_true]
    exact le_antisymm ((hm.2 i (Finset.mem_univ _)).trans hi.le) (ha.nonnegD _)

private theorem aa_only_pure (e : Bool) (R : Finset (Fin 4)) :
    ¬(aaOnly e R).1.Nonempty ∨ ¬(aaOnly e R).2.Nonempty := by
  cases e <;> simp [aaOnly]

private theorem aa_only_wide (a : AAData) (e : Bool) (R : Finset (Fin 4))
    (h : ∀ i ∈ R, aaSide e a i < 1) :
    aaOnly e R ≤ (if e then aaPlus a else aaMinus a) := by
  cases e
  · refine ⟨by simp [aaOnly], ?_⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h i hi)⟩
  · refine ⟨?_, by simp [aaOnly]⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (h i hi)⟩

private theorem aa_only_zero (a : AAData) (ha : AARegular a)
    (e : Bool) (R : Finset (Fin 4)) (n : ℕ)
    (hg : 0 ≤ a.g) (h : ∀ i ∈ R, aaSide e a i = 0) :
    aaAccept a (aaMenu a n) (aaOnly e R) := by
  have hw := aa_only_wide a e R (fun i hi => by rw [h i hi]; exact zero_lt_one)
  have hn : aaOnly e R ≤ (if e then aaMinus a else aaPlus a) := by
    cases e
    · refine ⟨by simp [aaOnly], ?_⟩
      intro i hi
      have he : a.E i = 0 := h i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [he]
        exact aa_narrow_zero hg⟩
    · refine ⟨?_, by simp [aaOnly]⟩
      intro i hi
      have he : a.D i = 0 := h i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [he]
        exact aa_narrow_zero hg⟩
  have hboth : aaOnly e R ≤ aaPlus a ∧ aaOnly e R ≤ aaMinus a := by
    cases e
    · exact ⟨hn, hw⟩
    · exact ⟨hw, hn⟩
  rcases eq_or_lt_of_le hg with hz | hp
  · have hf : aaOnly e R ≤ aaFlatLine a := by
      unfold aaFlatLine
      split
      · exact hboth.2
      · exact hboth.1
    rw [aaMenu, if_neg (not_lt.mpr hg), if_pos hz.symm]
    split
    · exact hf
    · exact Or.inl hf
  · exact aa_positive_line a ha hp n _ (Or.inl hboth.1) (fun _ _ => hboth)

private theorem aa_flat_deleted (a : AAData) (e : Bool) (R : Finset (Fin 4))
    (second : Bool) (c : AAChoice) (hg : a.g = 0) (he : a.even = e)
    (hbad : ¬aaAccept a (aaMenu a (aaFee a second c)) (aaOnly e R)) :
    c.2.2 = aaColor a ∧ (second = false ∨ (a.even = c.1 ∧ aaTied a = c.2.1)) := by
  have hfee : aaFee a second c = 1 := by
    by_contra hn
    apply hbad
    rw [aaMenu, if_neg (not_lt.mpr hg.ge), if_pos hg, if_neg hn]
    right
    cases e <;> simp [aaFlatPure, he, aaOnly, aaPurePlus, aaPureMinus]
  unfold aaFee aaPrice at hfee
  rw [if_neg (not_lt.mpr hg.ge), if_pos hg] at hfee
  split at hfee
  next h =>
    split at hfee
    next hh => exact ⟨hh, h⟩
    next => contradiction
  next => contradiction

private theorem aa_blocked_lost (a : AAData) (ha : AARegular a)
    (e : Bool) (R : Finset (Fin 4)) (hR : R.Nonempty)
    (second : Bool) (c : AAChoice) (hg : 0 ≤ a.g)
    (hbad : ¬aaAccept a (aaMenu a (aaFee a second c)) (aaOnly e R))
    (hsmall : ∀ i ∈ R, aaSide e a i < 1) :
    a.even ≠ aaGoodParity second c e ∧
    (a.g = 0 → a.even = e) ∧
    (second = false → a.g = 0) ∧
    (second = true → aaTied a = c.2.1) := by
  have hpar : a.even ≠ aaGoodParity second c e := by
    intro he
    apply hbad
    apply aa_pure_safe a ha second c _ (aa_only_pure e R)
    · cases e <;> simpa [aaSmall, aaOnly, aaSide] using hsmall
    · rw [he]
      cases second <;> cases e <;>
        simp [aaGoodParity, aaSafeParity, aaOnly, hR]
  have hw := aa_only_wide a e R hsmall
  refine ⟨hpar, ?_⟩
  rcases eq_or_lt_of_le hg with hz | hp
  · have he : a.even = e := by
      by_contra hn
      have hl : aaOnly e R ≤ aaFlatLine a := by
        cases e <;> cases hev : a.even <;>
          simp [aaFlatLine, hev] at hn hw ⊢ <;> assumption
      apply hbad
      rw [aaMenu, if_neg (not_lt.mpr hg), if_pos hz.symm]
      split
      · exact hl
      · exact Or.inl hl
    have hd := (aa_flat_deleted a e R second c hz.symm he hbad).2
    refine ⟨fun _ => he, fun _ => hz.symm, ?_⟩
    intro hs
    exact (hd.resolve_left (by simp [hs])).2
  · have hl : aaOnly e R ≤ aaPlus a ∨ aaOnly e R ≤ aaMinus a := by
      cases e
      · exact Or.inr hw
      · exact Or.inl hw
    have hsel : second = true ∧ a.even = c.1 ∧ aaTied a = c.2.1 := by
      by_contra hn
      apply hbad
      apply aa_positive_line a ha hp _ _ hl
      intro hfee hnest
      simp [aaFee, aaPrice, not_lt.mpr hp.le, hp.ne', hnest] at hfee
      exact (hn hfee).elim
    exact ⟨fun h => (hp.ne' h).elim,
      fun hs => (Bool.false_ne_true (hs.symm.trans hsel.1)).elim,
      fun _ => hsel.2.2⟩

private theorem aa_blocked {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1)
    (e : Bool) (R : Finset (Fin 4)) (hR : R.Nonempty)
    (second : Bool) (c : AAChoice) (b : AACorner d)
    (hbad : ¬aaAccept (aaAt L s b)
      (aaMenu (aaAt L s b) (aaFee (aaAt L s b) second c)) (aaOnly e R)) :
    AABlocked s e R second c (aaAt L s b) := by
  let a := aaAt L s b
  have ha : AARegular a := aa_regular L s b
  have hg : 0 ≤ a.g := by
    by_contra! hn
    exact hbad (aa_open_accept a _ _ hn (aa_only_pure e R))
  obtain ⟨hn, hz⟩ := aa_side_regular e a ha
  obtain ⟨hn', hz'⟩ := aa_side_regular (!e) a ha
  refine ⟨hg, hn, hn', hz, hz', ?_, ?_,
    aa_blocked_lost a ha e R hR second c hg hbad, ?_⟩
  · intro i
    have hs : 1 ≤ s i := by
      rw [← hmin]
      exact Finset.inf'_le s (Finset.mem_univ i)
    cases e <;>
      simp only [aaSide, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        if_true, if_false, aaAt, intervalLowerSlack, intervalUpperSlack,
        intervalGap] <;> linarith only [hs]
  · by_contra! hh
    exact hbad (aa_only_zero a ha e R _ hg
      (fun i hi => le_antisymm (hh i hi) (hn i)))
  · intro hzero he
    obtain ⟨hc, hd⟩ := aa_flat_deleted a e R second c hzero he hbad
    constructor
    · rw [hc]
      exact aa_side_color e a ha he
    · change a.even ≠ aaGoodParity second c e
      rcases hd with hs | ⟨hp, _⟩
      · rw [hs, he]
        cases e <;> simp [aaGoodParity]
      · cases second
        · rw [he]
          cases e <;> simp [aaGoodParity]
        · rw [hp]
          simp [aaGoodParity]

private def aaTurn {d : ℕ} (b : AACorner d) (k : Fin d) : AACorner d :=
  fun j => if j = k then !b k else b j

private theorem aa_turn_face {d : ℕ} (x : Fin d → ℝ) (b : AACorner d)
    (hb : aaFace x b) (k : Fin d) (hk : k ∈ aaFrac x) :
    aaFace x (aaTurn b k) := by
  intro j
  by_cases hj : j = k
  · subst j
    have ht := (Finset.mem_filter.mp hk).2
    exact ⟨fun h => (ht.1.ne' h).elim, fun h => (ht.2.ne h).elim⟩
  · simpa only [aaTurn, if_neg hj] using hb j

private theorem aa_turn_dist {d : ℕ} (b : AACorner d) (k : Fin d) :
    aaDist (cornerVec b) (cornerVec (aaTurn b k)) = 1 := by
  unfold aaDist
  rw [Finset.sum_eq_single k]
  · cases h : b k <;> simp [aaTurn, cornerVec, h]
  · intro j _ hj
    simp [aaTurn, cornerVec, hj]
  · simp

private theorem aa_turn_parity {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (b : AACorner d) (k : Fin d) :
    (aaAt L s (aaTurn b k)).even ≠ (aaAt L s b).even := by
  let S := Finset.univ.filter fun j => b j = true
  let T := Finset.univ.filter fun j => aaTurn b k j = true
  change decide (T.card % 2 = 0) ≠ decide (S.card % 2 = 0)
  have hcard : T.card = S.card + 1 ∨ S.card = T.card + 1 := by
    cases h : b k
    · left
      have hk : k ∉ S := by simp [S, h]
      have he : T = insert k S := by
        ext j
        by_cases hj : j = k
        · simp [T, aaTurn, hj, h]
        · simp [T, S, aaTurn, hj]
      rw [he, Finset.card_insert_of_notMem hk]
    · right
      have hk : k ∉ T := by simp [T, aaTurn, h]
      have he : S = insert k T := by
        ext j
        by_cases hj : j = k
        · simp [S, hj, h]
        · simp [T, S, aaTurn, hj]
      rw [he, Finset.card_insert_of_notMem hk]
  by_cases ht : T.card % 2 = 0
  · have hs : S.card % 2 ≠ 0 := by omega
    simp [ht, hs]
  · have hs : S.card % 2 = 0 := by omega
    simp [ht, hs]

private theorem aa_side_diff {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (e : Bool) (b : AACorner d) (i l : Fin 4) :
    aaSide e (aaAt L s b) i - aaSide e (aaAt L s b) l =
      if e then L l (cornerVec b) - L i (cornerVec b)
      else L i (cornerVec b) + s i - (L l (cornerVec b) + s l) := by
  cases e <;>
    simp only [aaSide, aaAt, intervalLowerSlack, intervalUpperSlack,
      Bool.false_eq_true, if_false, if_true] <;> ring

private theorem aa_side_step {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (e : Bool) (b : AACorner d) (k : Fin d) (i l : Fin 4) :
    |(aaSide e (aaAt L s (aaTurn b k)) i - aaSide e (aaAt L s (aaTurn b k)) l) -
      (aaSide e (aaAt L s b) i - aaSide e (aaAt L s b) l)| ≤ 1 := by
  have h1 := aa_gain L hLe i l (cornerVec b) (cornerVec (aaTurn b k))
  have h2 := aa_gain L hLe l i (cornerVec b) (cornerVec (aaTurn b k))
  rw [aa_turn_dist] at h1 h2
  rw [aa_side_diff, aa_side_diff]
  cases e <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    apply abs_le.mpr <;> constructor <;> linarith

private theorem aa_diag_mix {d : ℕ} (x : Fin d → ℝ) (hx : x ∈ unitCube d)
    (j k : Fin d) (hjk : j ≠ k) (hf : aaFrac x = {j, k})
    (hdiag : aaRad (x j) = aaRad (x k))
    (z : Bool) (hd : 1 ≤ aaDist x (cornerVec (aaEnd x k z))) :
    (1 - aaRad (x j)) • cornerVec (aaTurn (aaEnd x k z) k) +
      aaRad (x j) • cornerVec (aaTurn (aaEnd x k z) j) = x := by
  let b := aaEnd x k z
  let t := aaRad (x j)
  have hk : k ∈ aaFrac x := by simp [hf]
  have hb : aaFace x b := aa_end_face x k hk z
  have hjdist : |cornerVec b j - x j| = t := aa_end_other x hx j k hjk z
  change 1 ≤ aaDist x (cornerVec b) at hd
  rw [aa_dist_face x hx b hb, hf, Finset.sum_insert (by simp [hjk]),
    Finset.sum_singleton, hjdist] at hd
  have ht0 : t ≤ x k := hdiag.le.trans (min_le_left _ _)
  have ht1 : t ≤ 1 - x k := hdiag.le.trans (min_le_right _ _)
  change (1 - t) • cornerVec (aaTurn b k) + t • cornerVec (aaTurn b j) = x
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlj : l = j
  · subst l
    cases h : b j <;>
      simp [cornerVec, aaTurn, hjk, h, abs_of_nonneg (hx j).1,
        abs_of_nonneg (sub_nonneg.mpr (hx j).2)] at hjdist ⊢ <;> linarith
  by_cases hlk : l = k
  · subst l
    cases h : b k <;>
      simp [cornerVec, aaTurn, hjk.symm, h, abs_of_nonneg (hx k).1,
        abs_of_nonneg (sub_nonneg.mpr (hx k).2)] at hd ⊢ <;> linarith
  · have hn : l ∉ aaFrac x := by simp [hf, hlj, hlk]
    have h1 : cornerVec (aaTurn b k) l = cornerVec b l := by
      simp [cornerVec, aaTurn, hlk]
    have h2 : cornerVec (aaTurn b j) l = cornerVec b l := by
      simp [cornerVec, aaTurn, hlj]
    rw [h1, h2, aa_face_value x hx b hb l hn]
    ring

private theorem aa_diag_interpolate {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (p : AAPoint d) (hp : p ∈ movingIntervalsBody L s)
    (e : Bool) (R : Finset (Fin 4)) (hr : aaReq L s p = aaOnly e R)
    (a b : AACorner d) (t : ℝ)
    (hmix : (1 - t) • cornerVec a + t • cornerVec b = p.1)
    (i : Fin 4) (hi : i ∈ R) (l : Fin 4) :
    let u := aaSide e (aaAt L s a) i - aaSide e (aaAt L s a) l
    let v := aaSide e (aaAt L s b) i - aaSide e (aaAt L s b) l
    (1 - t) * u + t * v ≤ 0 ∧ ((1 - t) * u + t * v = 0 ↔ l ∈ R) := by
  have hrow (m : Fin 4) :
      (1 - t) * L m (cornerVec a) + t * L m (cornerVec b) = L m p.1 := by
    rw [← aa_affine_mix (L m) (1 - t) t _ _ (by ring), hmix]
  dsimp only
  rw [aa_side_diff, aa_side_diff]
  cases e
  · have he : (aaReq L s p).2 = R := congrArg Prod.snd hr
    have hmem (m : Fin 4) : m ∈ R ↔ p.2 = L m p.1 + s m := by
      rw [← he]
      simp [aaReq]
    have hi' := (hmem i).mp hi
    simp only [Bool.false_eq_true, if_false]
    rw [hmem l]
    constructor
    · linarith only [hrow i, hrow l, hi', (hp.2 l).2]
    · constructor <;> intro h <;> linarith only [hrow i, hrow l, hi', h]
  · have he : (aaReq L s p).1 = R := congrArg Prod.fst hr
    have hmem (m : Fin 4) : m ∈ R ↔ p.2 = L m p.1 := by
      rw [← he]
      simp [aaReq]
    have hi' := (hmem i).mp hi
    simp only [if_true]
    rw [hmem l]
    constructor
    · linarith only [hrow i, hrow l, hi', (hp.2 l).1]
    · constructor <;> intro h <;> linarith only [hrow i, hrow l, hi', h]

private theorem aa_weight_zero {t u v : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : (1 - t) * u + t * v ≤ 0) :
    u = 0 ∧ v = 0 := by
  have ha := mul_nonneg (sub_nonneg.mpr ht'.le) hu
  have hb := mul_nonneg ht.le hv
  have he : (1 - t) * u = 0 := by linarith
  have hf : t * v = 0 := by linarith
  exact ⟨(mul_eq_zero.mp he).resolve_left (sub_pos.mpr ht').ne',
    (mul_eq_zero.mp hf).resolve_left ht.ne'⟩

private theorem aa_double_of_two (f : Fin 4 → ℝ) (i k : Fin 4)
    (hne : i ≠ k) (hi : f i = 0) (hk : f k = 0) : aaDouble f := by
  have hs : ({i, k} : Finset (Fin 4)) ⊆
      Finset.univ.filter fun l => f l = 0 := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [hi, hk]
  have hcard := Finset.card_le_card hs
  simpa [aaDouble, hne] using hcard

private theorem aa_not_double (f : Fin 4 → ℝ) (i : Fin 4)
    (h : ∀ l, f l = 0 → l = i) : ¬aaDouble f := by
  have hs : (Finset.univ.filter fun l => f l = 0) ⊆ ({i} : Finset (Fin 4)) := by
    intro l hl
    exact Finset.mem_singleton.mpr (h l (Finset.mem_filter.mp hl).2)
  have hcard := Finset.card_le_card hs
  rw [Finset.card_singleton] at hcard
  unfold aaDouble
  omega

private theorem aa_side_tied (a : AAData) (e : Bool) :
    aaTied a = true ↔ aaDouble (aaSide e a) ∨ aaDouble (aaSide (!e) a) := by
  cases e <;> simp [aaTied, aaSide, or_comm]

private theorem aa_diag_tied (s : Fin 4 → ℝ) (e : Bool) (R : Finset (Fin 4))
    (second : Bool) (c : AAChoice) (a : AAData)
    (ha : AABlocked s e R second c a)
    (i k m l : Fin 4) (hne : i ≠ k) (hl : l ∉ R)
    (hrows : ∀ z ∈ R, z = i ∨ z = k ∨ z = m)
    (hall : ∀ z, z ∈ R ∨ z = l)
    (heq : aaSide e a i = aaSide e a k)
    (hsmall : ∀ z ∈ R, aaSide e a z < 1) :
    (aaTied a = true ↔ aaSide e a i < aaSide e a m) ∧
      aaSide e a i ≠ aaSide e a m := by
  let X := aaSide e a
  let Y := aaSide (!e) a
  have hy (z : Fin 4) (hz : Y z = 0) : z = l := by
    rcases hall z with hr | he
    · have hs : X z < 1 := hsmall z hr
      have hb : 1 + a.g ≤ X z + Y z := ha.length z
      linarith [ha.cross]
    · exact he
  obtain ⟨y, hy0⟩ := ha.otherZero
  have hyl : Y l = 0 := by
    rw [← hy y hy0]
    exact hy0
  have hxl : 1 ≤ X l := by
    have hb : 1 + a.g ≤ X l + Y l := ha.length l
    linarith [ha.cross]
  obtain ⟨z, hz⟩ := ha.zero
  have hzr : z ∈ R := by
    rcases hall z with h | h
    · exact h
    · have hh : X z = 0 := hz
      rw [h] at hh
      linarith
  have hzero : X i = 0 ∨ X m = 0 := by
    rcases hrows z hzr with h | h | h
    · subst z
      exact Or.inl hz
    · subst z
      exact Or.inl (heq.trans hz)
    · subst z
      exact Or.inr hz
  have hne' : X i ≠ X m := by
    intro h
    have hi : X i = 0 := hzero.elim id (fun hm => h.trans hm)
    obtain ⟨w, hw, hwpos⟩ := ha.miss
    have hw' : 0 < X w := hwpos
    have hk : X k = 0 := heq.symm.trans hi
    have hm : X m = 0 := h.symm.trans hi
    rcases hrows w hw with hw | hw | hw <;> rw [hw] at hw' <;> linarith
  refine ⟨?_, hne'⟩
  rw [aa_side_tied a e]
  change aaDouble X ∨ aaDouble Y ↔ X i < X m
  constructor
  · intro hd
    have hdx := hd.resolve_right (aa_not_double Y l hy)
    by_contra! h
    have hpos : 0 < X i := lt_of_le_of_lt (ha.nonneg m)
      (lt_of_le_of_ne h (Ne.symm hne'))
    apply aa_not_double X m _ hdx
    intro w hw
    rcases hall w with hwr | hwl
    · rcases hrows w hwr with hwi | hwk | hwm
      · rw [hwi] at hw
        exact (hpos.ne' hw).elim
      · rw [hwk] at hw
        exact (hpos.ne' (heq.trans hw)).elim
      · exact hwm
    · rw [hwl] at hw
      linarith
  · intro h
    have hi : X i = 0 := by
      rcases hzero with hi | hm
      · exact hi
      · linarith [show 0 ≤ X i from ha.nonneg i]
    exact Or.inl (aa_double_of_two X i k hne hi (heq.symm.trans hi))

private theorem aa_diag_three_rows (R : Finset (Fin 4)) (hR : 3 ≤ R.card)
    (hne : R ≠ Finset.univ) (i k : Fin 4) (hi : i ∈ R) (hk : k ∈ R)
    (hik : i ≠ k) :
    ∃ m ∈ R, ∃ l ∉ R,
      (∀ z ∈ R, z = i ∨ z = k ∨ z = m) ∧ (∀ z, z ∈ R ∨ z = l) := by
  have hlt : R.card < 4 := by
    by_contra! h
    apply hne
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa using h
  have hex : ∃ m ∈ R, m ≠ i ∧ m ≠ k := by
    by_contra! h
    have hs : R ⊆ ({i, k} : Finset (Fin 4)) := by
      intro m hm
      by_cases hmi : m = i
      · simp [hmi]
      · simp [h m hm hmi]
    have hh := Finset.card_le_card hs
    simp [hik] at hh
    omega
  obtain ⟨m, hm, hmi, hmk⟩ := hex
  have hex' : ∃ l, l ∉ R := by
    by_contra! h
    exact hne (Finset.eq_univ_of_forall h)
  obtain ⟨l, hl⟩ := hex'
  have hset : ({i, k, m} : Finset (Fin 4)) = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hi
      · exact hk
      · exact hm
    · simp [hik, hmi.symm, hmk.symm]
      omega
  have hall : insert l R = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hl]
    simp
    omega
  refine ⟨m, hm, l, hl, ?_, ?_⟩
  · intro z hz
    rw [← hset] at hz
    simpa using hz
  · intro z
    have hz : z ∈ insert l R := by rw [hall]; simp
    exact (Finset.mem_insert.mp hz).symm

private theorem aa_diag_pair_bound (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (u v : ℝ) (h : (1 - t) * u + t * v ≤ 0) (hd : |u - v| ≤ 1) :
    u < 1 ∧ v < 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  constructor
  · by_contra! hu
    have hzero := aa_weight_zero ht ht' (by linarith : 0 ≤ u)
      (by linarith : 0 ≤ v) h
    linarith [hzero.1]
  · by_contra! hv
    have hzero := aa_weight_zero ht ht' (by linarith : 0 ≤ u)
      (by linarith : 0 ≤ v) h
    linarith [hzero.2]

set_option maxHeartbeats 800000 in
private theorem aa_diag_impossible (s : Fin 4 → ℝ) (e : Bool)
    (R : Finset (Fin 4)) (hR : 3 ≤ R.card) (second : Bool) (c : AAChoice)
    (A B C : AAData) (hA : AABlocked s e R second c A)
    (hB : AABlocked s e R second c B) (hC : AABlocked s e R second c C)
    (hab : A.even = B.even) (hac : A.even ≠ C.even)
    (hsafe : C.even = aaGoodParity second c e)
    (t : ℝ) (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (hmix : ∀ i ∈ R, ∀ l,
      let u := aaSide e A i - aaSide e A l
      let v := aaSide e B i - aaSide e B l
      (1 - t) * u + t * v ≤ 0 ∧ ((1 - t) * u + t * v = 0 ↔ l ∈ R))
    (hAC : ∀ i l, |(aaSide e A i - aaSide e A l) -
      (aaSide e C i - aaSide e C l)| ≤ 1)
    (hBC : ∀ i l, |(aaSide e B i - aaSide e B l) -
      (aaSide e C i - aaSide e C l)| ≤ 1) : False := by
  let X := aaSide e A
  let Y := aaSide e B
  let Z := aaSide e C
  have ht' : t < 1 := by linarith
  have hmix' (i : Fin 4) (hi : i ∈ R) (l : Fin 4) :
      (1 - t) * (X i - X l) + t * (Y i - Y l) ≤ 0 ∧
      ((1 - t) * (X i - X l) + t * (Y i - Y l) = 0 ↔ l ∈ R) :=
    hmix i hi l
  have hstep (i l : Fin 4) :
      -1 ≤ (X i - X l) - (Z i - Z l) ∧
      (X i - X l) - (Z i - Z l) ≤ 1 ∧
      -1 ≤ (Y i - Y l) - (Z i - Z l) ∧
      (Y i - Y l) - (Z i - Z l) ≤ 1 := by
    obtain ⟨ha, hb⟩ := abs_le.mp (hAC i l)
    obtain ⟨hc, hd⟩ := abs_le.mp (hBC i l)
    exact ⟨ha, hb, hc, hd⟩
  have hdiff (i l : Fin 4) : |(X i - X l) - (Y i - Y l)| ≤ 2 := by
    obtain ⟨ha, hb, hc, hd⟩ := hstep i l
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hleft (i : Fin 4) (hi : i ∈ R) (l : Fin 4) :
      X i - X l ≤ 2 * t := by
    have hh := (abs_le.mp (hdiff i l)).2
    have hm := (hmix' i hi l).1
    nlinarith only [hm, mul_le_mul_of_nonneg_left hh ht.le]
  have hright (i : Fin 4) (hi : i ∈ R) (l : Fin 4) :
      Y i - Y l ≤ 2 * (1 - t) := by
    have hh := (abs_le.mp (hdiff i l)).1
    have hm := (hmix' i hi l).1
    nlinarith only [hm, mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht'.le)]
  obtain ⟨a, ha⟩ := hA.zero
  obtain ⟨b, hb⟩ := hB.zero
  obtain ⟨k, hk⟩ := hC.zero
  change X a = 0 at ha
  change Y b = 0 at hb
  change Z k = 0 at hk
  have hflat (hga : A.g = 0) (hgb : B.g = 0) (he : A.even = e) : False := by
    have hxa : X c.2.2 = 0 := (hA.color hga he).1
    have hyb : Y c.2.2 = 0 := (hB.color hgb (hab.symm.trans he)).1
    obtain ⟨i, hi, hpos⟩ := hA.miss
    have h := (hmix' i hi c.2.2).1
    rw [hxa, hyb, sub_zero, sub_zero] at h
    exact hpos.ne' (aa_weight_zero ht ht' (hA.nonneg i) (hB.nonneg i) h).1
  have hsat : ∃ i ∈ R, 1 ≤ Z i := by
    by_contra! hn
    exact (hC.lost hn).1 hsafe
  obtain ⟨i, hi, hzi⟩ := hsat
  have hik : i ≠ k := by
    intro h
    rw [h] at hzi
    linarith
  obtain ⟨hac1, _, hbc1, _⟩ := hstep i k
  have hzero := aa_weight_zero ht ht'
    (by linarith : 0 ≤ X i - X k) (by linarith : 0 ≤ Y i - Y k)
    (hmix' i hi k).1
  have hxik := sub_eq_zero.mp hzero.1
  have hyik := sub_eq_zero.mp hzero.2
  have hkr : k ∈ R := (hmix' i hi k).2.mp (by rw [hzero.1, hzero.2]; ring)
  have hspan (l : Fin 4) : |(X i - X l) - (Y i - Y l)| ≤ 1 := by
    obtain ⟨h1, h2, h3, h4⟩ := hstep i l
    obtain ⟨h5, h6, h7, h8⟩ := hstep k l
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hall : R = Finset.univ
  · have hr (z : Fin 4) : z ∈ R := by simp [hall]
    obtain ⟨u, hu⟩ := hA.otherZero
    have hxu : 1 + A.g ≤ X u := by
      have hl := hA.length u
      rw [hu, add_zero] at hl
      exact hl
    have hxu' := hleft u (hr u) a
    have hga : A.g = 0 := by linarith [hA.cross]
    have ht0 : t = 1 / 2 := by linarith [hA.cross]
    obtain ⟨v, hv⟩ := hB.otherZero
    have hyv : 1 + B.g ≤ Y v := by
      have hl := hB.length v
      rw [hv, add_zero] at hl
      exact hl
    have hgb : B.g = 0 := by linarith [hright v (hr v) b, hB.cross]
    obtain ⟨w, hw⟩ := hC.otherZero
    have hzw : 1 + C.g ≤ Z w := by
      have hl := hC.length w
      rw [hw, add_zero] at hl
      exact hl
    have hgc : C.g = 0 := by
      apply le_antisymm _ hC.cross
      by_contra! hpos
      obtain ⟨h1, _, h2, _⟩ := hstep w k
      have hz := aa_weight_zero ht ht'
        (by linarith : 0 ≤ X w - X k) (by linarith : 0 ≤ Y w - Y k)
        (hmix' w (hr w) k).1
      linarith [hz.1]
    rcases aa_bool_choice A.even C.even e hac with he | he
    · exact hflat hga hgb he
    · exact (hC.color hgc he).2 hsafe
  obtain ⟨m, hm, l, hl, hrows, hcover⟩ :=
    aa_diag_three_rows R hR hall i k hi hkr hik
  have hpair (u v : Fin 4) (hu : u ∈ R) (hv : v ∈ R) :
      X u - X v < 1 ∧ Y u - Y v < 1 := by
    apply aa_diag_pair_bound t ht ht' _ _ (hmix' u hu v).1
    have hrev (w : Fin 4) : |(X w - X i) - (Y w - Y i)| ≤ 1 := by
      rw [show (X w - X i) - (Y w - Y i) =
        -((X i - X w) - (Y i - Y w)) by ring, abs_neg]
      exact hspan w
    rcases hrows u hu with hu' | hu' | hu'
    · rw [hu']
      exact hspan v
    · rw [hu', ← hxik, ← hyik]
      exact hspan v
    · rcases hrows v hv with hv' | hv' | hv'
      · rw [hv']
        exact hrev u
      · rw [hv', ← hxik, ← hyik]
        exact hrev u
      · rw [hu', hv']
        norm_num
  have hsmallA (u : Fin 4) (hu : u ∈ R) : X u < 1 := by
    by_contra! hlarge
    have hu' := hleft u hu a
    have ht0 : t = 1 / 2 := by linarith
    have hma := (hmix' u hu a).1
    have hd := (abs_le.mp (hdiff u a)).2
    have har : a ∈ R := by
      apply (hmix' u hu a).2.mp
      rw [ht0] at hma ⊢
      linarith
    linarith [(hpair u a hu har).1]
  have hXA : 1 + A.g ≤ X l := by
    obtain ⟨u, hu⟩ := hA.otherZero
    have hlen : 1 + A.g ≤ X u := by
      have hh := hA.length u
      rw [hu, add_zero] at hh
      exact hh
    rcases hcover u with hur | hul
    · linarith [hsmallA u hur, hA.cross]
    · rw [← hul]
      exact hlen
  have har : a ∈ R := by
    rcases hcover a with h | h
    · exact h
    · rw [h] at ha
      linarith [hA.cross]
  have hlostA := hA.lost hsmallA
  have hsmallB (u : Fin 4) (hu : u ∈ R) : Y u < 1 := by
    by_contra! hlarge
    have hbl : b = l := by
      rcases hcover b with h | h
      · linarith [(hpair u b hu h).2]
      · exact h
    have hyl : Y l = 0 := by rw [← hbl]; exact hb
    have hya : Y u ≤ Y a := by
      by_contra! h
      have hx : 0 ≤ X u - X a := by
        rw [ha, sub_zero]
        exact hA.nonneg u
      have hz := aa_weight_zero ht ht' hx (sub_nonneg.mpr h.le) (hmix' u hu a).1
      linarith [hz.2]
    have hd := (abs_le.mp (hdiff l a)).2
    have hga : A.g = 0 := by linarith [hA.cross]
    have hgb : B.g = 0 := by
      obtain ⟨w, hw⟩ := hB.otherZero
      have hlen : 1 + B.g ≤ Y w := by
        have hh := hB.length w
        rw [hw, add_zero] at hh
        exact hh
      rcases hcover w with hwr | hwl
      · have hyw : Y w ≤ Y a := by
          by_contra! h
          have hx : 0 ≤ X w - X a := by
            rw [ha, sub_zero]
            exact hA.nonneg w
          have hz := aa_weight_zero ht ht' hx (sub_nonneg.mpr h.le) (hmix' w hwr a).1
          linarith [hz.2]
        linarith [hB.cross]
      · rw [hwl] at hlen
        linarith [hB.cross]
    exact hflat hga hgb (hlostA.2.1 hga)
  have hlostB := hB.lost hsmallB
  have htie : aaTied A = aaTied B := by
    cases hs : second
    · have hga := hlostA.2.2.1 hs
      have hgb := hlostB.2.2.1 hs
      exact (hflat hga hgb (hlostA.2.1 hga)).elim
    · exact (hlostA.2.2.2 hs).trans (hlostB.2.2.2 hs).symm
  obtain ⟨hta, hnea⟩ :=
    aa_diag_tied s e R second c A hA i k m l hik hl hrows hcover hxik hsmallA
  obtain ⟨htb, hneb⟩ :=
    aa_diag_tied s e R second c B hB i k m l hik hl hrows hcover hyik hsmallB
  change aaTied A = true ↔ X i < X m at hta
  change aaTied B = true ↔ Y i < Y m at htb
  change X i ≠ X m at hnea
  change Y i ≠ Y m at hneb
  rw [htie] at hta
  by_cases h : aaTied B = true
  · have hx := hta.mp h
    have hy := htb.mp h
    have hz := aa_weight_zero ht ht' (sub_nonneg.mpr hx.le)
      (sub_nonneg.mpr hy.le) (hmix' m hm i).1
    exact hnea (sub_eq_zero.mp hz.1).symm
  · have hx := not_lt.mp (mt hta.mpr h)
    have hy := not_lt.mp (mt htb.mpr h)
    have hz := aa_weight_zero ht ht' (sub_nonneg.mpr hx)
      (sub_nonneg.mpr hy) (hmix' i hi m).1
    exact hnea (sub_eq_zero.mp hz.1)

private theorem aa_pure_diagonal {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice)
    (p : AAPoint d) (hp : IsVertex (movingIntervalsBody L s) p)
    (hpure : ¬(aaReq L s p).1.Nonempty ∨ ¬(aaReq L s p).2.Nonempty)
    (hind : IntervalColsIndep L (aaFrac p.1))
    (j k : Fin d) (hjk : j ≠ k) (hf : aaFrac p.1 = {j, k})
    (hdiag : aaRad (p.1 j) = aaRad (p.1 k))
    (hrank : 3 ≤ (aaReq L s p).1.card + (aaReq L s p).2.card) :
    aaHit L s second c p.1 (aaReq L s p) := by
  have horient : ∃ e : Bool, ∃ R : Finset (Fin 4),
      aaReq L s p = aaOnly e R ∧ 3 ≤ R.card := by
    rcases hpure with h | h
    · have hh := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨false, (aaReq L s p).2, ?_, ?_⟩
      · exact Prod.ext hh rfl
      · simpa [hh] using hrank
    · have hh := Finset.not_nonempty_iff_eq_empty.mp h
      refine ⟨true, (aaReq L s p).1, ?_, ?_⟩
      · exact Prod.ext rfl hh
      · simpa [hh] using hrank
  obtain ⟨e, R, hr, hR⟩ := horient
  have hne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hj : j ∈ aaFrac p.1 := by simp [hf]
  have hk : k ∈ aaFrac p.1 := by simp [hf]
  have htj := (Finset.mem_filter.mp hj).2
  have ht : 0 < aaRad (p.1 j) := lt_min htj.1 (sub_pos.mpr htj.2)
  have ht2 : aaRad (p.1 j) ≤ 1 / 2 := by
    unfold aaRad
    rcases le_total (p.1 j) (1 - p.1 j) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  by_contra hmiss
  have hbad (b : AACorner d) (hb : aaFace p.1 b) :
      AABlocked s e R second c (aaAt L s b) := by
    apply aa_blocked L s hmin e R hne second c b
    intro h
    apply hmiss
    rw [hr]
    exact ⟨b, hb, h⟩
  have hex : ∃ z : Bool, (aaAt L s (aaEnd p.1 k z)).even =
      aaGoodParity second c e := by
    rcases aa_bool_choice _ _ (aaGoodParity second c e)
        (aa_end_parity L s p.1 k) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨z, hz⟩ := hex
  let b := aaEnd p.1 k z
  have hb : aaFace p.1 b := aa_end_face p.1 k hk z
  have hC := hbad b hb
  have hd : 1 ≤ aaDist p.1 (cornerVec b) := by
    by_contra! h
    obtain ⟨hD, hE⟩ := aa_tight_slacks L s p hp.1
    have hs := aa_small_of_close L s hLe p.1 _ hD hE b h
    rw [hr] at hs
    have hs' : ∀ i ∈ R, aaSide e (aaAt L s b) i < 1 := by
      cases e <;> simpa [aaSmall, aaOnly, aaSide] using hs
    exact (hC.lost hs').1 hz
  have hmix := aa_diag_mix p.1 hp.1.1 j k hjk hf hdiag z hd
  have hA := hbad (aaTurn b k) (aa_turn_face p.1 b hb k hk)
  have hB := hbad (aaTurn b j) (aa_turn_face p.1 b hb j hj)
  have hac := aa_turn_parity L s b k
  have hbc := aa_turn_parity L s b j
  have hab : (aaAt L s (aaTurn b k)).even = (aaAt L s (aaTurn b j)).even := by
    rcases aa_bool_choice _ _ (aaAt L s (aaTurn b j)).even hac with h | h
    · exact h
    · exact (hbc h.symm).elim
  exact aa_diag_impossible s e R hR second c _ _ _ hA hB hC hab hac hz
    (aaRad (p.1 j)) ht ht2
    (aa_diag_interpolate L s p hp.1 e R hr (aaTurn b k) (aaTurn b j) _ hmix)
    (aa_side_step L s hLe e b k) (aa_side_step L s hLe e b j)

private theorem aa_flat_color_accept (a : AAData) (second : Bool)
    (c : AAChoice) (e : Bool) (r : AAReq)
    (hg : a.g = 0) (he : a.even = e)
    (hr : r ≤ if e then aaPurePlus else aaPureMinus)
    (hc : aaColor a ≠ c.2.2) :
    aaAccept a (aaMenu a (aaFee a second c)) r := by
  have hfee : aaFee a second c = 2 := by
    simp [aaFee, aaPrice, hg, Ne.symm hc]
  rw [hfee, aaMenu, if_neg (not_lt.mpr hg.ge), if_pos hg, if_neg (by decide)]
  right
  simpa only [aaFlatPure, he] using hr

private def aaUnitRow (X : Fin 4 → ℝ) : Prop :=
  ∀ i, 0 ≤ X i ∧ X i ≤ 1

private theorem aa_unit_compl (X : Fin 4 → ℝ) (hX : aaUnitRow X) :
    aaUnitRow (fun i => 1 - X i) := by
  intro i
  obtain ⟨h₁, h₂⟩ := hX i
  constructor <;> dsimp <;> linarith

private theorem aa_unit_diff (X : Fin 4 → ℝ) (hX : aaUnitRow X)
    (i j : Fin 4) (t : ℝ) (ht : 0 ≤ t) :
    -t ≤ t * (X i - X j) ∧ t * (X i - X j) ≤ t := by
  obtain ⟨hi, hi'⟩ := hX i
  obtain ⟨hj, hj'⟩ := hX j
  constructor
  · have h := mul_le_mul_of_nonneg_left
      (by linarith : -1 ≤ X i - X j) ht
    linarith
  · have h := mul_le_mul_of_nonneg_left
      (by linarith : X i - X j ≤ 1) ht
    linarith

private def aaMass (Y Z : Fin 4 → ℝ) : ℝ :=
  ∑ i, (1 - Y i) * (1 - Z i)

private theorem aa_mass_total (Y Z : Fin 4 → ℝ) :
    aaMass Y Z + aaMass (fun i => 1 - Y i) (fun i => 1 - Z i) +
      aaMass (fun i => 1 - Y i) Z + aaMass Y (fun i => 1 - Z i) = 4 := by
  unfold aaMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin 4, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 4 := by norm_num

private theorem aa_mass_pair (Y Z : Fin 4 → ℝ)
    (hY : aaUnitRow Y) (hZ : aaUnitRow Z) (i j : Fin 4) (hij : i ≠ j) :
    2 - (Y i + Z i + Y j + Z j) ≤ aaMass Y Z := by
  let f := fun l => (1 - Y l) * (1 - Z l)
  have hf (l : Fin 4) : 0 ≤ f l :=
    mul_nonneg (sub_nonneg.mpr (hY l).2) (sub_nonneg.mpr (hZ l).2)
  have hs : ∑ l ∈ ({i, j} : Finset (Fin 4)), f l ≤ aaMass Y Z := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun l _ _ => hf l)
  rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hs
  unfold f at hs
  nlinarith only [hs, mul_nonneg (hY i).1 (hZ i).1,
    mul_nonneg (hY j).1 (hZ j).1]

private theorem aa_mass_single (Y Z : Fin 4 → ℝ)
    (hY : aaUnitRow Y) (hZ : aaUnitRow Z) (i : Fin 4) :
    1 - (Y i + Z i) ≤ aaMass Y Z := by
  have hs : (1 - Y i) * (1 - Z i) ≤ aaMass Y Z := by
    unfold aaMass
    exact Finset.single_le_sum
      (f := fun l => (1 - Y l) * (1 - Z l))
      (fun l _ => mul_nonneg (sub_nonneg.mpr (hY l).2)
        (sub_nonneg.mpr (hZ l).2)) (Finset.mem_univ i)
  nlinarith only [hs, mul_nonneg (hY i).1 (hZ i).1]

private def aaProjectionCost (a b : ℝ) (X Y Z : Fin 4 → ℝ)
    (i j : Fin 4) : ℝ :=
  a * X i + a * (1 - X j) + b * (Y i + Z i + Y j + Z j)

private theorem aa_projection_cost (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (X Y Z : Fin 4 → ℝ) (hX : aaUnitRow X)
    (hY : aaUnitRow Y) (hZ : aaUnitRow Z) (i j : Fin 4) :
    a + b + (if i = j then 0 else b - a) ≤
      aaProjectionCost a b X Y Z i j + b * aaMass Y Z := by
  have hb := ha.trans hab
  unfold aaProjectionCost
  by_cases he : i = j
  · subst j
    rw [if_pos rfl]
    have hm := mul_le_mul_of_nonneg_left (aa_mass_single Y Z hY hZ i) hb
    have hy := mul_nonneg hb (hY i).1
    have hz := mul_nonneg hb (hZ i).1
    linarith
  · rw [if_neg he]
    have hm := mul_le_mul_of_nonneg_left (aa_mass_pair Y Z hY hZ i j he) hb
    have hx := mul_nonneg ha (hX i).1
    have hx' := mul_nonneg ha (sub_nonneg.mpr (hX j).2)
    linarith

private structure AAProbe where
  i : Fin 4
  j : Fin 4
  g : ℝ
  nonneg : 0 ≤ g

private def aaProbeAt (X Y Z : Fin 4 → ℝ) (u v w : ℝ)
    (P : AAProbe) : Prop :=
  1 + P.g ≤ u * (X P.i - X P.j) +
    v * (Y P.i - Y P.j) + w * (Z P.i - Z P.j)

private theorem aa_probe_ne (X Y Z : Fin 4 → ℝ) (u v w : ℝ)
    (P : AAProbe) (h : aaProbeAt X Y Z u v w P) : P.i ≠ P.j := by
  intro he
  unfold aaProbeAt at h
  rw [he] at h
  linarith [P.nonneg]

private theorem aa_four_labels (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∀ z : Fin 4, z = i ∨ z = j ∨ z = k ∨ z = l := by
  have he : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hij, hik, hil, hjk, hjl, hkl]
  intro z
  have hz : z ∈ ({i, j, k, l} : Finset (Fin 4)) := by rw [he]; simp
  simpa using hz

private theorem aa_two_orders (i j k l : Fin 4)
    (hkl : k ≠ l) (hk : k = i ∨ k = j) (hl : l = i ∨ l = j) :
    (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · exact (hkl (hk.trans hl.symm)).elim
  · exact Or.inl ⟨hk, hl⟩
  · exact Or.inr ⟨hk, hl⟩
  · exact (hkl (hk.trans hl.symm)).elim

private theorem aa_probe_loss (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2)
    (A B C D : AAProbe)
    (hA : aaProbeAt X Y Z (-a) (-b) (-c) A)
    (hB : aaProbeAt X Y Z (1 - a) (-b) (-c) B)
    (hC : aaProbeAt X Y Z (-a) (1 - b) (-c) C)
    (hD : aaProbeAt X Y Z (-a) (-b) (1 - c) D) :
    aaProjectionCost a b X Y Z A.i B.i +
      aaProjectionCost a b X (fun i => 1 - Y i) (fun i => 1 - Z i) B.j A.j +
      aaProjectionCost a b X (fun i => 1 - Y i) Z C.i D.j +
      aaProjectionCost a b X Y (fun i => 1 - Z i) D.i C.j +
      A.g + B.g + C.g + D.g ≤ 2 * (a + b + c) - 1 := by
  have hl (T : Fin 4 → ℝ) (hT : aaUnitRow T)
      (i j : Fin 4) (u v : ℝ) (hu : u ≤ v) :
      u * (T i + (1 - T j)) ≤ v * (T i + (1 - T j)) :=
    mul_le_mul_of_nonneg_right hu
      (add_nonneg (hT i).1 (sub_nonneg.mpr (hT j).2))
  have h₁ := hl X hX B.j B.i a (1 - a) (by linarith)
  have h₂ := hl Y hY C.j C.i b (1 - b) (by linarith)
  have h₃ := hl Z hZ A.i A.j b c hbc
  have h₄ := hl Z hZ B.i B.j b c hbc
  have h₅ := hl Z hZ C.i C.j b c hbc
  have h₆ := hl Z hZ D.j D.i b (1 - c) (by linarith)
  unfold aaProbeAt at hA hB hC hD
  unfold aaProjectionCost
  linarith only [hA, hB, hC, hD, h₁, h₂, h₃, h₄, h₅, h₆]

set_option maxHeartbeats 600000 in
private theorem aa_probe_alternatives (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2)
    (A B C D : AAProbe)
    (hA : aaProbeAt X Y Z (-a) (-b) (-c) A)
    (hB : aaProbeAt X Y Z (1 - a) (-b) (-c) B)
    (hC : aaProbeAt X Y Z (-a) (1 - b) (-c) C)
    (hD : aaProbeAt X Y Z (-a) (-b) (1 - c) D) :
    (c = 1 / 2 ∧ A.g = 0 ∧ B.g = 0 ∧ C.g = 0 ∧ D.g = 0) ∨
      (a + c < 1 ∧
        ((A.i = B.i ∧ A.j = B.j) ∨ (C.i = D.j ∧ C.j = D.i))) := by
  let Y' := fun i => 1 - Y i
  let Z' := fun i => 1 - Z i
  have hY' := aa_unit_compl Y hY
  have hZ' := aa_unit_compl Z hZ
  have h₁ := aa_projection_cost a b ha.le hab X Y Z hX hY hZ A.i B.i
  have h₂ := aa_projection_cost a b ha.le hab X Y' Z' hX hY' hZ' B.j A.j
  have h₃ := aa_projection_cost a b ha.le hab X Y' Z hX hY' hZ C.i D.j
  have h₄ := aa_projection_cost a b ha.le hab X Y Z' hX hY hZ' D.i C.j
  have hmass := congrArg (fun t : ℝ => b * t) (aa_mass_total Y Z)
  have hloss := aa_probe_loss X Y Z hX hY hZ a b c ha hab hbc hc
    A B C D hA hB hC hD
  let δ := fun i j : Fin 4 => if i = j then (0 : ℝ) else b - a
  have hbound :
      δ A.i B.i + δ B.j A.j + δ C.i D.j + δ D.i C.j +
        A.g + B.g + C.g + D.g ≤ 2 * (b - a) + 2 * c - 1 := by
    dsimp only [δ]
    dsimp only [Y', Z'] at h₂ h₃ h₄
    change b * (aaMass Y Z +
      aaMass (fun i => 1 - Y i) (fun i => 1 - Z i) +
      aaMass (fun i => 1 - Y i) Z +
      aaMass Y (fun i => 1 - Z i)) = b * 4 at hmass
    linarith only [h₁, h₂, h₃, h₄, hmass, hloss]
  have hδ (i j : Fin 4) : 0 ≤ δ i j := by
    unfold δ
    split <;> linarith
  have hflat (h : 2 * (b - a) ≤
      δ A.i B.i + δ B.j A.j + δ C.i D.j + δ D.i C.j) :
      c = 1 / 2 ∧ A.g = 0 ∧ B.g = 0 ∧ C.g = 0 ∧ D.g = 0 := by
    have hga := A.nonneg
    have hgb := B.nonneg
    have hgc := C.nonneg
    have hgd := D.nonneg
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith only
      [hbound, h, hc, hga, hgb, hgc, hgd]
  by_cases hac : a + c < 1
  · by_cases hp : A.i = B.i ∧ A.j = B.j
    · exact Or.inr ⟨hac, Or.inl hp⟩
    by_cases hr : C.i = D.j ∧ C.j = D.i
    · exact Or.inr ⟨hac, Or.inr hr⟩
    have hpair (i j k l : Fin 4) (hn : ¬(i = j ∧ l = k)) :
        b - a ≤ δ i j + δ k l := by
      by_cases he : i = j
      · have hne : k ≠ l := fun h => hn ⟨he, h.symm⟩
        simp [δ, he, hne]
      · have hh := hδ k l
        rw [show δ i j = b - a by simp [δ, he]]
        linarith
    left
    apply hflat
    linarith only [hpair A.i B.i B.j A.j hp, hpair C.i D.j D.i C.j hr]
  · left
    apply hflat
    linarith only [hac, hc, hab, hbc, hδ A.i B.i, hδ B.j A.j,
      hδ C.i D.j, hδ D.i C.j]

private theorem aa_repeated_probes (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2) (hac : a + c < 1)
    (A B C D : AAProbe)
    (hA : aaProbeAt X Y Z (-a) (-b) (-c) A)
    (hB : aaProbeAt X Y Z (1 - a) (-b) (-c) B)
    (hC : aaProbeAt X Y Z (-a) (1 - b) (-c) C)
    (hD : aaProbeAt X Y Z (-a) (-b) (1 - c) D)
    (hrep : A.i = B.i ∧ A.j = B.j) :
    C.i = D.j ∧ C.j = D.i := by
  have hneA := aa_probe_ne X Y Z _ _ _ A hA
  have hneC := aa_probe_ne X Y Z _ _ _ C hC
  have hneD := aa_probe_ne X Y Z _ _ _ D hD
  unfold aaProbeAt at hA hB hC hD
  rw [← hrep.1, ← hrep.2] at hB
  have hb : 0 < b := ha.trans_le hab
  have hc' : 0 < c := hb.trans_le hbc
  have hmid :
      1 ≤ b * (Y A.j - Y A.i) + c * (Z A.j - Z A.i) := by
    have h₁ := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 - a)
    have h₂ := mul_le_mul_of_nonneg_left hB ha.le
    have h₃ := mul_nonneg (by linarith : 0 ≤ 1 - a) A.nonneg
    have h₄ := mul_nonneg ha.le B.nonneg
    linarith only [h₁, h₂, h₃, h₄]
  have hy := (aa_unit_diff Y hY A.j A.i b hb.le).2
  have hz := (aa_unit_diff Z hZ A.j A.i c hc'.le).2
  have hb2 : b = 1 / 2 := by linarith
  have hc2 : c = 1 / 2 := by linarith
  rw [hb2, hc2] at hmid hC hD
  have hyi : Y A.i = 0 := by
    linarith [hY A.i, hY A.j, hZ A.i, hZ A.j]
  have hyj : Y A.j = 1 := by
    linarith [hY A.i, hY A.j, hZ A.i, hZ A.j]
  have hzi : Z A.i = 0 := by
    linarith [hY A.i, hY A.j, hZ A.i, hZ A.j]
  have hzj : Z A.j = 1 := by
    linarith [hY A.i, hY A.j, hZ A.i, hZ A.j]
  have hxc := (aa_unit_diff X hX C.i C.j a ha.le).1
  have hxd := (aa_unit_diff X hX D.i D.j a ha.le).1
  have hC' : 1 < (Y C.i - Z C.i) - (Y C.j - Z C.j) := by
    linarith only [hC, C.nonneg, hxc, hac, hc2]
  have hD' : 1 < (Z D.i - Y D.i) - (Z D.j - Y D.j) := by
    linarith only [hD, D.nonneg, hxd, hac, hc2]
  have hdiff (i : Fin 4) : -1 ≤ Y i - Z i ∧ Y i - Z i ≤ 1 := by
    constructor <;> linarith [hY i, hZ i]
  have hca : C.i ≠ A.i := by
    intro h
    rw [h, hyi, hzi] at hC'
    linarith [(hdiff C.j).1]
  have hcb : C.i ≠ A.j := by
    intro h
    rw [h, hyj, hzj] at hC'
    linarith [(hdiff C.j).1]
  have hda : C.j ≠ A.i := by
    intro h
    rw [h, hyi, hzi] at hC'
    linarith [(hdiff C.i).2]
  have hdb : C.j ≠ A.j := by
    intro h
    rw [h, hyj, hzj] at hC'
    linarith [(hdiff C.i).2]
  have hall := aa_four_labels C.i C.j A.i A.j hneC hca hcb hda hdb hneA
  have hother (i : Fin 4) (hi : Y i ≠ Z i) : i = C.i ∨ i = C.j := by
    rcases hall i with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst i
      exact (hi (hyi.trans hzi.symm)).elim
    · subst i
      exact (hi (hyj.trans hzj.symm)).elim
  have hdi : Y D.i ≠ Z D.i := by
    intro h
    linarith [(hdiff D.j).2]
  have hdj : Y D.j ≠ Z D.j := by
    intro h
    linarith [(hdiff D.i).1]
  rcases aa_two_orders C.i C.j D.i D.j hneD (hother _ hdi) (hother _ hdj)
      with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂] at hD'
    linarith
  · exact ⟨h₂.symm, h₁.symm⟩

private theorem aa_tip_eq (a v w x y z : ℝ)
    (ha : 0 < a) (hv : 0 < v) (hw : 0 < w)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hcap : a + v ≤ 1)
    (h : 1 ≤ a + v - a * x - v * y - w * z) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have h₁ := mul_nonneg ha.le hx
  have h₂ := mul_nonneg hv.le hy
  have h₃ := mul_nonneg hw.le hz
  have h₄ : a * x = 0 := by linarith
  have h₅ : v * y = 0 := by linarith
  have h₆ : w * z = 0 := by linarith
  exact ⟨(mul_eq_zero.mp h₄).resolve_left ha.ne',
    (mul_eq_zero.mp h₅).resolve_left hv.ne',
    (mul_eq_zero.mp h₆).resolve_left hw.ne'⟩

private theorem aa_reversed_rows (X Y Z : Fin 4 → ℝ)
    (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (C D : AAProbe)
    (hC : aaProbeAt X Y Z (-a) (1 - b) (-c) C)
    (hD : aaProbeAt X Y Z (-a) (-b) (1 - c) D)
    (hr : C.i = D.j ∧ C.j = D.i) :
    C.g = 0 ∧ D.g = 0 ∧ Y C.i = 1 ∧ Y C.j = 0 ∧
      Z C.i = 0 ∧ Z C.j = 1 := by
  unfold aaProbeAt at hC hD
  rw [← hr.1, ← hr.2] at hD
  have h₁ := C.nonneg
  have h₂ := D.nonneg
  obtain ⟨h₃, h₄⟩ := hY C.i
  obtain ⟨h₅, h₆⟩ := hY C.j
  obtain ⟨h₇, h₈⟩ := hZ C.i
  obtain ⟨h₉, h₁₀⟩ := hZ C.j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

set_option maxHeartbeats 800000 in
private theorem aa_reversed_flats (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2) (hac : a + c < 1)
    (A C D F : AAProbe)
    (hA : aaProbeAt X Y Z (-a) (-b) (-c) A)
    (hC : aaProbeAt X Y Z (-a) (1 - b) (-c) C)
    (hD : aaProbeAt X Y Z (-a) (-b) (1 - c) D)
    (hF : aaProbeAt X Y Z (-a) (1 - b) (1 - c) F)
    (hr : C.i = D.j ∧ C.j = D.i) :
    A.g = 0 ∧ C.g = 0 ∧ D.g = 0 ∧ F.g = 0 ∧ C.i ≠ D.i := by
  obtain ⟨hgc, hgd, hyi, hyj, hzi, hzj⟩ :=
    aa_reversed_rows X Y Z hY hZ a b c C D hC hD hr
  have hneA := aa_probe_ne X Y Z _ _ _ A hA
  have hneC := aa_probe_ne X Y Z _ _ _ C hC
  have hneF := aa_probe_ne X Y Z _ _ _ F hF
  have hne : C.i ≠ D.i := by rw [← hr.2]; exact hneC
  have hb : 0 < b := ha.trans_le hab
  have hc' : 0 < c := hb.trans_le hbc
  have hv : 0 < 1 - b := by linarith
  have hw : 0 < 1 - c := by linarith
  unfold aaProbeAt at hA hF
  have hxa := (aa_unit_diff X hX A.i A.j a ha.le).1
  have hya := (aa_unit_diff Y hY A.i A.j b hb.le).1
  have hza := (aa_unit_diff Z hZ A.i A.j c hc'.le).1
  have hxf := (aa_unit_diff X hX F.i F.j a ha.le).1
  have hyf := (aa_unit_diff Y hY F.i F.j (1 - b) hv.le).2
  have hzf := (aa_unit_diff Z hZ F.i F.j (1 - c) hw.le).2
  have hga := A.nonneg
  have hgf := F.nonneg
  have hAY : Y A.i < Y A.j := by
    by_contra! h
    have h' := mul_nonneg hb.le (sub_nonneg.mpr h)
    linarith only [hA, hxa, hza, hga, h', hac]
  have hAZ : Z A.i < Z A.j := by
    by_contra! h
    have h' := mul_nonneg hc'.le (sub_nonneg.mpr h)
    linarith only [hA, hxa, hya, hga, h', hac, hbc]
  have hai : A.i ≠ C.i := by
    intro he
    rw [he, hyi] at hAY
    exact (not_lt_of_ge (hY A.j).2) hAY
  have haj : A.i ≠ C.j := by
    intro he
    rw [he, hzj] at hAZ
    exact (not_lt_of_ge (hZ A.j).2) hAZ
  have hbi : A.j ≠ C.i := by
    intro he
    rw [he, hzi] at hAZ
    exact (not_lt_of_ge (hZ A.i).1) hAZ
  have hbj : A.j ≠ C.j := by
    intro he
    rw [he, hyj] at hAY
    exact (not_lt_of_ge (hY A.i).1) hAY
  have hall := aa_four_labels A.i A.j C.i C.j hneA hai haj hbi hbj hneC
  have hsame (hi : F.i = A.i) (hj : F.j = A.j) : False := by
    have h₁ := mul_le_mul_of_nonneg_left hA hv.le
    have h₂ := mul_le_mul_of_nonneg_left hF hb.le
    rw [hi, hj] at h₂
    have h₃ := mul_nonneg hv.le hga
    have h₄ := mul_nonneg hb.le hgf
    have h₅ := (aa_unit_diff Z hZ A.i A.j (c - b) (sub_nonneg.mpr hbc)).1
    linarith only [h₁, h₂, h₃, h₄, h₅, hxa, hac, hb]
  have hrev (hi : F.i = A.j) (hj : F.j = A.i) :
      A.g = 0 ∧ F.g = 0 := by
    have h := hF
    rw [hi, hj] at h
    constructor <;> linarith only [hA, h, hga, hgf,
      (hY A.i).1, (hY A.j).2, (hZ A.i).1, (hZ A.j).2]
  have hspike₁ (l : Fin 4) (hx : X l = 1) (hy : Y l = 0)
      (hz : Z l = 0) : A.g = 0 := by
    apply le_antisymm _ hga
    by_contra! hp
    have hAX : X A.i < X A.j := by
      by_contra! h
      have hh := mul_nonneg ha.le (sub_nonneg.mpr h)
      linarith only [hA, hh, hya, hza, hp, hbc, hc]
    rcases hall l with h | h | h | h
    · rw [h] at hx
      linarith [(hX A.j).2]
    · rw [h] at hy
      linarith [(hY A.i).1]
    · rw [h] at hy
      linarith
    · rw [h] at hz
      linarith
  have hspike₂ (l : Fin 4) (hx : X l = 0) (hy : Y l = 1)
      (hz : Z l = 1) : A.g = 0 := by
    apply le_antisymm _ hga
    by_contra! hp
    have hAX : X A.i < X A.j := by
      by_contra! h
      have hh := mul_nonneg ha.le (sub_nonneg.mpr h)
      linarith only [hA, hh, hya, hza, hp, hbc, hc]
    rcases hall l with h | h | h | h
    · rw [h] at hy
      linarith [(hY A.j).2]
    · rw [h] at hx
      linarith [(hX A.i).1]
    · rw [h] at hz
      linarith
    · rw [h] at hy
      linarith
  have hfirst (hi : F.i = C.i ∨ F.i = C.j) : A.g = 0 ∧ F.g = 0 := by
    have hx := mul_nonneg ha.le (hX F.i).1
    rcases hi with hi | hi
    · have hh := hF
      rw [hi, hyi, hzi] at hh
      have hx' := mul_nonneg ha.le (hX C.i).1
      have h₁ := mul_nonneg hv.le (hY F.j).1
      have h₂ := mul_nonneg hw.le (hZ F.j).1
      have h₃ := mul_nonneg ha.le (sub_nonneg.mpr (hX F.j).2)
      obtain ⟨h₄, h₅, h₆⟩ := aa_tip_eq a (1 - b) (1 - c)
        (1 - X F.j) (Y F.j) (Z F.j) ha hv hw
        (sub_nonneg.mpr (hX F.j).2) (hY F.j).1 (hZ F.j).1
        (by linarith) (by linarith only [hh, hx', hgf])
      exact ⟨hspike₁ F.j (by linarith) h₅ h₆,
        by linarith only [hh, hx', h₁, h₂, h₃, hgf, hab]⟩
    · have hh := hF
      rw [hi, hyj, hzj] at hh
      have hx' := mul_nonneg ha.le (hX C.j).1
      have h₁ := mul_nonneg hv.le (hY F.j).1
      have h₂ := mul_nonneg hw.le (hZ F.j).1
      have h₃ := mul_nonneg ha.le (sub_nonneg.mpr (hX F.j).2)
      obtain ⟨h₄, h₅, h₆⟩ := aa_tip_eq a (1 - c) (1 - b)
        (1 - X F.j) (Z F.j) (Y F.j) ha hw hv
        (sub_nonneg.mpr (hX F.j).2) (hZ F.j).1 (hY F.j).1
        (by linarith) (by linarith only [hh, hx', hgf])
      exact ⟨hspike₁ F.j (by linarith) h₆ h₅,
        by linarith only [hh, hx', h₁, h₂, h₃, hgf, hab, hbc]⟩
  have hlast (hj : F.j = C.i ∨ F.j = C.j) : A.g = 0 ∧ F.g = 0 := by
    have h₁ := mul_nonneg hv.le (sub_nonneg.mpr (hY F.i).2)
    have h₂ := mul_nonneg hw.le (sub_nonneg.mpr (hZ F.i).2)
    have h₃ := mul_nonneg ha.le (hX F.i).1
    rcases hj with hj | hj
    · have hh := hF
      rw [hj, hyi, hzi] at hh
      have hx' := mul_nonneg ha.le (sub_nonneg.mpr (hX C.i).2)
      obtain ⟨h₄, h₅, h₆⟩ := aa_tip_eq a (1 - c) (1 - b)
        (X F.i) (1 - Z F.i) (1 - Y F.i) ha hw hv
        (hX F.i).1 (sub_nonneg.mpr (hZ F.i).2)
        (sub_nonneg.mpr (hY F.i).2) (by linarith)
        (by linarith only [hh, hx', hgf])
      exact ⟨hspike₂ F.i h₄ (by linarith) (by linarith),
        by linarith only [hh, hx', h₁, h₂, h₃, hgf, hab, hbc]⟩
    · have hh := hF
      rw [hj, hyj, hzj] at hh
      have hx' := mul_nonneg ha.le (sub_nonneg.mpr (hX C.j).2)
      obtain ⟨h₄, h₅, h₆⟩ := aa_tip_eq a (1 - b) (1 - c)
        (X F.i) (1 - Y F.i) (1 - Z F.i) ha hv hw
        (hX F.i).1 (sub_nonneg.mpr (hY F.i).2)
        (sub_nonneg.mpr (hZ F.i).2) (by linarith)
        (by linarith only [hh, hx', hgf])
      exact ⟨hspike₂ F.i h₄ (by linarith) (by linarith),
        by linarith only [hh, hx', h₁, h₂, h₃, hgf, hab]⟩
  have hends : A.g = 0 ∧ F.g = 0 := by
    by_cases hi : F.i = C.i ∨ F.i = C.j
    · exact hfirst hi
    by_cases hj : F.j = C.i ∨ F.j = C.j
    · exact hlast hj
    have him : F.i = A.i ∨ F.i = A.j := by
      rcases hall F.i with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hi h).elim
    have hjm : F.j = A.i ∨ F.j = A.j := by
      rcases hall F.j with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hj h).elim
    rcases aa_two_orders A.i A.j F.i F.j hneF him hjm with
      ⟨hi', hj'⟩ | ⟨hi', hj'⟩
    · exact (hsame hi' hj').elim
    · exact hrev hi' hj'
  exact ⟨hends.1, hgc, hgd, hends.2, hne⟩

private def aaOffset (t : ℝ) (z : Bool) : ℝ :=
  if z then 1 - t else -t

private abbrev AAProbes := Bool → Bool → Bool → AAProbe

private def aaTests (X Y Z : Fin 4 → ℝ) (a b c : ℝ) (P : AAProbes) : Prop :=
  ∀ r t u, aaProbeAt X Y Z (aaOffset a r) (aaOffset b t)
    (aaOffset c u) (P r t u)

private theorem aa_test_four (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2)
    (P : AAProbes) (hP : aaTests X Y Z a b c P) :
    (P false false false).g = 0 ∧
    (P false true false).g = 0 ∧
    (P false false true).g = 0 ∧
    (c = 1 / 2 ∨
      ((P false true true).g = 0 ∧
        (P false true false).i ≠ (P false false true).i)) := by
  let A := P false false false
  let B := P true false false
  let C := P false true false
  let D := P false false true
  let F := P false true true
  have hA : aaProbeAt X Y Z (-a) (-b) (-c) A := hP false false false
  have hB : aaProbeAt X Y Z (1 - a) (-b) (-c) B := hP true false false
  have hC : aaProbeAt X Y Z (-a) (1 - b) (-c) C := hP false true false
  have hD : aaProbeAt X Y Z (-a) (-b) (1 - c) D := hP false false true
  have hF : aaProbeAt X Y Z (-a) (1 - b) (1 - c) F := hP false true true
  rcases aa_probe_alternatives X Y Z hX hY hZ a b c ha hab hbc hc
      A B C D hA hB hC hD with ⟨he, h₁, _, h₂, h₃⟩ | ⟨hac, h⟩
  · exact ⟨h₁, h₂, h₃, Or.inl he⟩
  · have hr : C.i = D.j ∧ C.j = D.i := by
      rcases h with hp | hr
      · exact aa_repeated_probes X Y Z hX hY hZ a b c ha hab hbc hc hac
          A B C D hA hB hC hD hp
      · exact hr
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
      aa_reversed_flats X Y Z hX hY hZ a b c ha hab hbc hc hac
        A C D F hA hC hD hF hr
    exact ⟨h₁, h₂, h₃, Or.inr ⟨h₄, h₅⟩⟩

private theorem aa_test_face (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2)
    (P : AAProbes) (hP : aaTests X Y Z a b c P) :
    (P false false false).g = 0 ∧
    (P false true false).g = 0 ∧
    (P false false true).g = 0 ∧
    (P false true true).g = 0 ∧
    (c = 1 / 2 ∨ (P false true false).i ≠ (P false false true).i) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    aa_test_four X Y Z hX hY hZ a b c ha hab hbc hc P hP
  refine ⟨h₁, h₂, h₃, ?_⟩
  rcases h₄ with he | ⟨hf, hn⟩
  · let Q : AAProbes := fun r t u => P r t (!u)
    have hQ : aaTests X Y (fun i => 1 - Z i) a b c Q := by
      intro r t u
      have hh := hP r t (!u)
      unfold aaProbeAt at hh ⊢
      cases u <;>
        simp only [Q, aaOffset, he, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, if_true, if_false] at hh ⊢ <;>
        linarith only [hh]
    have h := aa_test_four X Y (fun i => 1 - Z i) hX hY
      (aa_unit_compl Z hZ) a b c ha hab hbc hc Q hQ
    exact ⟨h.2.1, Or.inl he⟩
  · exact ⟨hf, Or.inr hn⟩

private def aaHead (t : ℝ) (z : Bool) (x : ℝ) : ℝ :=
  if z then (1 - t) * x else t * (1 - x)

private theorem aa_head_bound (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (z : Bool) (x y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) :
    aaOffset t z * (x - y) ≤ aaHead t z x := by
  cases z
  · change -t * (x - y) ≤ t * (1 - x)
    linarith only [mul_nonneg ht (sub_nonneg.mpr hy.2)]
  · change (1 - t) * (x - y) ≤ (1 - t) * x
    linarith only [mul_nonneg (sub_nonneg.mpr ht') hy.1]

private theorem aa_probe_head (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2)
    (P : AAProbes) (hP : aaTests X Y Z a b c P)
    (r t u : Bool) (m : Fin 4) (hm : (P r t u).i = m) :
    1 ≤ aaHead a r (X m) + aaHead b t (Y m) + aaHead c u (Z m) := by
  let p := P r t u
  have h := hP r t u
  unfold aaProbeAt at h
  rw [hm] at h
  have hx := aa_head_bound a ha.le (by linarith) r (X m) _ (hX p.j)
  have hy := aa_head_bound b (by linarith) (by linarith) t (Y m) _ (hY p.j)
  have hz := aa_head_bound c (by linarith) (by linarith) u (Z m) _ (hZ p.j)
  have hg : 0 ≤ (P r t u).g := (P r t u).nonneg
  change aaOffset a r * (X m - X (P r t u).j) ≤ _ at hx
  change aaOffset b t * (Y m - Y (P r t u).j) ≤ _ at hy
  change aaOffset c u * (Z m - Z (P r t u).j) ≤ _ at hz
  linarith only [h, hx, hy, hz, hg]

private def aaToggle (p z : Bool) : Bool := if z then !p else p

private def aaLocalParity (r t u : Bool) : Bool :=
  aaToggle (aaToggle (aaToggle true r) t) u

set_option maxHeartbeats 600000 in
private theorem aa_cube_diverse (X Y Z : Fin 4 → ℝ)
    (hX : aaUnitRow X) (hY : aaUnitRow Y) (hZ : aaUnitRow Z)
    (a b c : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1 / 2)
    (P : AAProbes) (hP : aaTests X Y Z a b c P)
    (z : Bool) (m : Fin 4) :
    ∃ r t u : Bool, aaLocalParity r t u = z ∧
      (P r t u).g = 0 ∧ (P r t u).i ≠ m := by
  obtain ⟨hA, hC, hD, hF, hcd⟩ :=
    aa_test_face X Y Z hX hY hZ a b c ha hab hbc hc P hP
  by_contra! hbad
  have hhead (r t u : Bool) (hm : (P r t u).i = m) :
      1 ≤ aaHead a r (X m) + aaHead b t (Y m) + aaHead c u (Z m) :=
    aa_probe_head X Y Z hX hY hZ a b c ha hab hbc hc P hP r t u m hm
  have hx := mul_nonneg ha.le (hX m).1
  have hy := mul_nonneg (by linarith : 0 ≤ 1 - 2 * b)
    (sub_nonneg.mpr (hY m).2)
  have hz := mul_nonneg (by linarith : 0 ≤ 1 - 2 * c)
    (sub_nonneg.mpr (hZ m).2)
  have hcenter : a = 1 / 2 ∧ b = 1 / 2 ∧ c = 1 / 2 := by
    cases z
    · have hi := hbad false true false rfl hC
      have hj := hbad false false true rfl hD
      have he := hcd.resolve_right (fun h => h (hi.trans hj.symm))
      have h₁ := hhead false true false hi
      have h₂ := hhead false false true hj
      simp only [aaHead, Bool.false_eq_true, if_false, if_true] at h₁ h₂
      refine ⟨?_, ?_, he⟩ <;>
        linarith only [h₁, h₂, hx, hy, hz, hab, hbc, he]
    · have hi := hbad false false false rfl hA
      have hj := hbad false true true rfl hF
      have h₁ := hhead false false false hi
      have h₂ := hhead false true true hj
      simp only [aaHead, Bool.false_eq_true, if_false, if_true] at h₁ h₂
      have he : a = c := by
        linarith only [h₁, h₂, hx, hy, hz, hab, hbc]
      have he' : b = c := by linarith
      have hc' : c = 1 / 2 := by
        by_contra hn
        have hlt : c < 1 / 2 := lt_of_le_of_ne hc hn
        have ht : 0 < 1 - 2 * c := by linarith only [hlt]
        have hy' : (1 - 2 * b) * (1 - Y m) = 0 := by
          linarith only [h₁, h₂, hx, hy, hz, he, he']
        have hz' : (1 - 2 * c) * (1 - Z m) = 0 := by
          linarith only [h₁, h₂, hx, hy, hz, he, he']
        have hyy : 1 - Y m = 0 :=
          (mul_eq_zero.mp hy').resolve_left (by rw [he']; exact ht.ne')
        have hzz : 1 - Z m = 0 :=
          (mul_eq_zero.mp hz').resolve_left ht.ne'
        rw [hyy, hzz] at h₁
        linarith only [h₁, hx, he, hc]
      exact ⟨he.trans hc', he'.trans hc', hc'⟩
  obtain ⟨ha', hb', hc'⟩ := hcenter
  let Q : AAProbes := fun r t u => P (!r) t u
  have hQ : aaTests (fun i => 1 - X i) Y Z a b c Q := by
    intro r t u
    have hh := hP (!r) t u
    unfold aaProbeAt at hh ⊢
    cases r <;>
      simp only [Q, aaOffset, ha', Bool.not_false, Bool.not_true,
        Bool.false_eq_true, if_true, if_false] at hh ⊢ <;>
      linarith only [hh]
  obtain ⟨hB, hG, hH, hI, _⟩ :=
    aa_test_face (fun i => 1 - X i) Y Z (aa_unit_compl X hX)
      hY hZ a b c ha hab hbc hc Q hQ
  cases z
  · have h₁ := hhead false true false (hbad false true false rfl hC)
    have h₂ := hhead false false true (hbad false false true rfl hD)
    have h₃ := hhead true false false (hbad true false false rfl hB)
    have h₄ := hhead true true true (hbad true true true rfl hI)
    simp only [aaHead, Bool.false_eq_true, if_false, if_true, ha', hb', hc']
      at h₁ h₂ h₃ h₄
    linarith only [h₁, h₂, h₃, h₄]
  · have h₁ := hhead false false false (hbad false false false rfl hA)
    have h₂ := hhead false true true (hbad false true true rfl hF)
    have h₃ := hhead true true false (hbad true true false rfl hG)
    have h₄ := hhead true false true (hbad true false true rfl hH)
    simp only [aaHead, Bool.false_eq_true, if_false, if_true, ha', hb', hc']
      at h₁ h₂ h₃ h₄
    linarith only [h₁, h₂, h₃, h₄]

private theorem aa_cube_coordinates {d : ℕ} (x : Fin d → ℝ)
    (hf : (aaFrac x).card = 3) :
    ∃ j k l : Fin d, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ aaFrac x = {j, k, l} ∧
      aaRad (x j) ≤ aaRad (x k) ∧ aaRad (x k) ≤ aaRad (x l) := by
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (aaFrac x)
    (fun i => aaRad (x i)) (Finset.card_pos.mp (by omega))
  have hs : ((aaFrac x).erase j).card = 2 := by
    rw [Finset.card_erase_of_mem hj, hf]
  obtain ⟨k, l, hkl, he⟩ := Finset.card_eq_two.mp hs
  have hk : k ∈ (aaFrac x).erase j := by simp [he]
  have hl : l ∈ (aaFrac x).erase j := by simp [he]
  obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
  obtain ⟨hlj, hl'⟩ := Finset.mem_erase.mp hl
  have hset : aaFrac x = {j, k, l} := by
    rw [← he, Finset.insert_erase hj]
  rcases le_total (aaRad (x k)) (aaRad (x l)) with h | h
  · exact ⟨j, k, l, hkj.symm, hlj.symm, hkl, hset, hmin k hk', h⟩
  · refine ⟨j, l, k, hlj.symm, hkj.symm, hkl.symm, ?_, hmin l hl', h⟩
    rw [hset, Finset.pair_comm k l]

private def aaFlip {d : ℕ} (b : AACorner d) (k : Fin d) (z : Bool) :
    AACorner d :=
  if z then aaTurn b k else b

private theorem aa_flip_face {d : ℕ} (x : Fin d → ℝ)
    (b : AACorner d) (hb : aaFace x b) (k : Fin d)
    (hk : k ∈ aaFrac x) (z : Bool) :
    aaFace x (aaFlip b k z) := by
  cases z
  · exact hb
  · exact aa_turn_face x b hb k hk

private theorem aa_flip_parity {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (b : AACorner d) (k : Fin d) (z : Bool) :
    (aaAt L s (aaFlip b k z)).even = aaToggle (aaAt L s b).even z := by
  cases z
  · rfl
  · have hn := aa_turn_parity L s b k
    change (aaAt L s (aaTurn b k)).even = !(aaAt L s b).even
    cases h₁ : (aaAt L s (aaTurn b k)).even <;>
      cases h₂ : (aaAt L s b).even <;> simp_all

private def aaCubeCorner {d : ℕ} (o : AACorner d) (j k l : Fin d)
    (r t u : Bool) : AACorner d :=
  aaFlip (aaFlip (aaFlip o j r) k t) l u

private theorem aa_cube_corner_face {d : ℕ} (x : Fin d → ℝ)
    (o : AACorner d) (ho : aaFace x o) (j k l : Fin d)
    (hj : j ∈ aaFrac x) (hk : k ∈ aaFrac x) (hl : l ∈ aaFrac x)
    (r t u : Bool) :
    aaFace x (aaCubeCorner o j k l r t u) :=
  aa_flip_face x _ (aa_flip_face x _ (aa_flip_face x o ho j hj r) k hk t) l hl u

private theorem aa_cube_corner_parity {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (o : AACorner d) (j k l : Fin d) (e r t u : Bool)
    (h : aaLocalParity r t u = decide ((aaAt L s o).even = e)) :
    (aaAt L s (aaCubeCorner o j k l r t u)).even = e := by
  unfold aaCubeCorner
  rw [aa_flip_parity, aa_flip_parity, aa_flip_parity]
  cases hp : (aaAt L s o).even <;> cases e <;>
    cases r <;> cases t <;> cases u <;>
    simp [aaLocalParity, aaToggle, hp] at h ⊢

private def aaReflectSlope {d : ℕ} (L : AAForms d) (o : AACorner d)
    (e : Bool) (k : Fin d) (i : Fin 4) : ℝ :=
  (if e then (1 : ℝ) else -1) * (if o k then (-1 : ℝ) else 1) *
    intervalSlope L i k

private def aaCubeSlope {d : ℕ} (L : AAForms d) (o : AACorner d)
    (e : Bool) (k : Fin d) (i : Fin 4) : ℝ :=
  aaReflectSlope L o e k i -
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (aaReflectSlope L o e k)

private theorem aa_cube_slope_unit {d : ℕ} (L : AAForms d)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (o : AACorner d) (e : Bool) (k : Fin d) :
    aaUnitRow (aaCubeSlope L o e k) := by
  let f := aaReflectSlope L o e k
  intro i
  constructor
  · exact sub_nonneg.mpr (Finset.inf'_le f (Finset.mem_univ i))
  · change f i - Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ f ≤ 1
    rw [sub_le_comm]
    apply Finset.le_inf'
    intro j _
    obtain ⟨h₁, h₂⟩ := abs_le.mp (aa_slope_bound L hLe i j k)
    unfold f aaReflectSlope
    cases e <;> cases h : o k <;>
      simp only [h, Bool.false_eq_true, if_false, if_true] <;> linarith

private theorem aa_cube_slope_term {d : ℕ} (L : AAForms d)
    (x : Fin d → ℝ) (o : AACorner d)
    (ho : ∀ k, o k = decide (1 / 2 < x k))
    (e : Bool) (k : Fin d) (i j : Fin 4) (z : Bool)
    (b : AACorner d) (hb : b k = aaToggle (o k) z) :
    aaOffset (aaRad (x k)) z *
      (aaCubeSlope L o e k i - aaCubeSlope L o e k j) =
      (if e then (1 : ℝ) else -1) *
        ((cornerVec b k - x k) * intervalSlope L i k -
          (cornerVec b k - x k) * intervalSlope L j k) := by
  unfold aaCubeSlope
  rw [sub_sub_sub_cancel_right]
  unfold aaReflectSlope
  by_cases h : 1 / 2 < x k
  · have he : o k = true := by
      rw [ho]
      exact decide_eq_true h
    have hr : aaRad (x k) = 1 - x k := min_eq_right (by linarith)
    cases z <;> cases e <;>
      simp [cornerVec, hb, aaToggle, he, aaOffset, hr] <;> ring
  · have he : o k = false := by
      rw [ho]
      exact decide_eq_false h
    have hr : aaRad (x k) = x k := min_eq_left (by linarith)
    cases z <;> cases e <;>
      simp [cornerVec, hb, aaToggle, he, aaOffset, hr] <;> ring

private theorem aa_flip_value {d : ℕ} (o : AACorner d) (k : Fin d)
    (z : Bool) : aaFlip o k z k = aaToggle (o k) z := by
  cases z <;> simp [aaFlip, aaTurn, aaToggle]

private theorem aa_flip_other {d : ℕ} (o : AACorner d) (k j : Fin d)
    (z : Bool) (h : j ≠ k) : aaFlip o k z j = o j := by
  cases z <;> simp [aaFlip, aaTurn, h]

private theorem aa_cube_displacement {d : ℕ} (L : AAForms d)
    (x : Fin d → ℝ) (hx : x ∈ unitCube d)
    (o : AACorner d) (ho : ∀ k, o k = decide (1 / 2 < x k))
    (e : Bool) (j k l : Fin d) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hf : aaFrac x = {j, k, l})
    (r t u : Bool) (b : AACorner d) (hb : aaFace x b)
    (he : b = aaCubeCorner o j k l r t u) (i m : Fin 4) :
    aaOffset (aaRad (x j)) r *
        (aaCubeSlope L o e j i - aaCubeSlope L o e j m) +
      aaOffset (aaRad (x k)) t *
        (aaCubeSlope L o e k i - aaCubeSlope L o e k m) +
      aaOffset (aaRad (x l)) u *
        (aaCubeSlope L o e l i - aaCubeSlope L o e l m) =
      (if e then (1 : ℝ) else -1) *
        ((L i (cornerVec b) - L i x) - (L m (cornerVec b) - L m x)) := by
  have bj : b j = aaToggle (o j) r := by
    rw [he, aaCubeCorner, aa_flip_other _ _ _ _ hjl,
      aa_flip_other _ _ _ _ hjk, aa_flip_value]
  have bk : b k = aaToggle (o k) t := by
    rw [he, aaCubeCorner, aa_flip_other _ _ _ _ hkl, aa_flip_value,
      aa_flip_other _ _ _ _ hjk.symm]
  have bl : b l = aaToggle (o l) u := by
    rw [he, aaCubeCorner, aa_flip_value, aa_flip_other _ _ _ _ hkl.symm,
      aa_flip_other _ _ _ _ hjl.symm]
  have hrow (v : Fin 4) :
      L v (cornerVec b) - L v x =
        (cornerVec b j - x j) * intervalSlope L v j +
        ((cornerVec b k - x k) * intervalSlope L v k +
          (cornerVec b l - x l) * intervalSlope L v l) := by
    have h := aa_affine_displacement L v x (cornerVec b)
    have hsum :
        (∑ w ∈ aaFrac x, (cornerVec b w - x w) * intervalSlope L v w) =
        ∑ w, (cornerVec b w - x w) * intervalSlope L v w := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      rw [aa_face_value x hx b hb w hw, sub_self, zero_mul]
    rw [← hsum, hf, Finset.sum_insert (by simp [hjk, hjl]),
      Finset.sum_insert (by simp [hkl]), Finset.sum_singleton] at h
    linarith only [h]
  rw [aa_cube_slope_term L x o ho e j i m r b bj,
    aa_cube_slope_term L x o ho e k i m t b bk,
    aa_cube_slope_term L x o ho e l i m u b bl, hrow i, hrow m]
  ring

private theorem aa_cube_probe {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1)
    (x : Fin d → ℝ) (e : Bool) (t : ℝ)
    (ht : ∀ i, (if e then L i x else L i x + s i) = t)
    (b : AACorner d) (hg : 0 ≤ (aaAt L s b).g) :
    ∃ P : AAProbe, P.g = (aaAt L s b).g ∧
      ((aaAt L s b).even = e → P.i = aaColor (aaAt L s b)) ∧
      1 + P.g ≤ (if e then (1 : ℝ) else -1) *
        ((L P.i (cornerVec b) - L P.i x) -
          (L P.j (cornerVec b) - L P.j x)) := by
  let a := aaAt L s b
  have ha : AARegular a := aa_regular L s b
  have hex : ∃ i, aaSide e a i = 0 ∧ (a.even = e → i = aaColor a) := by
    by_cases he : a.even = e
    · exact ⟨aaColor a, aa_side_color e a ha he, fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := (aa_side_regular e a ha).2
      exact ⟨i, hi, fun h => (he h).elim⟩
  obtain ⟨i, hi, hcol⟩ := hex
  obtain ⟨j, hj⟩ := (aa_side_regular (!e) a ha).2
  have hs : 1 ≤ s j := by
    rw [← hmin]
    exact Finset.inf'_le s (Finset.mem_univ j)
  refine ⟨⟨i, j, a.g, hg⟩, rfl, hcol, ?_⟩
  change 1 + a.g ≤ (if e then (1 : ℝ) else -1) *
    ((L i (cornerVec b) - L i x) - (L j (cornerVec b) - L j x))
  have hti := ht i
  have htj := ht j
  cases e <;>
    simp only [a, aaSide, aaAt, intervalLowerSlack, intervalUpperSlack,
      intervalGap, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true] at hi hj hti htj ⊢ <;>
    linarith only [hi, hj, hti, htj, hs]

private theorem aa_cube_colors {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (x : Fin d → ℝ) (hx : x ∈ unitCube d)
    (hf : (aaFrac x).card = 3)
    (e : Bool) (t : ℝ)
    (ht : ∀ i, (if e then L i x else L i x + s i) = t)
    (hcross : ∀ b : AACorner d, aaFace x b → 0 ≤ (aaAt L s b).g) :
    ∃ u v : AACorner d, aaFace x u ∧ aaFace x v ∧
      (aaAt L s u).g = 0 ∧ (aaAt L s v).g = 0 ∧
      (aaAt L s u).even = e ∧ (aaAt L s v).even = e ∧
      aaColor (aaAt L s u) ≠ aaColor (aaAt L s v) := by
  obtain ⟨j, k, l, hjk, hjl, hkl, hset, hab, hbc⟩ :=
    aa_cube_coordinates x hf
  have hj : j ∈ aaFrac x := by simp [hset]
  have hk : k ∈ aaFrac x := by simp [hset]
  have hl : l ∈ aaFrac x := by simp [hset]
  have hj' := (Finset.mem_filter.mp hj).2
  have ha : 0 < aaRad (x j) := lt_min hj'.1 (sub_pos.mpr hj'.2)
  have hc : aaRad (x l) ≤ 1 / 2 := by
    unfold aaRad
    rcases le_total (x l) (1 - x l) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  let o : AACorner d := fun i => decide (1 / 2 < x i)
  have ho : aaFace x o := by
    intro i
    constructor
    · intro hi
      norm_num [o, hi]
    · intro hi
      norm_num [o, hi]
  let V := aaCubeCorner o j k l
  have hface (r v w : Bool) : aaFace x (V r v w) :=
    aa_cube_corner_face x o ho j k l hj hk hl r v w
  have hprobes (r v w : Bool) :
      ∃ P : AAProbe, P.g = (aaAt L s (V r v w)).g ∧
        ((aaAt L s (V r v w)).even = e →
          P.i = aaColor (aaAt L s (V r v w))) ∧
        1 + P.g ≤ (if e then (1 : ℝ) else -1) *
          ((L P.i (cornerVec (V r v w)) - L P.i x) -
            (L P.j (cornerVec (V r v w)) - L P.j x)) :=
    aa_cube_probe L s hmin x e t ht _ (hcross _ (hface r v w))
  choose P hgap hcolor hgain using hprobes
  let X := aaCubeSlope L o e j
  let Y := aaCubeSlope L o e k
  let Z := aaCubeSlope L o e l
  have hX : aaUnitRow X := aa_cube_slope_unit L hLe o e j
  have hY : aaUnitRow Y := aa_cube_slope_unit L hLe o e k
  have hZ : aaUnitRow Z := aa_cube_slope_unit L hLe o e l
  have hP : aaTests X Y Z (aaRad (x j)) (aaRad (x k)) (aaRad (x l)) P := by
    intro r v w
    unfold aaProbeAt
    have hh := aa_cube_displacement L x hx o (fun _ => rfl) e j k l
      hjk hjl hkl hset r v w (V r v w) (hface r v w) rfl
      (P r v w).i (P r v w).j
    exact (hgain r v w).trans hh.ge
  have hfind (m : Fin 4) :
      ∃ b : AACorner d, aaFace x b ∧ (aaAt L s b).g = 0 ∧
        (aaAt L s b).even = e ∧ aaColor (aaAt L s b) ≠ m := by
    obtain ⟨r, v, w, hpar, hg, hm⟩ :=
      aa_cube_diverse X Y Z hX hY hZ _ _ _ ha hab hbc hc P hP
        (decide ((aaAt L s o).even = e)) m
    have he : (aaAt L s (V r v w)).even = e :=
      aa_cube_corner_parity L s o j k l e r v w hpar
    refine ⟨V r v w, hface r v w, (hgap r v w).symm.trans hg, he, ?_⟩
    rw [← hcolor r v w he]
    exact hm
  obtain ⟨u, hu, hgu, heu, _⟩ := hfind 0
  obtain ⟨v, hv, hgv, hev, hne⟩ := hfind (aaColor (aaAt L s u))
  exact ⟨u, v, hu, hv, hgu, hgv, heu, hev, hne.symm⟩

private theorem aa_pure_cube {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice)
    (p : AAPoint d) (hp : p ∈ movingIntervalsBody L s)
    (hpure : ¬(aaReq L s p).1.Nonempty ∨ ¬(aaReq L s p).2.Nonempty)
    (hf : (aaFrac p.1).card = 3)
    (hrank : 4 ≤ (aaReq L s p).1.card + (aaReq L s p).2.card) :
    aaHit L s second c p.1 (aaReq L s p) := by
  by_cases hcross : ∀ b : AACorner d, aaFace p.1 b → 0 ≤ (aaAt L s b).g
  · have hrows :
        ∃ e : Bool, (aaReq L s p) ≤ (if e then aaPurePlus else aaPureMinus) ∧
          ∀ i, (if e then L i p.1 else L i p.1 + s i) = p.2 := by
      rcases hpure with hi | hj
      · have hempty := Finset.not_nonempty_iff_eq_empty.mp hi
        rw [hempty, Finset.card_empty, zero_add] at hrank
        have hall : (aaReq L s p).2 = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          simpa using hrank
        refine ⟨false, ?_, ?_⟩
        · exact ⟨by simp [aaPureMinus, hempty], Finset.subset_univ _⟩
        · intro i
          have hi' : i ∈ (aaReq L s p).2 := by rw [hall]; simp
          exact ((Finset.mem_filter.mp hi').2).symm
      · have hempty := Finset.not_nonempty_iff_eq_empty.mp hj
        rw [hempty, Finset.card_empty, add_zero] at hrank
        have hall : (aaReq L s p).1 = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          simpa using hrank
        refine ⟨true, ?_, ?_⟩
        · exact ⟨Finset.subset_univ _, by simp [aaPurePlus, hempty]⟩
        · intro i
          have hi' : i ∈ (aaReq L s p).1 := by rw [hall]; simp
          exact ((Finset.mem_filter.mp hi').2).symm
    obtain ⟨e, hr, ht⟩ := hrows
    obtain ⟨u, v, hu, hv, hgu, hgv, heu, hev, hcolor⟩ :=
      aa_cube_colors L s hmin hLe p.1 hp.1 hf e p.2 ht hcross
    by_cases hc : aaColor (aaAt L s u) = c.2.2
    · have hc' : aaColor (aaAt L s v) ≠ c.2.2 := by
        intro he
        exact hcolor (hc.trans he.symm)
      exact ⟨v, hv, aa_flat_color_accept _ second c e _ hgv hev hr hc'⟩
    · exact ⟨u, hu, aa_flat_color_accept _ second c e _ hgu heu hr hc⟩
  · push Not at hcross
    obtain ⟨b, hb, hg⟩ := hcross
    exact ⟨b, hb, aa_open_accept _ _ _ hg hpure⟩

private theorem aa_pure_nontrivial_face {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice)
    (p : AAPoint d) (hp : IsVertex (movingIntervalsBody L s) p)
    (hpure : ¬(aaReq L s p).1.Nonempty ∨ ¬(aaReq L s p).2.Nonempty)
    (hind : IntervalColsIndep L (aaFrac p.1))
    (hf : 1 ≤ (aaFrac p.1).card) (hf3 : (aaFrac p.1).card ≤ 3)
    (hrank : (aaFrac p.1).card + 1 ≤
      (aaReq L s p).1.card + (aaReq L s p).2.card) :
    aaHit L s second c p.1 (aaReq L s p) := by
  by_cases hf1 : (aaFrac p.1).card = 1
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hf1
    exact aa_pure_near_pair L s hLe second c p hp.1 hpure k
      (by simp [hk]) (aa_edge_dist p.1 hp.1.1 k hk)
  by_cases hf2 : (aaFrac p.1).card = 2
  · obtain ⟨j, k, hjk, hset⟩ := Finset.card_eq_two.mp hf2
    rcases lt_trichotomy (aaRad (p.1 j)) (aaRad (p.1 k)) with h | h | h
    · exact aa_pure_near_pair L s hLe second c p hp.1 hpure k
        (by simp [hset]) (aa_square_dist p.1 hp.1.1 j k hjk hset h)
    · exact aa_pure_diagonal L s hNorm hmin hLe second c p hp hpure hind
        j k hjk hset h (by omega)
    · have hset' : aaFrac p.1 = {k, j} := by
        rw [hset, Finset.pair_comm]
      exact aa_pure_near_pair L s hLe second c p hp.1 hpure j
        (by simp [hset']) (aa_square_dist p.1 hp.1.1 k j hjk.symm hset' h)
  · exact aa_pure_cube L s hmin hLe second c p hp.1 hpure
      (by omega) (by omega)

private def aaG (a : AAData) (i j : Fin 4) : ℝ :=
  a.g - a.D i - a.E j

private theorem aa_gap_identity {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (x : Fin d → ℝ) (i j : Fin 4) :
    intervalGap L s x - intervalLowerSlack L i x - intervalUpperSlack L s j x =
      L i x - (L j x + s j) := by
  unfold intervalGap intervalLowerSlack intervalUpperSlack
  ring

private theorem aa_G_corner {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (b : AACorner d) (i j : Fin 4) :
    aaG (aaAt L s b) i j = L i (cornerVec b) - (L j (cornerVec b) + s j) :=
  aa_gap_identity L s (cornerVec b) i j

private theorem aa_plus_of_small (a : AAData) (r : AAReq)
    (hsmall : aaSmall a r) (hE : ∀ j ∈ r.2, a.E j ≤ a.g) :
    r ≤ aaPlus a := by
  constructor
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hsmall.1 i hi)⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      aa_narrow_of_small (hsmall.2 j hj) (hE j hj)⟩

private theorem aa_minus_of_small (a : AAData) (r : AAReq)
    (hsmall : aaSmall a r) (hD : ∀ i ∈ r.1, a.D i ≤ a.g) :
    r ≤ aaMinus a := by
  constructor
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      aa_narrow_of_small (hsmall.1 i hi) (hD i hi)⟩
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hsmall.2 j hj)⟩

private theorem aa_mixed_miss (a : AAData) (ha : AARegular a)
    (n : ℕ) (r : AAReq) (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hsmall : aaSmall a r) (hbad : ¬aaAccept a (aaMenu a n) r) :
    (∃ i ∈ r.1, a.g < a.D i) ∨ (∃ j ∈ r.2, a.g < a.E j) := by
  by_contra! h
  obtain ⟨hD, hE⟩ := h
  obtain ⟨i, hii⟩ := hi
  have hg := (ha.nonnegD i).trans (hD i hii)
  apply hbad
  rcases eq_or_lt_of_le hg with he | he
  · apply aa_accept_extreme a n r hg ⟨i, hii⟩ hj
    · intro k hk
      exact le_antisymm ((hD k hk).trans he.ge) (ha.nonnegD k)
    · intro k hk
      exact le_antisymm ((hE k hk).trans he.ge) (ha.nonnegE k)
  · have hp := aa_plus_of_small a r hsmall hE
    have hm := aa_minus_of_small a r hsmall hD
    exact aa_positive_line a ha he n r (Or.inl hp) (fun _ _ => ⟨hp, hm⟩)

private theorem aa_negative_pair (a : AAData) (ha : AARegular a)
    (n : ℕ) (r : AAReq) (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hsmall : aaSmall a r) (hbad : ¬aaAccept a (aaMenu a n) r) :
    ∃ i ∈ r.1, ∃ j ∈ r.2, aaG a i j < 0 := by
  rcases aa_mixed_miss a ha n r hi hj hsmall hbad with
    ⟨i, hii, hD⟩ | ⟨j, hjj, hE⟩
  · obtain ⟨j, hjj⟩ := hj
    refine ⟨i, hii, j, hjj, ?_⟩
    unfold aaG
    linarith [ha.nonnegE j]
  · obtain ⟨i, hii⟩ := hi
    refine ⟨i, hii, j, hjj, ?_⟩
    unfold aaG
    linarith [ha.nonnegD i]

private theorem aa_stable_miss (a : AAData) (ha : AARegular a)
    (second : Bool) (c : AAChoice) (hs : aaStable a second c)
    (r : AAReq) (hg : 0 < a.g) (hsmall : aaSmall a r)
    (hbad : ¬aaAccept a (aaMenu a (aaFee a second c)) r) :
    (∃ i ∈ r.1, a.g < a.D i) ∧ (∃ j ∈ r.2, a.g < a.E j) := by
  constructor
  · by_contra! hD
    exact hbad (aa_stable_line a ha hg second c hs r
      (Or.inr (aa_minus_of_small a r hsmall hD)))
  · by_contra! hE
    exact hbad (aa_stable_line a ha hg second c hs r
      (Or.inl (aa_plus_of_small a r hsmall hE)))

private theorem aa_edge_accept (a b : AAData) (ha : AARegular a)
    (hb : AARegular b) (second : Bool) (c : AAChoice)
    (hs : aaStable b second c) (r : AAReq)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (ha' : aaSmall a r) (hb' : aaSmall b r)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hmix : ∀ i ∈ r.1, ∀ j ∈ r.2, 0 ≤ u * aaG a i j + v * aaG b i j) :
    aaAccept a (aaMenu a (aaFee a second c)) r ∨
      aaAccept b (aaMenu b (aaFee b second c)) r := by
  by_contra! hbad
  obtain ⟨hba, hbb⟩ := hbad
  have hcontra (i j : Fin 4) (hii : i ∈ r.1) (hjj : j ∈ r.2)
      (h1 : aaG a i j < 0) (h2 : aaG b i j ≤ 0) : False := by
    have h3 := mul_neg_of_pos_of_neg hu h1
    have h4 := mul_nonpos_of_nonneg_of_nonpos hv.le h2
    exact (not_le_of_gt (add_neg_of_neg_of_nonpos h3 h4)) (hmix i hii j hjj)
  by_cases hgb : 0 < b.g
  · obtain ⟨⟨ib, hib, hDb⟩, ⟨jb, hjb, hEb⟩⟩ :=
      aa_stable_miss b hb second c hs r hgb hb' hbb
    rcases aa_mixed_miss a ha _ r hi hj ha' hba with
      ⟨ia, hia, hDa⟩ | ⟨ja, hja, hEa⟩
    · apply hcontra ia jb hia hjb
      · unfold aaG
        linarith [ha.nonnegE jb]
      · unfold aaG
        linarith [hb.nonnegD ia]
    · apply hcontra ib ja hib hja
      · unfold aaG
        linarith [ha.nonnegD ib]
      · unfold aaG
        linarith [hb.nonnegE ja]
  · obtain ⟨i, hii, j, hjj, hneg⟩ :=
      aa_negative_pair a ha _ r hi hj ha' hba
    apply hcontra i j hii hjj hneg
    unfold aaG
    linarith [hb.nonnegD i, hb.nonnegE j, not_lt.mp hgb]

private theorem aa_mixed_edge {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice) (q : Fin d → ℝ) (r : AAReq)
    (hq : q ∈ unitCube d) (hf : (aaFrac q).card = 1)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hD : ∀ i ∈ r.1, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ r.2, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q) :
    aaHit L s second c q r := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hf
  have hkm : k ∈ aaFrac q := by simp [hk]
  have ht := (Finset.mem_filter.mp hkm).2
  let u := aaEnd q k false
  let v := aaEnd q k true
  let a := aaAt L s u
  let b := aaAt L s v
  have hu : aaFace q u := aa_end_face q k hkm false
  have hv : aaFace q v := aa_end_face q k hkm true
  have ha : AARegular a := aa_regular L s u
  have hb : AARegular b := aa_regular L s v
  have ha' : aaSmall a r :=
    aa_small_of_close L s hLe q r hD hE u (aa_edge_dist q hq k hk false)
  have hb' : aaSmall b r :=
    aa_small_of_close L s hLe q r hD hE v (aa_edge_dist q hq k hk true)
  have hmix (i : Fin 4) (hii : i ∈ r.1) (j : Fin 4) (hjj : j ∈ r.2) :
      0 ≤ (1 - q k) * aaG a i j + q k * aaG b i j := by
    have hrow (l : Fin 4) :
        L l q = (1 - q k) * L l (cornerVec u) + q k * L l (cornerVec v) := by
      have hh := aa_affine_mix (L l) (1 - q k) (q k)
        (cornerVec u) (cornerVec v) (by ring)
      have he : (1 - q k) • cornerVec u + q k • cornerVec v = q :=
        aa_edge_mix q hq k hk
      rw [he] at hh
      exact hh
    have hh := aa_gap_identity L s q i j
    rw [hD i hii, hE j hjj, sub_zero, sub_zero] at hh
    change 0 ≤ (1 - q k) * aaG (aaAt L s u) i j +
      q k * aaG (aaAt L s v) i j
    rw [aa_G_corner, aa_G_corner]
    linarith only [hg, hh, hrow i, hrow j]
  have hpar : a.even ≠ b.even := aa_end_parity L s q k
  by_cases hstable : aaStable b second c
  · rcases aa_edge_accept a b ha hb second c hstable r hi hj ha' hb'
        (1 - q k) (q k) (sub_pos.mpr ht.2) ht.1 hmix with h | h
    · exact ⟨u, hu, h⟩
    · exact ⟨v, hv, h⟩
  · have hs : aaStable a second c := by
      right
      intro he
      apply hstable
      right
      intro he'
      exact hpar (he.trans he'.symm)
    have hmix' (i : Fin 4) (hii : i ∈ r.1) (j : Fin 4) (hjj : j ∈ r.2) :
        0 ≤ q k * aaG b i j + (1 - q k) * aaG a i j := by
      rw [add_comm]
      exact hmix i hii j hjj
    rcases aa_edge_accept b a hb ha second c hs r hi hj hb' ha'
        (q k) (1 - q k) ht.1 (sub_pos.mpr ht.2) hmix' with h | h
    · exact ⟨v, hv, h⟩
    · exact ⟨u, hu, h⟩

private theorem aa_narrow_wide {g x : ℝ} (h : aaNarrow g x) :
    aaWide g x := by
  rcases h with ⟨hg, hx⟩ | ⟨hg, hx⟩ | ⟨hg, hx⟩
  · exact Or.inl (hx.trans_lt hg)
  · exact Or.inl hx
  · exact Or.inr ⟨hg.le, hx⟩

private theorem aa_plus_le_iff (a : AAData) :
    aaPlus a ≤ aaMinus a ↔
      ∀ i, aaWide a.g (a.D i) → aaNarrow a.g (a.D i) := by
  constructor
  · intro h i hi
    have hh : i ∈ (aaPlus a).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact (Finset.mem_filter.mp (h.1 hh)).2
  · intro h
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, aa_narrow_wide (Finset.mem_filter.mp hj).2⟩

private theorem aa_minus_le_iff (a : AAData) :
    aaMinus a ≤ aaPlus a ↔
      ∀ j, aaWide a.g (a.E j) → aaNarrow a.g (a.E j) := by
  constructor
  · intro h j hj
    have hh : j ∈ (aaMinus a).2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    exact (Finset.mem_filter.mp (h.2 hh)).2
  · intro h
    constructor
    · intro i hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, aa_narrow_wide (Finset.mem_filter.mp hi).2⟩
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h j (Finset.mem_filter.mp hj).2⟩

private theorem aa_exclusive (a : AAData) (hn : ¬aaNested a) :
    (∃ i, aaWide a.g (a.D i) ∧ ¬aaNarrow a.g (a.D i)) ∧
    (∃ j, aaWide a.g (a.E j) ∧ ¬aaNarrow a.g (a.E j)) := by
  constructor
  · by_contra! h
    exact hn (Or.inl ((aa_plus_le_iff a).mpr h))
  · by_contra! h
    exact hn (Or.inr ((aa_minus_le_iff a).mpr h))

private theorem aa_exclusive_gap {g x : ℝ}
    (hw : aaWide g x) (hn : ¬aaNarrow g x) : g ≤ 1 := by
  by_contra! h
  apply hn
  right
  right
  exact ⟨h, hw.elim (fun hx => hx.le) (fun hx => hx.2)⟩

private def aaSharedD (a : AAData) : Finset (Fin 4) :=
  (aaPlus a).1 ∩ (aaMinus a).1

private def aaSharedE (a : AAData) : Finset (Fin 4) :=
  (aaPlus a).2 ∩ (aaMinus a).2

private theorem aa_shared_D (a : AAData) (i : Fin 4) :
    i ∈ aaSharedD a ↔ aaNarrow a.g (a.D i) := by
  constructor
  · intro hi
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).2).2
  · intro hi
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, aa_narrow_wide hi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private theorem aa_shared_E (a : AAData) (i : Fin 4) :
    i ∈ aaSharedE a ↔ aaNarrow a.g (a.E i) := by
  constructor
  · intro hi
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2
  · intro hi
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, aa_narrow_wide hi⟩⟩

private theorem aa_shared_card (a : AAData)
    (hlen : ∀ i, 1 + a.g ≤ a.D i + a.E i)
    (hn : ¬aaNested a) :
    (aaSharedD a).card + (aaSharedE a).card ≤ 3 := by
  have hd : Disjoint (aaSharedD a) (aaSharedE a) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hh := aa_wide_narrow (aa_narrow_wide ((aa_shared_D a i).mp hi))
      ((aa_shared_E a i).mp hj)
    exact (not_lt_of_ge (hlen i)) hh
  obtain ⟨i, hw, hnot⟩ := (aa_exclusive a hn).1
  have hi : i ∉ aaSharedD a ∪ aaSharedE a := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hnot ((aa_shared_D a i).mp h)
    · exact (not_lt_of_ge (hlen i))
        (aa_wide_narrow hw ((aa_shared_E a i).mp h))
  have hcard := Finset.card_le_card
    (Finset.subset_univ (insert i (aaSharedD a ∪ aaSharedE a)))
  rw [Finset.card_insert_of_notMem hi, Finset.card_union_of_disjoint hd] at hcard
  have hfour : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  omega

private def aaSingle (R : Finset (Fin 4)) (X : Fin 4 → ℝ) : Prop :=
  ∀ i ∈ R, X i = 0 ∧ ∀ j ∈ R, j = i

private theorem aa_single_of_card (R T : Finset (Fin 4))
    (X : Fin 4 → ℝ) (hsub : R ⊆ T)
    (hz : ∃ i, X i = 0 ∧ i ∈ T) (hcard : T.card ≤ 1) :
    aaSingle R X := by
  obtain ⟨k, hk, hkt⟩ := hz
  intro i hi
  have he : i = k := Finset.card_le_one.mp hcard i (hsub hi) k hkt
  exact ⟨by rw [he]; exact hk,
    fun j hj => Finset.card_le_one.mp hcard j (hsub hj) i (hsub hi)⟩

private theorem aa_lost_line (a : AAData) (ha : AARegular a)
    (second : Bool) (c : AAChoice) (r : AAReq)
    (hg : 0 < a.g)
    (hline : r ≤ aaPlus a ∨ r ≤ aaMinus a)
    (hbad : ¬aaAccept a (aaMenu a (aaFee a second c)) r) :
    second = true ∧ a.even = c.1 ∧ aaTied a = c.2.1 ∧
      ¬aaNested a ∧ ¬r ≤ aaPick a := by
  have hsel : aaFee a second c = 1 ∧ ¬aaNested a := by
    by_contra hn
    apply hbad
    apply aa_positive_line a ha hg _ r hline
    intro hfee hnest
    exact (hn ⟨hfee, hnest⟩).elim
  have hfee := hsel.1
  have hn := hsel.2
  have hpick : ¬r ≤ aaPick a := by
    intro h
    apply hbad
    rw [aaMenu, if_neg (not_lt.mpr hg.le), if_neg hg.ne', if_pos hfee]
    exact h
  simp [aaFee, aaPrice, not_lt.mpr hg.le, hg.ne', hn] at hfee
  exact ⟨hfee.1, hfee.2.1, hfee.2.2, hn, hpick⟩

private structure AAReject (a : AAData) (r : AAReq)
    (second parity : Bool) : Prop where
  regular : AARegular a
  length : ∀ i, 1 + a.g ≤ a.D i + a.E i
  miss : aaSmall a r →
    (∃ i ∈ r.1, a.g < a.D i) ∨ (∃ j ∈ r.2, a.g < a.E j)
  plus : 0 < a.g → r ≤ aaPlus a →
    second = true ∧ a.even = parity ∧ aaSingle r.2 a.E
  minus : 0 < a.g → r ≤ aaMinus a →
    second = true ∧ a.even = parity ∧ aaSingle r.1 a.D
  full : second = true → a.even ≠ parity → 0 < a.g → aaFits a r →
    (∃ i, aaWide a.g (a.D i) ∧ ¬aaNarrow a.g (a.D i)) ∧
    (∃ j, aaWide a.g (a.E j) ∧ ¬aaNarrow a.g (a.E j))

private theorem aa_reject {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1) (b : AACorner d)
    (second : Bool) (c : AAChoice) (r : AAReq)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hbad : ¬aaAccept (aaAt L s b)
      (aaMenu (aaAt L s b) (aaFee (aaAt L s b) second c)) r) :
    AAReject (aaAt L s b) r second c.1 := by
  let a := aaAt L s b
  have ha : AARegular a := aa_regular L s b
  have hlen (i : Fin 4) : 1 + a.g ≤ a.D i + a.E i := by
    have hs : 1 ≤ s i := by
      rw [← hmin]
      exact Finset.inf'_le s (Finset.mem_univ i)
    simp only [a, aaAt, intervalLowerSlack, intervalUpperSlack, intervalGap]
    linarith only [hs]
  refine ⟨ha, hlen, fun hs => aa_mixed_miss a ha _ r hi hj hs hbad, ?_, ?_, ?_⟩
  · intro hg hp
    obtain ⟨hs, he, _, hn, hnot⟩ :=
      aa_lost_line a ha second c r hg (Or.inl hp) hbad
    refine ⟨hs, he, ?_⟩
    have hcard : (aaSharedE a).card ≤ 1 := by
      by_contra! h
      have h₂ : 2 ≤ ((aaPlus a).2 ∩ (aaMinus a).2).card := h
      apply hnot
      rw [aaPick, if_neg (fun h => hn (Or.inr h)),
        if_neg (fun h => hn (Or.inl h)), if_pos h₂]
      exact hp
    apply aa_single_of_card r.2 (aaSharedE a) a.E _ _ hcard
    · intro j hj'
      exact (aa_shared_E a j).mpr (Finset.mem_filter.mp (hp.2 hj')).2
    · obtain ⟨j, hj'⟩ := ha.zeroE
      refine ⟨j, hj', (aa_shared_E a j).mpr ?_⟩
      rw [hj']
      exact aa_narrow_zero hg.le
  · intro hg hm
    obtain ⟨hs, he, _, hn, hnot⟩ :=
      aa_lost_line a ha second c r hg (Or.inr hm) hbad
    refine ⟨hs, he, ?_⟩
    have h₂ : 2 ≤ (aaSharedE a).card := by
      by_contra h
      unfold aaSharedE at h
      apply hnot
      rw [aaPick, if_neg (fun h => hn (Or.inr h)),
        if_neg (fun h => hn (Or.inl h)), if_neg h]
      exact hm
    have hcard : (aaSharedD a).card ≤ 1 := by
      have hh := aa_shared_card a hlen hn
      omega
    apply aa_single_of_card r.1 (aaSharedD a) a.D _ _ hcard
    · intro i hi'
      exact (aa_shared_D a i).mpr (Finset.mem_filter.mp (hm.1 hi')).2
    · obtain ⟨i, hi'⟩ := ha.zeroD
      refine ⟨i, hi', (aa_shared_D a i).mpr ?_⟩
      rw [hi']
      exact aa_narrow_zero hg.le
  · intro hs he hg hfit
    change a.even ≠ c.1 at he
    change 0 < a.g at hg
    apply aa_exclusive
    intro hn
    change aaNested a at hn
    have hfee : aaFee a second c = 3 := by
      simp [aaFee, aaPrice, not_lt.mpr hg.le, hg.ne', hn, hs, he]
    apply hbad
    change aaAccept a (aaMenu a (aaFee a second c)) r
    rw [hfee, aaMenu, if_neg (not_lt.mpr hg.le), if_neg hg.ne',
      if_neg (by decide : (3 : ℕ) ≠ 1), if_pos rfl]
    exact ⟨r, le_rfl, hi, hj, hfit⟩

private def aaRev (a : AAData) : AAData where
  g := a.g
  D := a.E
  E := a.D
  even := a.even

private theorem aa_rev_G (a : AAData) (i j : Fin 4) :
    aaG (aaRev a) i j = aaG a j i := by
  simp only [aaG, aaRev]
  ring

private theorem aa_rev_small (a : AAData) (r : AAReq)
    (h : aaSmall a r) : aaSmall (aaRev a) r.swap :=
  ⟨h.2, h.1⟩

private theorem aa_rev_reject (a : AAData) (r : AAReq)
    (second parity : Bool) (h : AAReject a r second parity) :
    AAReject (aaRev a) r.swap second parity := by
  refine ⟨⟨h.regular.nonnegE, h.regular.nonnegD,
    h.regular.zeroE, h.regular.zeroD⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change 1 + a.g ≤ a.E i + a.D i
    rw [add_comm (a.E i)]
    exact h.length i
  · intro hs
    exact (h.miss ⟨hs.2, hs.1⟩).symm
  · intro hg hp
    exact h.minus hg ⟨hp.2, hp.1⟩
  · intro hg hm
    exact h.plus hg ⟨hm.2, hm.1⟩
  · intro hs he hg hf
    have hf' : aaFits a r := by
      intro i hi j hj
      rw [add_comm (a.D i)]
      exact hf j hj i hi
    exact (h.full hs he hg hf').symm

private def aaCrash (a : AAData) (r : AAReq) : Prop :=
  0 < a.g ∧ (∃ i ∈ r.1, a.g < a.D i) ∧ (∃ j ∈ r.2, a.g < a.E j)

private theorem aa_rev_crash (a : AAData) (r : AAReq)
    (h : aaCrash a r) : aaCrash (aaRev a) r.swap :=
  ⟨h.1, h.2.2, h.2.1⟩

private theorem aa_G_le (a : AAData) (ha : AARegular a) (i j : Fin 4) :
    aaG a i j ≤ a.g := by
  unfold aaG
  linarith only [ha.nonnegD i, ha.nonnegE j]

private theorem aa_G_neg_D (a : AAData) (ha : AARegular a)
    (i j : Fin 4) (hi : a.g < a.D i) : aaG a i j < 0 := by
  unfold aaG
  linarith only [hi, ha.nonnegE j]

private theorem aa_G_neg_E (a : AAData) (ha : AARegular a)
    (i j : Fin 4) (hj : a.g < a.E j) : aaG a i j < 0 := by
  unfold aaG
  linarith only [hj, ha.nonnegD i]

private theorem aa_reject_negative (a : AAData) (r : AAReq)
    (second parity : Bool) (h : AAReject a r second parity)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty) (hs : aaSmall a r) :
    ∃ i ∈ r.1, ∃ j ∈ r.2, aaG a i j < 0 := by
  rcases h.miss hs with ⟨i, hii, hD⟩ | ⟨j, hjj, hE⟩
  · obtain ⟨j, hjj⟩ := hj
    exact ⟨i, hii, j, hjj, aa_G_neg_D a h.regular i j hD⟩
  · obtain ⟨i, hii⟩ := hi
    exact ⟨i, hii, j, hjj, aa_G_neg_E a h.regular i j hE⟩

private theorem aa_stable_crash (a : AAData) (r : AAReq)
    (second parity : Bool) (h : AAReject a r second parity)
    (hs : aaSmall a r) (hst : second = false ∨ a.even ≠ parity)
    (hg : 0 < a.g) : aaCrash a r := by
  have hn (h₁ : second = true) (h₂ : a.even = parity) : False := by
    rcases hst with hst | hst
    · exact Bool.false_ne_true (hst.symm.trans h₁)
    · exact hst h₂
  refine ⟨hg, ?_, ?_⟩
  · by_contra! hD
    obtain ⟨h₁, h₂, _⟩ := h.minus hg (aa_minus_of_small a r hs hD)
    exact hn h₁ h₂
  · by_contra! hE
    obtain ⟨h₁, h₂, _⟩ := h.plus hg (aa_plus_of_small a r hs hE)
    exact hn h₁ h₂

private structure AAReach (A B C : AAData) (r : AAReq) : Prop where
  cap : C.g ≤ A.g + 1
  gap : ∀ i j, aaG A i j ≤ aaG C i j + 1
  lower : ∀ i k, C.D i - C.D k ≤ A.D i - A.D k + 1
  upper : ∀ i k, C.E i - C.E k ≤ A.E i - A.E k + 1
  mix : ∃ x y z : ℝ, 0 ≤ x ∧ 0 < y ∧ 0 < z ∧
    ∀ i ∈ r.1, ∀ j ∈ r.2,
      0 ≤ x * aaG A i j + y * aaG B i j + z * aaG C i j

private theorem aa_rev_reach (A B C : AAData) (r : AAReq)
    (h : AAReach A B C r) :
    AAReach (aaRev A) (aaRev B) (aaRev C) r.swap := by
  refine ⟨h.cap, ?_, h.upper, h.lower, ?_⟩
  · intro i j
    rw [aa_rev_G, aa_rev_G]
    exact h.gap j i
  · obtain ⟨x, y, z, hx, hy, hz, hm⟩ := h.mix
    refine ⟨x, y, z, hx, hy, hz, ?_⟩
    intro i hi j hj
    rw [aa_rev_G, aa_rev_G, aa_rev_G]
    exact hm j hj i hi

private theorem aa_reach_nonneg (A B C : AAData) (r : AAReq)
    (h : AAReach A B C r)
    (i : Fin 4) (hi : i ∈ r.1) (j : Fin 4) (hj : j ∈ r.2)
    (hA : aaG A i j ≤ 0) (hB : aaG B i j ≤ 0) :
    0 ≤ aaG C i j := by
  obtain ⟨x, y, z, hx, hy, hz, hm⟩ := h.mix
  by_contra! hn
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hx hA
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hy.le hB
  have h₃ := mul_neg_of_pos_of_neg hz hn
  linarith only [h₁, h₂, h₃, hm i hi j hj]

private theorem aa_reach_pos (A B C : AAData) (r : AAReq)
    (h : AAReach A B C r)
    (i : Fin 4) (hi : i ∈ r.1) (j : Fin 4) (hj : j ∈ r.2)
    (hA : aaG A i j ≤ 0) (hB : aaG B i j < 0) :
    0 < aaG C i j := by
  obtain ⟨x, y, z, hx, hy, hz, hm⟩ := h.mix
  by_contra! hn
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hx hA
  have h₂ := mul_neg_of_pos_of_neg hy hB
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hz.le hn
  linarith only [h₁, h₂, h₃, hm i hi j hj]

private theorem aa_reach_back (A B C : AAData) (r : AAReq)
    (h : AAReach A B C r)
    (i : Fin 4) (hi : i ∈ r.1) (j : Fin 4) (hj : j ∈ r.2)
    (hB : aaG B i j ≤ 0) (hC : aaG C i j < 0) :
    0 < aaG A i j := by
  by_contra! hn
  exact (not_lt_of_ge (aa_reach_nonneg A B C r h i hi j hj hn hB)) hC

private theorem aa_reach_strict (A B C : AAData) (r : AAReq)
    (h : AAReach A B C r)
    (i : Fin 4) (hi : i ∈ r.1) (j : Fin 4) (hj : j ∈ r.2)
    (k : Fin 4) (hk : k ∈ r.1)
    (hAi : aaG A i j < 0) (hBi : aaG B i j ≤ 0)
    (hBk : aaG B k j ≤ 0) (hCk : aaG C k j < 0) :
    0 < aaG C i j := by
  obtain ⟨x, y, z, hx, hy, hz, hm⟩ := h.mix
  have hx' : 0 < x := by
    apply lt_of_le_of_ne hx
    intro he
    have hh := hm k hk j hj
    rw [← he, zero_mul] at hh
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hy.le hBk
    have h₂ := mul_neg_of_pos_of_neg hz hCk
    linarith only [hh, h₁, h₂]
  by_contra! hn
  have h₁ := mul_neg_of_pos_of_neg hx' hAi
  have h₂ := mul_nonpos_of_nonneg_of_nonpos hy.le hBi
  have h₃ := mul_nonpos_of_nonneg_of_nonpos hz.le hn
  linarith only [h₁, h₂, h₃, hm i hi j hj]

private theorem aa_nonpositive_near (A B C : AAData) (r : AAReq)
    (second parity : Bool)
    (hA : AAReject A r second parity) (hB : AAReject B r second parity)
    (hC : AAReject C r second parity) (hr : AAReach A B C r)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (ha : A.g ≤ 0) (hb : B.g ≤ 0)
    (hst : second = false ∨ C.even ≠ parity) : False := by
  have hG (i : Fin 4) (hii : i ∈ r.1) (j : Fin 4) (hjj : j ∈ r.2) :
      0 ≤ aaG C i j :=
    aa_reach_nonneg A B C r hr i hii j hjj
      ((aa_G_le A hA.regular i j).trans ha)
      ((aa_G_le B hB.regular i j).trans hb)
  obtain ⟨i, hii⟩ := hi
  obtain ⟨j, hjj⟩ := hj
  have hg : 0 ≤ C.g := (hG i hii j hjj).trans (aa_G_le C hC.regular i j)
  have hg' : C.g ≤ 1 := by linarith only [hr.cap, ha]
  have hD (k : Fin 4) (hk : k ∈ r.1) : C.D k ≤ C.g := by
    have h := hG k hk j hjj
    unfold aaG at h
    linarith only [h, hC.regular.nonnegE j]
  have hE (l : Fin 4) (hl : l ∈ r.2) : C.E l ≤ C.g := by
    have h := hG i hii l hl
    unfold aaG at h
    linarith only [h, hC.regular.nonnegD i]
  have hn (hs : second = true) (he : C.even = parity) : False := by
    rcases hst with hst | hst
    · exact Bool.false_ne_true (hst.symm.trans hs)
    · exact hst he
  rcases lt_or_eq_of_le hg' with hlt | heq
  · have hsmall : aaSmall C r :=
      ⟨fun k hk => (hD k hk).trans_lt hlt,
       fun l hl => (hE l hl).trans_lt hlt⟩
    rcases hC.miss hsmall with ⟨k, hk, hh⟩ | ⟨l, hl, hh⟩
    · exact (not_lt_of_ge (hD k hk)) hh
    · exact (not_lt_of_ge (hE l hl)) hh
  · have hpos : 0 < C.g := by linarith
    by_cases hs : ∀ k ∈ r.1, C.D k < 1
    · have hm : r ≤ aaMinus C := by
        constructor
        · intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            aa_narrow_of_small (hs k hk) (hD k hk)⟩
        · intro l hl
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr ⟨heq.ge, (hE l hl).trans heq.le⟩⟩
      obtain ⟨hs', he, _⟩ := hC.minus hpos hm
      exact hn hs' he
    · push Not at hs
      obtain ⟨k, hk, hlarge⟩ := hs
      have hp : r ≤ aaPlus C := by
        constructor
        · intro u hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Or.inr ⟨heq.ge, (hD u hu).trans heq.le⟩⟩
        · intro l hl
          have hh := hG k hk l hl
          unfold aaG at hh
          have hlt : C.E l < 1 := by linarith only [hh, heq, hlarge]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            aa_narrow_of_small hlt (hE l hl)⟩
      obtain ⟨hs', he, _⟩ := hC.plus hpos hp
      exact hn hs' he

private theorem aa_one_crash (A B C : AAData) (r : AAReq)
    (second parity : Bool)
    (hA : AAReject A r second parity) (hB : AAReject B r second parity)
    (hC : AAReject C r second parity) (hr : AAReach A B C r)
    (ha : A.g ≤ 0) (hb : aaCrash B r) : False := by
  obtain ⟨_, ⟨i, hi, hDi⟩, ⟨j, hj, hEj⟩⟩ := hb
  have hg : C.g ≤ 1 := by linarith only [hr.cap, ha]
  have hD (k : Fin 4) (hk : k ∈ r.1) : C.D k < C.g := by
    have hh := aa_reach_pos A B C r hr k hk j hj
      ((aa_G_le A hA.regular k j).trans ha)
      (aa_G_neg_E B hB.regular k j hEj)
    unfold aaG at hh
    linarith only [hh, hC.regular.nonnegE j]
  have hE (l : Fin 4) (hl : l ∈ r.2) : C.E l < C.g := by
    have hh := aa_reach_pos A B C r hr i hi l hl
      ((aa_G_le A hA.regular i l).trans ha)
      (aa_G_neg_D B hB.regular i l hDi)
    unfold aaG at hh
    linarith only [hh, hC.regular.nonnegD i]
  have hsmall : aaSmall C r :=
    ⟨fun k hk => (hD k hk).trans_le hg,
     fun l hl => (hE l hl).trans_le hg⟩
  rcases hC.miss hsmall with ⟨k, hk, hh⟩ | ⟨l, hl, hh⟩
  · exact (not_lt_of_ge (hD k hk).le) hh
  · exact (not_lt_of_ge (hE l hl).le) hh

private theorem aa_crash_small_D (A B C : AAData) (r : AAReq)
    (second parity : Bool)
    (hA : AAReject A r second parity) (hB : AAReject B r second parity)
    (hC : AAReject C r second parity) (hr : AAReach A B C r)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (ha : aaCrash A r) (hb : aaCrash B r) (hc : aaSmall C r)
    (i : Fin 4) (hi : i ∈ r.1) (hDi : C.g < C.D i) : False := by
  obtain ⟨_, ⟨u, hu, hDu⟩, ⟨v, hv, hEv⟩⟩ := ha
  obtain ⟨_, ⟨w, hw, hDw⟩, ⟨z, hz, hEz⟩⟩ := hb
  have hpos (k : Fin 4) (hk : k ∈ r.1) (l : Fin 4) (hl : l ∈ r.2)
      (h₁ : aaG A k l < 0) (h₂ : aaG B k l < 0) :
      C.D k < C.g ∧ C.E l < C.g := by
    have hh := aa_reach_pos A B C r hr k hk l hl h₁.le h₂
    unfold aaG at hh
    constructor <;> linarith only [hh, hC.regular.nonnegD k, hC.regular.nonnegE l]
  have huz := hpos u hu z hz (aa_G_neg_D A hA.regular u z hDu)
    (aa_G_neg_E B hB.regular u z hEz)
  have hwv := hpos w hw v hv (aa_G_neg_E A hA.regular w v hEv)
    (aa_G_neg_D B hB.regular w v hDw)
  have hg : 0 < C.g := (hC.regular.nonnegD u).trans_lt huz.1
  have hiu : i ≠ u := by
    intro he
    rw [he] at hDi
    exact (not_lt_of_ge huz.1.le) hDi
  have hvz : v ≠ z := by
    intro he
    subst z
    have hh := hpos i hi v hv (aa_G_neg_E A hA.regular i v hEv)
      (aa_G_neg_E B hB.regular i v hEz)
    exact (not_lt_of_ge hh.1.le) hDi
  have hne (k : Fin 4) (hk : k ∈ r.1) (l : Fin 4) (hl : l ∈ r.2) :
      k ≠ l := by
    intro he
    subst l
    exact hdis k hk hl
  have hall := aa_four_labels i u v z hiu
    (hne i hi v hv) (hne i hi z hz) (hne u hu v hv) (hne u hu z hz) hvz
  have hE (l : Fin 4) (hl : l ∈ r.2) : C.E l ≤ C.g := by
    rcases hall l with he | he | he | he
    · exact (hne i hi l hl he.symm).elim
    · exact (hne u hu l hl he.symm).elim
    · rw [he]
      exact hwv.2.le
    · rw [he]
      exact huz.2.le
  obtain ⟨_, _, hsingle⟩ := hC.plus hg (aa_plus_of_small C r hc hE)
  exact hvz ((hsingle z hz).2 v hv)

private theorem aa_crash_far_large (A B C : AAData) (r : AAReq)
    (second parity : Bool)
    (hA : AAReject A r second parity) (hB : AAReject B r second parity)
    (hC : AAReject C r second parity) (hr : AAReach A B C r)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (ha : aaCrash A r) (hb : aaCrash B r) :
    ¬aaSmall C r := by
  intro hc
  rcases hC.miss hc with ⟨i, hi, hDi⟩ | ⟨j, hj, hEj⟩
  · exact aa_crash_small_D A B C r second parity hA hB hC hr hdis
      ha hb hc i hi hDi
  · have hd : ∀ i ∈ r.swap.1, i ∉ r.swap.2 :=
      fun i hi hi' => hdis i hi' hi
    exact aa_crash_small_D (aaRev A) (aaRev B) (aaRev C) r.swap second parity
      (aa_rev_reject A r second parity hA)
      (aa_rev_reject B r second parity hB)
      (aa_rev_reject C r second parity hC)
      (aa_rev_reach A B C r hr) hd
      (aa_rev_crash A r ha) (aa_rev_crash B r hb)
      (aa_rev_small C r hc) j hj hEj

private theorem aa_rescue_single (A B C : AAData) (r : AAReq)
    (second parity : Bool)
    (hA : AAReject A r second parity) (hB : AAReject B r second parity)
    (hC : AAReject C r second parity) (hr : AAReach A B C r)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (ha : aaSmall A r) (hb : aaSmall B r)
    (hpar : A.even ≠ B.even) (hpar' : A.even ≠ C.even)
    (hga : 0 < A.g) (hp : r ≤ aaPlus A)
    (i : Fin 4) (hii : i ∈ r.1) (hDi : A.g < A.D i) : False := by
  obtain ⟨hs, he, hsingle⟩ := hA.plus hga hp
  have hbst : B.even ≠ parity := fun h => hpar (he.trans h.symm)
  have hcst : C.even ≠ parity := fun h => hpar' (he.trans h.symm)
  obtain ⟨j, hjj⟩ := hj
  obtain ⟨hEj, huniq⟩ := hsingle j hjj
  have hBneg (k : Fin 4) (hk : k ∈ r.1) : aaG B k j ≤ 0 := by
    by_cases hgb : 0 < B.g
    · obtain ⟨_, _, l, hl, hEl⟩ :=
        aa_stable_crash B r second parity hB hb (Or.inr hbst) hgb
      rw [huniq l hl] at hEl
      exact (aa_G_neg_E B hB.regular k j hEl).le
    · exact (aa_G_le B hB.regular k j).trans (not_lt.mp hgb)
  have hAneg := aa_G_neg_D A hA.regular i j hDi
  have hCi := aa_reach_nonneg A B C r hr i hii j hjj hAneg.le (hBneg i hii)
  have hfit : aaFits C r := by
    intro k hk l hl
    rw [huniq l hl]
    by_cases hn : aaG C k j < 0
    · have hpos := aa_reach_back A B C r hr k hk j hjj (hBneg k hk) hn
      have hstep := hr.gap k j
      unfold aaG at hpos hstep
      linarith only [hpos, hstep]
    · unfold aaG at hn
      linarith only [not_lt.mp hn]
  have hstrict : ∃ k ∈ r.1, 0 < aaG C k j := by
    obtain ⟨k, hk, l, hl, hneg⟩ :=
      aa_reject_negative B r second parity hB hi ⟨j, hjj⟩ hb
    rw [huniq l hl] at hneg
    by_cases hA' : aaG A k j ≤ 0
    · exact ⟨k, hk, aa_reach_pos A B C r hr k hk j hjj hA' hneg⟩
    · obtain ⟨x, y, z, hx, hy, hz, hm⟩ := hr.mix
      by_cases hx' : x = 0
      · have hh := hm k hk j hjj
        rw [hx', zero_mul] at hh
        refine ⟨k, hk, ?_⟩
        by_contra! hn
        have h₁ := mul_neg_of_pos_of_neg hy hneg
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hz.le hn
        linarith only [hh, h₁, h₂]
      · refine ⟨i, hii, ?_⟩
        by_contra! hn
        have h₁ := mul_neg_of_pos_of_neg (lt_of_le_of_ne hx (Ne.symm hx')) hAneg
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hy.le (hBneg i hii)
        have h₃ := mul_nonpos_of_nonneg_of_nonpos hz.le hn
        linarith only [hm i hii j hjj, h₁, h₂, h₃]
  obtain ⟨u, hu, hGu⟩ := hstrict
  have hgc : 0 < C.g := hGu.trans_le (aa_G_le C hC.regular u j)
  have hE : C.E j < C.g := by
    unfold aaG at hGu
    linarith only [hGu, hC.regular.nonnegD u]
  obtain ⟨⟨v, hvw, hvn⟩, _⟩ := hC.full hs hcst hgc hfit
  have hcap := aa_exclusive_gap hvw hvn
  have hex : ∃ k ∈ r.1, ¬aaWide C.g (C.D k) := by
    by_contra! hall
    have hp' : r ≤ aaPlus C := by
      constructor
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall k hk⟩
      · intro l hl
        rw [huniq l hl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          aa_narrow_of_small (hE.trans_le hcap) hE.le⟩
    exact hcst (hC.plus hgc hp').2.1
  obtain ⟨k, hk, hkw⟩ := hex
  have hklarge : 1 ≤ C.D k := not_lt.mp (fun h => hkw (Or.inl h))
  have hCk : aaG C k j < 0 := by
    by_contra! hn
    unfold aaG at hn
    have h₁ : 1 ≤ C.g := by
      linarith only [hn, hklarge, hC.regular.nonnegE j]
    have h₂ : C.D k ≤ 1 := by
      linarith only [hn, hcap, hC.regular.nonnegE j]
    exact hkw (Or.inr ⟨h₁, h₂⟩)
  have hAk := aa_reach_back A B C r hr k hk j hjj (hBneg k hk) hCk
  have hCi' := aa_reach_strict A B C r hr i hii j hjj k hk
    hAneg (hBneg i hii) (hBneg k hk) hCk
  have hDi' : C.D i < C.g := by
    unfold aaG at hCi'
    linarith only [hCi', hC.regular.nonnegE j]
  have hni : aaNarrow C.g (C.D i) :=
    aa_narrow_of_small (hDi'.trans_le hcap) hDi'.le
  have hnj : aaNarrow C.g (C.E j) :=
    aa_narrow_of_small (hE.trans_le hcap) hE.le
  have hki : A.D k < A.D i := by
    unfold aaG at hAk hAneg
    linarith only [hAk, hAneg]
  have hkj : A.D k < A.D j := by
    unfold aaG at hAk
    linarith only [hAk, hEj, hA.length j]
  obtain ⟨l, hl⟩ := hC.regular.zeroD
  have hli : l ≠ i := by
    intro he'
    rw [he'] at hl
    linarith only [hr.lower k i, hki, hklarge, hl]
  have hlj : l ≠ j := by
    intro he'
    rw [he'] at hl
    linarith only [hr.lower k j, hkj, hklarge, hl]
  have hlk : l ≠ k := by
    intro he'
    rw [he'] at hl
    linarith only [hl, hklarge]
  have hik : i ≠ k := by
    intro he'
    rw [he'] at hni
    exact hkw (aa_narrow_wide hni)
  have hij : i ≠ j := by
    intro he'
    subst i
    exact (not_lt_of_ge (hC.length j)) (aa_wide_narrow (aa_narrow_wide hni) hnj)
  have hjk : j ≠ k := by
    intro he'
    rw [he'] at hkj
    exact (lt_irrefl _) hkj
  rcases aa_four_labels l i j k hli hlj hlk hij hik hjk v with
    h | h | h | h
  · rw [h, hl] at hvn
    exact hvn (aa_narrow_zero hgc.le)
  · rw [h] at hvn
    exact hvn hni
  · rw [h] at hvw
    exact (not_lt_of_ge (hC.length j)) (aa_wide_narrow hvw hnj)
  · rw [h] at hvw
    exact hkw hvw

private theorem aa_near_alternatives (A B C : AAData) (r : AAReq)
    (second parity : Bool)
    (hA : AAReject A r second parity) (hB : AAReject B r second parity)
    (hC : AAReject C r second parity) (hr : AAReach A B C r)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (ha : aaSmall A r) (hb : aaSmall B r)
    (hpar : A.even ≠ B.even) (hpar' : A.even ≠ C.even) :
    A.g ≤ 0 ∨ aaCrash A r := by
  by_cases hg : 0 < A.g
  · right
    refine ⟨hg, ?_, ?_⟩
    · by_contra! hD
      have hm := aa_minus_of_small A r ha hD
      have hex : ∃ j ∈ r.2, A.g < A.E j := by
        rcases hA.miss ha with ⟨i, hii, h⟩ | h
        · exact ((not_lt_of_ge (hD i hii)) h).elim
        · exact h
      obtain ⟨j, hjj, hEj⟩ := hex
      exact aa_rescue_single (aaRev A) (aaRev B) (aaRev C) r.swap second parity
        (aa_rev_reject A r second parity hA)
        (aa_rev_reject B r second parity hB)
        (aa_rev_reject C r second parity hC)
        (aa_rev_reach A B C r hr) hj hi
        (aa_rev_small A r ha) (aa_rev_small B r hb)
        hpar hpar' hg ⟨hm.2, hm.1⟩ j hjj hEj
    · by_contra! hE
      have hp := aa_plus_of_small A r ha hE
      have hex : ∃ i ∈ r.1, A.g < A.D i := by
        rcases hA.miss ha with h | ⟨j, hjj, h⟩
        · exact h
        · exact ((not_lt_of_ge (hE j hjj)) h).elim
      obtain ⟨i, hii, hDi⟩ := hex
      exact aa_rescue_single A B C r second parity hA hB hC hr hi hj
        ha hb hpar hpar' hg hp i hii hDi
  · exact Or.inl (not_lt.mp hg)

private theorem aa_near_failures (A B C D : AAData) (r : AAReq)
    (second parity : Bool)
    (hA : AAReject A r second parity) (hB : AAReject B r second parity)
    (hC : AAReject C r second parity) (hD : AAReject D r second parity)
    (hAC : AAReach A B C r) (hBD : AAReach B A D r)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (ha : aaSmall A r) (hb : aaSmall B r)
    (hab : A.even ≠ B.even) (hac : A.even ≠ C.even)
    (hbd : B.even ≠ D.even) (hcd : C.even ≠ D.even) :
    aaCrash A r ∧ aaCrash B r ∧ ¬aaSmall C r ∧ ¬aaSmall D r := by
  have h₁ := aa_near_alternatives A B C r second parity hA hB hC hAC
    hi hj ha hb hab hac
  have h₂ := aa_near_alternatives B A D r second parity hB hA hD hBD
    hi hj hb ha hab.symm hbd
  rcases h₁ with hga | hca
  · rcases h₂ with hgb | hcb
    · by_cases hs : C.even = parity
      · have hs' : D.even ≠ parity := fun h => hcd (hs.trans h.symm)
        exact (aa_nonpositive_near B A D r second parity hB hA hD hBD
          hi hj hgb hga (Or.inr hs')).elim
      · exact (aa_nonpositive_near A B C r second parity hA hB hC hAC
          hi hj hga hgb (Or.inr hs)).elim
    · exact (aa_one_crash A B C r second parity hA hB hC hAC hga hcb).elim
  · rcases h₂ with hgb | hcb
    · exact (aa_one_crash B A D r second parity hB hA hD hBD hgb hca).elim
    · exact ⟨hca, hcb,
        aa_crash_far_large A B C r second parity hA hB hC hAC hdis hca hcb,
        aa_crash_far_large B A D r second parity hB hA hD hBD hdis hcb hca⟩

private theorem aa_rad_pos {d : ℕ} (x : Fin d → ℝ)
    (j : Fin d) (hj : j ∈ aaFrac x) : 0 < aaRad (x j) := by
  have hh := (Finset.mem_filter.mp hj).2
  exact lt_min hh.1 (sub_pos.mpr hh.2)

private theorem aa_square_near_dist {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (j k : Fin d) (hjk : j ≠ k)
    (hf : aaFrac x = {j, k}) (hord : aaRad (x j) ≤ aaRad (x k))
    (z : Bool) :
    aaDist x (cornerVec (aaEnd x k z)) ≤ 1 := by
  have hk : k ∈ aaFrac x := by simp [hf]
  rw [aa_dist_face x hx _ (aa_end_face x k hk z), hf,
    Finset.sum_insert (by simp [hjk]), Finset.sum_singleton,
    aa_end_other x hx j k hjk z]
  have h₁ : aaRad (x j) ≤ x k := hord.trans (min_le_left _ _)
  have h₂ : aaRad (x j) ≤ 1 - x k := hord.trans (min_le_right _ _)
  cases z
  · simp only [cornerVec, aaEnd, if_true, Bool.false_eq_true, if_false,
      zero_sub, abs_neg, abs_of_nonneg (hx k).1]
    linarith
  · simp only [cornerVec, aaEnd, if_true,
      abs_of_nonneg (sub_nonneg.mpr (hx k).2)]
    linarith

private theorem aa_triangle_mix {d : ℕ} (x : Fin d → ℝ)
    (hx : x ∈ unitCube d) (j k : Fin d) (hjk : j ≠ k)
    (hf : aaFrac x = {j, k}) (hord : aaRad (x j) ≤ aaRad (x k))
    (z : Bool) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
      u • cornerVec (aaEnd x k z) + v • cornerVec (aaEnd x k (!z)) +
        w • cornerVec (aaTurn (aaEnd x k z) j) = x := by
  let a := aaRad (x j)
  let b := if z then 1 - x k else x k
  have hj : j ∈ aaFrac x := by simp [hf]
  have hk : k ∈ aaFrac x := by simp [hf]
  have ht := (Finset.mem_filter.mp hk).2
  have ha : 0 < a := aa_rad_pos x j hj
  have hb : 0 < b := by
    cases z
    · exact ht.1
    · exact sub_pos.mpr ht.2
  have h₁ : a ≤ x k := hord.trans (min_le_left _ _)
  have h₂ : a ≤ 1 - x k := hord.trans (min_le_right _ _)
  have hsum : 0 ≤ 1 - a - b := by
    unfold b
    split <;> linarith
  refine ⟨1 - a - b, b, a, hsum, hb, ha, by ring, ?_⟩
  funext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hlj : l = j
  · subst l
    by_cases h : 1 / 2 < x j
    · have he : a = 1 - x j := min_eq_right (by linarith)
      have hz : decide (1 / 2 < x j) = true := decide_eq_true h
      simp only [cornerVec, aaTurn, aaEnd, if_true, if_neg hjk, hz,
        Bool.not_true, Bool.false_eq_true, if_false, he]
      ring
    · have he : a = x j := min_eq_left (by linarith)
      have hz : decide (1 / 2 < x j) = false := decide_eq_false h
      simp only [cornerVec, aaTurn, aaEnd, if_true, if_neg hjk, hz,
        Bool.not_false, Bool.false_eq_true, if_false, he]
      ring
  by_cases hlk : l = k
  · subst l
    cases z <;> simp [cornerVec, aaTurn, aaEnd, hjk.symm, b] <;> ring
  · have hn : l ∉ aaFrac x := by simp [hf, hlj, hlk]
    have hA := aa_end_face x k hk z
    have hB := aa_end_face x k hk (!z)
    have hC := aa_turn_face x _ hA j hj
    rw [aa_face_value x hx _ hA l hn, aa_face_value x hx _ hB l hn,
      aa_face_value x hx _ hC l hn]
    ring

private theorem aa_affine_triangle {d : ℕ}
    (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (u v w : ℝ)
    (a b c : Fin d → ℝ) (hs : u + v + w = 1) :
    f (u • a + v • b + w • c) = u * f a + v * f b + w * f c := by
  have he (x : Fin d → ℝ) : f x = f.linear x + f 0 := by
    simpa [vadd_eq_add] using f.map_vadd (0 : Fin d → ℝ) x
  rw [he (u • a + v • b + w • c), he a, he b, he c,
    map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  rw [show w = 1 - u - v by linarith]
  ring

private theorem aa_square_reach {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (j k : Fin d) (hjk : j ≠ k) (hf : aaFrac q = {j, k})
    (hord : aaRad (q j) ≤ aaRad (q k))
    (r : AAReq)
    (hD : ∀ i ∈ r.1, intervalLowerSlack L i q = 0)
    (hE : ∀ i ∈ r.2, intervalUpperSlack L s i q = 0)
    (hg : 0 ≤ intervalGap L s q) (z : Bool) :
    AAReach (aaAt L s (aaEnd q k z)) (aaAt L s (aaEnd q k (!z)))
      (aaAt L s (aaTurn (aaEnd q k z) j)) r := by
  let a := aaEnd q k z
  let b := aaEnd q k (!z)
  let c := aaTurn a j
  let A := aaAt L s a
  let B := aaAt L s b
  let C := aaAt L s c
  have hstep (i l : Fin 4) :
      aaG C i l ≤ aaG A i l + 1 ∧ aaG A i l ≤ aaG C i l + 1 := by
    have h₁ := aa_gain L hLe i l (cornerVec a) (cornerVec (aaTurn a j))
    have h₂ := aa_gain L hLe l i (cornerVec a) (cornerVec (aaTurn a j))
    rw [aa_turn_dist] at h₁ h₂
    change aaG (aaAt L s (aaTurn a j)) i l ≤ aaG (aaAt L s a) i l + 1 ∧
      aaG (aaAt L s a) i l ≤ aaG (aaAt L s (aaTurn a j)) i l + 1
    rw [aa_G_corner, aa_G_corner]
    constructor <;> linarith only [h₁, h₂]
  change AAReach A B C r
  refine ⟨?_, fun i l => (hstep i l).2, ?_, ?_, ?_⟩
  · have hreg : AARegular C := aa_regular L s c
    obtain ⟨i, hi⟩ := hreg.zeroD
    obtain ⟨l, hl⟩ := hreg.zeroE
    have hh := (hstep i l).1
    have hh' := aa_G_le A (aa_regular L s a) i l
    unfold aaG at hh hh'
    linarith only [hh, hh', hi, hl]
  · intro i l
    have hh : |(C.D i - C.D l) - (A.D i - A.D l)| ≤ 1 :=
      aa_side_step L s hLe true a j i l
    linarith only [(abs_le.mp hh).2]
  · intro i l
    have hh : |(C.E i - C.E l) - (A.E i - A.E l)| ≤ 1 :=
      aa_side_step L s hLe false a j i l
    linarith only [(abs_le.mp hh).2]
  · obtain ⟨u, v, w, hu, hv, hw, hsum, hmix⟩ :=
      aa_triangle_mix q hq j k hjk hf hord z
    refine ⟨u, v, w, hu, hv, hw, ?_⟩
    have hrow (i : Fin 4) :
        L i q = u * L i (cornerVec a) + v * L i (cornerVec b) +
          w * L i (cornerVec c) := by
      have he : u • cornerVec a + v • cornerVec b + w • cornerVec c = q := hmix
      rw [← aa_affine_triangle (L i) u v w _ _ _ hsum, he]
    intro i hi l hl
    have hh := aa_gap_identity L s q i l
    rw [hD i hi, hE l hl, sub_zero, sub_zero] at hh
    change 0 ≤ u * aaG (aaAt L s a) i l + v * aaG (aaAt L s b) i l +
      w * aaG (aaAt L s c) i l
    rw [aa_G_corner, aa_G_corner, aa_G_corner]
    have hs := congrArg (fun t : ℝ => t * s l) hsum
    change (u + v + w) * s l = 1 * s l at hs
    linarith only [hh, hg, hrow i, hrow l, hs]

private theorem aa_sat_mix_D {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (q : Fin d → ℝ) (a b : AACorner d) (t : ℝ)
    (hmix : (1 - t) • cornerVec a + t • cornerVec b = q)
    (i l : Fin 4) (hi : intervalLowerSlack L i q = 0) :
    (1 - t) * ((aaAt L s a).D i - (aaAt L s a).D l) +
      t * ((aaAt L s b).D i - (aaAt L s b).D l) =
      -intervalLowerSlack L l q := by
  have hrow (m : Fin 4) :
      (1 - t) * L m (cornerVec a) + t * L m (cornerVec b) = L m q := by
    rw [← aa_affine_mix (L m) (1 - t) t _ _ (by ring), hmix]
  have h₁ := aa_side_diff L s true a i l
  have h₂ := aa_side_diff L s true b i l
  change (aaAt L s a).D i - (aaAt L s a).D l =
    L l (cornerVec a) - L i (cornerVec a) at h₁
  change (aaAt L s b).D i - (aaAt L s b).D l =
    L l (cornerVec b) - L i (cornerVec b) at h₂
  rw [h₁, h₂]
  unfold intervalLowerSlack at hi ⊢
  linarith only [hi, hrow i, hrow l]

private theorem aa_sat_mix_E {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (q : Fin d → ℝ) (a b : AACorner d) (t : ℝ)
    (hmix : (1 - t) • cornerVec a + t • cornerVec b = q)
    (i l : Fin 4) (hi : intervalUpperSlack L s i q = 0) :
    (1 - t) * ((aaAt L s a).E i - (aaAt L s a).E l) +
      t * ((aaAt L s b).E i - (aaAt L s b).E l) =
      -intervalUpperSlack L s l q := by
  have hrow (m : Fin 4) :
      (1 - t) * L m (cornerVec a) + t * L m (cornerVec b) = L m q := by
    rw [← aa_affine_mix (L m) (1 - t) t _ _ (by ring), hmix]
  have h₁ := aa_side_diff L s false a i l
  have h₂ := aa_side_diff L s false b i l
  change (aaAt L s a).E i - (aaAt L s a).E l =
    L i (cornerVec a) + s i - (L l (cornerVec a) + s l) at h₁
  change (aaAt L s b).E i - (aaAt L s b).E l =
    L i (cornerVec b) + s i - (L l (cornerVec b) + s l) at h₂
  rw [h₁, h₂]
  unfold intervalUpperSlack at hi ⊢
  linarith only [hi, hrow i, hrow l]

private theorem aa_sat_extremes {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (p : AAPoint d) (hp : p ∈ movingIntervalsBody L s)
    (hi : (aaReq L s p).1.Nonempty) (hj : (aaReq L s p).2.Nonempty)
    (q : Fin d → ℝ)
    (hD : ∀ i ∈ (aaReq L s p).1, intervalLowerSlack L i q = 0)
    (hE : ∀ i ∈ (aaReq L s p).2, intervalUpperSlack L s i q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (hfull : q = p.1 ∨ 4 ≤ (aaReq L s p).1.card + (aaReq L s p).2.card) :
    (∀ i, intervalLowerSlack L i q = 0 ↔ i ∈ (aaReq L s p).1) ∧
    (∀ i, intervalUpperSlack L s i q = 0 ↔ i ∈ (aaReq L s p).2) := by
  let r := aaReq L s p
  have hdis : Disjoint r.1 r.2 := by
    apply Finset.disjoint_left.mpr
    intro i h₁ h₂
    have h₃ : p.2 = L i p.1 := (Finset.mem_filter.mp h₁).2
    have h₄ : p.2 = L i p.1 + s i := (Finset.mem_filter.mp h₂).2
    linarith only [h₃, h₄, hNorm.1 i]
  rcases hfull with he | hcard
  · subst q
    obtain ⟨i, hii⟩ := hi
    obtain ⟨j, hjj⟩ := hj
    have h₁ : p.2 = L i p.1 := (Finset.mem_filter.mp hii).2
    have h₂ : p.2 = L j p.1 + s j := (Finset.mem_filter.mp hjj).2
    have h₃ := hD i hii
    have h₄ := hE j hjj
    constructor
    · intro l
      refine ⟨?_, hD l⟩
      intro h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold intervalLowerSlack at h h₃
      linarith only [h₁, h, h₃]
    · intro l
      refine ⟨?_, hE l⟩
      intro h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold intervalUpperSlack at h h₄
      linarith only [h₂, h, h₄]
  · have hall : r.1 ∪ r.2 = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdis]
      change 4 ≤ r.1.card + r.2.card
      exact hcard
    have hor (i : Fin 4) : i ∈ r.1 ∨ i ∈ r.2 := by
      apply Finset.mem_union.mp
      rw [hall]
      exact Finset.mem_univ _
    have hn (i : Fin 4) (hd : intervalLowerSlack L i q = 0)
        (he : intervalUpperSlack L s i q = 0) : False := by
      have h := aa_gap_identity L s q i i
      linarith only [h, hd, he, hg, hNorm.1 i]
    constructor
    · intro i
      refine ⟨?_, hD i⟩
      intro h
      exact (hor i).resolve_right (fun h' => hn i h (hE i h'))
    · intro i
      refine ⟨?_, hE i⟩
      intro h
      exact (hor i).resolve_left (fun h' => hn i (hD i h') h)

private structure AADiagonal (A B C : AAData) (r : AAReq) (t : ℝ) : Prop where
  pos : 0 < t
  half : t ≤ 1 / 2
  lower : ∀ i ∈ r.1, ∀ l,
    (1 - t) * (A.D i - A.D l) + t * (B.D i - B.D l) ≤ 0 ∧
    ((1 - t) * (A.D i - A.D l) + t * (B.D i - B.D l) = 0 ↔ l ∈ r.1)
  upper : ∀ i ∈ r.2, ∀ l,
    (1 - t) * (A.E i - A.E l) + t * (B.E i - B.E l) ≤ 0 ∧
    ((1 - t) * (A.E i - A.E l) + t * (B.E i - B.E l) = 0 ↔ l ∈ r.2)
  gaps : ∀ i ∈ r.1, ∀ j ∈ r.2,
    0 ≤ (1 - t) * aaG A i j + t * aaG B i j
  stepD : ∀ i l, |(A.D i - A.D l) - (C.D i - C.D l)| ≤ 1 ∧
    |(B.D i - B.D l) - (C.D i - C.D l)| ≤ 1
  stepE : ∀ i l, |(A.E i - A.E l) - (C.E i - C.E l)| ≤ 1 ∧
    |(B.E i - B.E l) - (C.E i - C.E l)| ≤ 1
  stepG : ∀ i l, |aaG A i l - aaG C i l| ≤ 1 ∧
    |aaG B i l - aaG C i l| ≤ 1

private theorem aa_rev_diagonal (A B C : AAData) (r : AAReq) (t : ℝ)
    (h : AADiagonal A B C r t) :
    AADiagonal (aaRev A) (aaRev B) (aaRev C) r.swap t := by
  refine ⟨h.pos, h.half, h.upper, h.lower, ?_, h.stepE, h.stepD, ?_⟩
  · intro i hi j hj
    rw [aa_rev_G, aa_rev_G]
    exact h.gaps j hj i hi
  · intro i j
    rw [aa_rev_G, aa_rev_G, aa_rev_G]
    exact h.stepG j i

private theorem aa_sat_pair (A B C : AAData) (r : AAReq) (t : ℝ)
    (h : AADiagonal A B C r t) (hc : AARegular C)
    (hs : ∃ i ∈ r.1, 1 ≤ C.D i) :
    ∃ i ∈ r.1, ∃ k ∈ r.1, i ≠ k ∧
      A.D i = A.D k ∧ B.D i = B.D k ∧
      (∀ l, |(A.D i - A.D l) - (B.D i - B.D l)| ≤ 1) ∧
      (∀ l, |aaG A i l - aaG B i l| ≤ 1) := by
  obtain ⟨i, hi, hci⟩ := hs
  obtain ⟨k, hk⟩ := hc.zeroD
  have hik : i ≠ k := by
    intro he
    rw [he, hk] at hci
    norm_num at hci
  obtain ⟨h₁, h₂⟩ := h.stepD i k
  have h₃ := (abs_le.mp h₁).1
  have h₄ := (abs_le.mp h₂).1
  have hz := aa_weight_zero h.pos (by linarith [h.half])
    (by linarith : 0 ≤ A.D i - A.D k)
    (by linarith : 0 ≤ B.D i - B.D k) (h.lower i hi k).1
  have ha := sub_eq_zero.mp hz.1
  have hb := sub_eq_zero.mp hz.2
  have hkr := (h.lower i hi k).2.mp (by rw [hz.1, hz.2]; ring)
  refine ⟨i, hi, k, hkr, hik, ha, hb, ?_, ?_⟩
  · intro l
    obtain ⟨h₅, h₆⟩ := abs_le.mp (h.stepD i l).1
    obtain ⟨h₇, h₈⟩ := abs_le.mp (h.stepD i l).2
    obtain ⟨h₉, h₁₀⟩ := abs_le.mp (h.stepD k l).1
    obtain ⟨h₁₁, h₁₂⟩ := abs_le.mp (h.stepD k l).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro l
    obtain ⟨h₅, h₆⟩ := abs_le.mp (h.stepG i l).1
    obtain ⟨h₇, h₈⟩ := abs_le.mp (h.stepG i l).2
    obtain ⟨h₉, h₁₀⟩ := abs_le.mp (h.stepG k l).1
    obtain ⟨h₁₁, h₁₂⟩ := abs_le.mp (h.stepG k l).2
    unfold aaG at h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem aa_sat_lower_small (A B C : AAData) (r : AAReq) (t : ℝ)
    (h : AADiagonal A B C r t)
    (ha : AARegular A) (hb : AARegular B)
    (hla : ∀ i, 1 + A.g ≤ A.D i + A.E i)
    (hlb : ∀ i, 1 + B.g ≤ B.D i + B.E i)
    (hdis : ∀ i ∈ r.1, i ∉ r.2) (hj : r.2.Nonempty)
    (i k : Fin 4) (hi : i ∈ r.1) (hk : k ∈ r.1) (hik : i ≠ k)
    (hai : A.D i = A.D k) (hbi : B.D i = B.D k)
    (hspan : ∀ l, |(A.D i - A.D l) - (B.D i - B.D l)| ≤ 1) :
    (∀ u ∈ r.1, A.D u < 1) ∧ (∀ u ∈ r.1, B.D u < 1) := by
  obtain ⟨j, hj⟩ := hj
  have ht := h.pos
  have ht' : t < 1 := by linarith [h.half]
  have hne (u : Fin 4) (hu : u ∈ r.1) : u ≠ j := by
    intro he
    subst u
    exact hdis j hu hj
  have hbound (u : Fin 4) (hu : u ∈ r.1) (l : Fin 4) :
      A.D u - A.D l < 1 ∧ B.D u - B.D l < 1 := by
    by_cases hlj : l = j
    · subst l
      obtain ⟨h₁, h₂⟩ := abs_le.mp (h.stepG u j).1
      obtain ⟨h₃, h₄⟩ := abs_le.mp (h.stepG u j).2
      have hm := h.gaps u hu j hj
      have hga : -2 < aaG A u j := by
        by_contra! hn
        have hz := aa_weight_zero ht ht'
          (by linarith : 0 ≤ -aaG A u j)
          (by linarith : 0 ≤ -aaG B u j)
          (by linarith only [hm])
        linarith [hz.1]
      have hgb : -2 < aaG B u j := by
        by_contra! hn
        have hz := aa_weight_zero ht ht'
          (by linarith : 0 ≤ -aaG A u j)
          (by linarith : 0 ≤ -aaG B u j)
          (by linarith only [hm])
        linarith [hz.2]
      unfold aaG at hga hgb
      constructor
      · linarith only [hga, hla j]
      · linarith only [hgb, hlb j]
    apply aa_diag_pair_bound t ht ht' _ _ (h.lower u hu l).1
    by_cases hui : u = i
    · subst u
      exact hspan l
    by_cases huk : u = k
    · subst u
      rw [← hai, ← hbi]
      exact hspan l
    have hall := aa_four_labels i k u j hik (Ne.symm hui) (hne i hi)
      (Ne.symm huk) (hne k hk) (hne u hu)
    have hrev : |(A.D u - A.D i) - (B.D u - B.D i)| ≤ 1 := by
      rw [show (A.D u - A.D i) - (B.D u - B.D i) =
        -((A.D i - A.D u) - (B.D i - B.D u)) by ring, abs_neg]
      exact hspan u
    rcases hall l with hl | hl | hl | hl
    · rw [hl]
      exact hrev
    · rw [hl, ← hai, ← hbi]
      exact hrev
    · rw [hl]
      norm_num
    · exact (hlj hl).elim
  obtain ⟨a, hza⟩ := ha.zeroD
  obtain ⟨b, hzb⟩ := hb.zeroD
  constructor
  · intro u hu
    linarith only [(hbound u hu a).1, hza]
  · intro u hu
    linarith only [(hbound u hu b).2, hzb]

private theorem aa_sat_upper_near (A B C : AAData) (r : AAReq) (t : ℝ)
    (h : AADiagonal A B C r t) (ha : AARegular A) :
    ∀ j ∈ r.2, A.E j ≤ 2 * t := by
  obtain ⟨l, hl⟩ := ha.zeroE
  intro j hj
  have h₁ := (abs_le.mp (h.stepE j l).1).2
  have h₂ := (abs_le.mp (h.stepE j l).2).1
  have h₃ : (A.E j - A.E l) - (B.E j - B.E l) ≤ 2 := by
    linarith only [h₁, h₂]
  have h₄ := mul_le_mul_of_nonneg_left h₃ h.pos.le
  linarith only [h₄, (h.upper j hj l).1, hl]

private theorem aa_sat_upper_far (A B C : AAData) (r : AAReq) (t : ℝ)
    (h : AADiagonal A B C r t) (hb : AARegular B)
    (i : Fin 4) (hi : i ∈ r.1)
    (hspan : ∀ l, |aaG A i l - aaG B i l| ≤ 1)
    (hn : ∀ j ∈ r.2, aaG A i j ≤ 0) :
    ∀ j ∈ r.2, B.E j < 1 := by
  obtain ⟨l, hl⟩ := hb.zeroE
  intro j hj
  have ht := h.pos
  have ht' : t < 1 := by linarith [h.half]
  have hpos : 0 ≤ aaG B i j := by
    by_contra! hneg
    have h₁ := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ht'.le) (hn j hj)
    have h₂ := mul_neg_of_pos_of_neg ht hneg
    linarith only [h₁, h₂, h.gaps i hi j hj]
  have hd : (B.E j - B.E l) - (A.E j - A.E l) ≤ 1 := by
    have h₁ := (abs_le.mp (hspan l)).1
    have h₂ := hn j hj
    unfold aaG at h₁ h₂ hpos
    linarith only [h₁, h₂, hpos]
  by_contra! hlarge
  have hz := aa_weight_zero ht ht'
    (by linarith : 0 ≤ A.E j - A.E l)
    (by linarith : 0 ≤ B.E j - B.E l)
    (h.upper j hj l).1
  linarith [hz.2]

private theorem aa_sat_diagonal_data {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (q : Fin d → ℝ) (r : AAReq)
    (hD : ∀ i, intervalLowerSlack L i q = 0 ↔ i ∈ r.1)
    (hE : ∀ i, intervalUpperSlack L s i q = 0 ↔ i ∈ r.2)
    (hg : 0 ≤ intervalGap L s q)
    (b : AACorner d) (j k : Fin d) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hmix : (1 - t) • cornerVec (aaTurn b k) +
      t • cornerVec (aaTurn b j) = q) :
    AADiagonal (aaAt L s (aaTurn b k)) (aaAt L s (aaTurn b j))
      (aaAt L s b) r t := by
  let a := aaTurn b k
  let u := aaTurn b j
  refine ⟨ht, ht', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi l
    rw [aa_sat_mix_D L s q (aaTurn b k) (aaTurn b j) t hmix i l
      ((hD i).mpr hi)]
    exact ⟨neg_nonpos.mpr (aa_slack_nonneg L s q l).1,
      by rw [neg_eq_zero, hD]⟩
  · intro i hi l
    rw [aa_sat_mix_E L s q (aaTurn b k) (aaTurn b j) t hmix i l
      ((hE i).mpr hi)]
    exact ⟨neg_nonpos.mpr (aa_slack_nonneg L s q l).2,
      by rw [neg_eq_zero, hE]⟩
  · intro i hi l hl
    have hrow (m : Fin 4) :
        (1 - t) * L m (cornerVec a) + t * L m (cornerVec u) = L m q := by
      rw [← aa_affine_mix (L m) (1 - t) t _ _ (by ring)]
      exact congrArg (L m) hmix
    have he := aa_gap_identity L s q i l
    rw [(hD i).mpr hi, (hE l).mpr hl, sub_zero, sub_zero] at he
    change 0 ≤ (1 - t) * aaG (aaAt L s a) i l +
      t * aaG (aaAt L s u) i l
    rw [aa_G_corner, aa_G_corner]
    linarith only [he, hg, hrow i, hrow l]
  · intro i l
    exact ⟨aa_side_step L s hLe true b k i l,
      aa_side_step L s hLe true b j i l⟩
  · intro i l
    exact ⟨aa_side_step L s hLe false b k i l,
      aa_side_step L s hLe false b j i l⟩
  · intro i l
    constructor
    · have h₁ := aa_gain L hLe i l (cornerVec b) (cornerVec (aaTurn b k))
      have h₂ := aa_gain L hLe l i (cornerVec b) (cornerVec (aaTurn b k))
      rw [aa_turn_dist] at h₁ h₂
      rw [aa_G_corner, aa_G_corner]
      exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩
    · have h₁ := aa_gain L hLe i l (cornerVec b) (cornerVec (aaTurn b j))
      have h₂ := aa_gain L hLe l i (cornerVec b) (cornerVec (aaTurn b j))
      rw [aa_turn_dist] at h₁ h₂
      rw [aa_G_corner, aa_G_corner]
      exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem aa_sat_positive_gap {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (p : AAPoint d) (hp : IsVertex (movingIntervalsBody L s) p)
    (q : Fin d → ℝ) (he : ∀ j, j ∉ aaFrac p.1 → q j = p.1 j)
    (a b : AACorner d) (ha : aaFace q a) (hb : aaFace q b)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hmix : (1 - t) • cornerVec a + t • cornerVec b = q)
    (hi : (aaReq L s p).1.Nonempty) (hj : (aaReq L s p).2.Nonempty)
    (hf : (aaFrac q).card = 2)
    (hg : ∀ i ∈ (aaReq L s p).1, ∀ j ∈ (aaReq L s p).2,
      0 ≤ (1 - t) * aaG (aaAt L s a) i j + t * aaG (aaAt L s b) i j) :
    (∃ i ∈ (aaReq L s p).1, ∃ j ∈ (aaReq L s p).2, 0 < aaG (aaAt L s a) i j) ∨
    (∃ i ∈ (aaReq L s p).1, ∃ j ∈ (aaReq L s p).2, 0 < aaG (aaAt L s b) i j) := by
  by_contra! hn
  have hz (i : Fin 4) (hii : i ∈ (aaReq L s p).1)
      (j : Fin 4) (hjj : j ∈ (aaReq L s p).2) :
      aaG (aaAt L s a) i j = 0 := by
    have h₁ := hn.1 i hii j hjj
    have h₂ := hn.2 i hii j hjj
    have hh := aa_weight_zero ht ht' (neg_nonneg.mpr h₁)
      (neg_nonneg.mpr h₂) (by linarith only [hg i hii j hjj])
    exact neg_eq_zero.mp hh.1
  obtain ⟨i, hii⟩ := hi
  obtain ⟨j, hjj⟩ := hj
  let y : AAPoint d := (cornerVec a, L i (cornerVec a))
  have hface := aa_face_of_agree p.1 q he a ha
  have htight (m : Bool × (Fin d ⊕ Fin 4)) :
      aaSlack L s m p = 0 → aaSlack L s m y = 0 := by
    rcases m with ⟨sign, m⟩
    cases m with
    | inl l =>
      cases sign
      · intro h
        change p.1 l = 0 at h
        change cornerVec a l = 0
        simp [cornerVec, (hface l).1 h]
      · intro h
        change 1 - p.1 l = 0 at h
        change 1 - cornerVec a l = 0
        simp [cornerVec, (hface l).2 (by linarith)]
    | inr l =>
      cases sign
      · intro h
        change p.2 - L l p.1 = 0 at h
        have hl : l ∈ (aaReq L s p).1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h⟩
        have h₁ := hz i hii j hjj
        have h₂ := hz l hl j hjj
        rw [aa_G_corner] at h₁ h₂
        change L i (cornerVec a) - L l (cornerVec a) = 0
        linarith only [h₁, h₂]
      · intro h
        change L l p.1 + s l - p.2 = 0 at h
        have hl : l ∈ (aaReq L s p).2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sub_eq_zero.mp h).symm⟩
        have h₁ := hz i hii l hl
        rw [aa_G_corner] at h₁
        change L l (cornerVec a) + s l - L i (cornerVec a) = 0
        linarith only [h₁]
  have hmem (x : AAPoint d) :
      x ∈ movingIntervalsBody L s ↔ ∀ m, 0 ≤ aaSlack L s m x := by
    constructor
    · intro hx
      rintro ⟨sign, m⟩
      cases m with
      | inl l =>
        cases sign
        · exact (hx.1 l).1
        · exact sub_nonneg.mpr (hx.1 l).2
      | inr l =>
        cases sign
        · exact sub_nonneg.mpr (hx.2 l).1
        · exact sub_nonneg.mpr (hx.2 l).2
    · intro hx
      exact ⟨fun l => ⟨hx (false, .inl l),
          sub_nonneg.mp (hx (true, .inl l))⟩,
        fun l => ⟨sub_nonneg.mp (hx (false, .inr l)),
          sub_nonneg.mp (hx (true, .inr l))⟩⟩
  let f (u : ℝ) := (1 - u) • p + u • y
  have hlin (m : Bool × (Fin d ⊕ Fin 4)) (u : ℝ) :
      aaSlack L s m (f u) =
        aaSlack L s m p + u * (aaSlack L s m y - aaSlack L s m p) := by
    rcases m with ⟨sign, m⟩
    cases m with
    | inl l =>
      cases sign
      · change (1 - u) * p.1 l + u * y.1 l = p.1 l + u * (y.1 l - p.1 l)
        ring
      · change 1 - ((1 - u) * p.1 l + u * y.1 l) =
          1 - p.1 l + u * ((1 - y.1 l) - (1 - p.1 l))
        ring
    | inr l =>
      cases sign
      · change (1 - u) * p.2 + u * y.2 - L l ((1 - u) • p.1 + u • y.1) =
          p.2 - L l p.1 + u * ((y.2 - L l y.1) - (p.2 - L l p.1))
        rw [aa_affine_mix (L l) (1 - u) u _ _ (by ring)]
        ring
      · change L l ((1 - u) • p.1 + u • y.1) + s l -
            ((1 - u) * p.2 + u * y.2) =
          L l p.1 + s l - p.2 +
            u * ((L l y.1 + s l - y.2) - (L l p.1 + s l - p.2))
        rw [aa_affine_mix (L l) (1 - u) u _ _ (by ring)]
        ring
  let R (m : Bool × (Fin d ⊕ Fin 4)) :=
    if aaSlack L s m p = 0 then (1 : ℝ)
    else aaSlack L s m p / (|aaSlack L s m y - aaSlack L s m p| + 1)
  have hp' := (hmem p).mp hp.1
  have hR (m : Bool × (Fin d ⊕ Fin 4)) : 0 < R m := by
    unfold R
    split
    · exact zero_lt_one
    next h =>
      exact div_pos (lt_of_le_of_ne (hp' m) (Ne.symm h)) (by positivity)
  obtain ⟨m, _, hmin⟩ := Finset.exists_min_image Finset.univ R
    ⟨(false, .inr 0), Finset.mem_univ _⟩
  let δ := R m
  have hδ : 0 < δ := hR m
  have hsegmem (u : ℝ) (hu : |u| = δ) :
      f u ∈ movingIntervalsBody L s := by
    apply (hmem _).mpr
    intro n
    rw [hlin]
    by_cases h : aaSlack L s n p = 0
    · rw [htight n h, h]
      simp
    · have hr : δ ≤ R n := hmin n (Finset.mem_univ _)
      unfold R at hr
      rw [if_neg h] at hr
      have hh := (le_div_iff₀ (by positivity :
        0 < |aaSlack L s n y - aaSlack L s n p| + 1)).mp hr
      have hbound := neg_le_abs (u * (aaSlack L s n y - aaSlack L s n p))
      rw [abs_mul, hu] at hbound
      linarith only [hh, hbound, hδ]
  have hp₁ := hsegmem δ (abs_of_pos hδ)
  have hp₂ := hsegmem (-δ) (by rw [abs_neg, abs_of_pos hδ])
  have hseg : p ∈ openSegment ℝ (f δ) (f (-δ)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    unfold f
    module
  have hv := hp.2
  have heq := @hv (f δ) hp₁ (f (-δ)) hp₂ hseg
  have hcoord : ∃ l, 0 < p.1 l ∧ p.1 l < 1 := by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp (show 0 < (aaFrac q).card by omega)
    have hl' : l ∈ aaFrac p.1 := by
      by_contra h
      have hq := (Finset.mem_filter.mp hl).2
      rw [he l h] at hq
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
    exact ⟨l, (Finset.mem_filter.mp hl').2⟩
  obtain ⟨l, hl₀, hl₁⟩ := hcoord
  have hneq : y.1 l ≠ p.1 l := by
    change cornerVec a l ≠ p.1 l
    cases h : a l <;> simp [cornerVec, h] <;> linarith
  have hdiff : δ * (y.1 l - p.1 l) ≠ 0 :=
    mul_ne_zero hδ.ne' (sub_ne_zero.mpr hneq)
  have hcases : f δ = p ∨ f (-δ) = p ∨ f δ = f (-δ) := by
    first
    | exact Or.inl heq
    | exact Or.inl heq.symm
    | exact Or.inl heq.1
    | exact Or.inl heq.1.symm
    | exact Or.inr (Or.inl heq)
    | exact Or.inr (Or.inr heq)
    | exact Or.inr (Or.inr heq.symm)
  apply hdiff
  rcases hcases with h | h | h
  · have hh := congrArg (fun x : AAPoint d => x.1 l) h
    change (1 - δ) * p.1 l + δ * y.1 l = p.1 l at hh
    linarith only [hh]
  · have hh := congrArg (fun x : AAPoint d => x.1 l) h
    change (1 - -δ) * p.1 l + -δ * y.1 l = p.1 l at hh
    linarith only [hh]
  · have hh := congrArg (fun x : AAPoint d => x.1 l) h
    change (1 - δ) * p.1 l + δ * y.1 l =
      (1 - -δ) * p.1 l + -δ * y.1 l at hh
    linarith only [hh]

private def aaSatAdjust (a : AAData) (r : AAReq) : Prop :=
  aaDouble a.D ∧ ¬aaDouble a.E ∧
    (∀ i ∈ r.1, a.D i = 0) ∧ (∀ j ∈ r.2, a.E j ≤ 1)

private structure AASatStop (a : AAData) (r : AAReq)
    (second : Bool) (c : AAChoice) : Prop where
  reject : AAReject a r second c.1
  tag : 0 < a.g → (r ≤ aaPlus a ∨ r ≤ aaMinus a) →
    aaTied a = c.2.1
  adjust : 0 < a.g → aaNested a →
    (aaSatAdjust a r ∨ aaSatAdjust (aaRev a) r.swap) → a.even = c.1

private theorem aa_sat_stop {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1) (b : AACorner d)
    (second : Bool) (c : AAChoice) (r : AAReq)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hbad : ¬aaAccept (aaAt L s b)
      (aaMenu (aaAt L s b) (aaFee (aaAt L s b) second c)) r) :
    AASatStop (aaAt L s b) r second c := by
  let a := aaAt L s b
  have ha : AARegular a := aa_regular L s b
  refine ⟨aa_reject L s hmin b second c r hi hj hbad, ?_, ?_⟩
  · intro hg hline
    exact (aa_lost_line a ha second c r hg hline hbad).2.2.1
  · intro hg hn hadj
    change 0 < a.g at hg
    change aaNested a at hn
    change a.even = c.1
    by_contra he
    have hextra : r ≤ aaExtra a := by
      rcases hadj with ⟨hd, _, hD, hE⟩ | ⟨_, hd, hE, hD⟩
      · change aaDouble a.D at hd
        rw [aaExtra, if_pos hd]
        exact ⟨fun i hi' => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hD i hi'⟩,
          fun j hj' => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hE j hj'⟩⟩
      · change ¬aaDouble a.D at hd
        rw [aaExtra, if_neg hd]
        exact ⟨fun i hi' => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hD i hi'⟩,
          fun j hj' => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hE j hj'⟩⟩
    apply hbad
    change aaAccept a (aaMenu a (aaFee a second c)) r
    cases second
    · have hf : aaFee a false c = 2 := by
        simp [aaFee, aaPrice, not_lt.mpr hg.le, hg.ne', hn, he]
      rw [hf, aaMenu, if_neg (not_lt.mpr hg.le), if_neg hg.ne',
        if_neg (by decide : (2 : ℕ) ≠ 1), if_neg (by decide : (2 : ℕ) ≠ 3),
        if_pos hn]
      exact Or.inr hextra
    · have hf : aaFee a true c = 3 := by
        simp [aaFee, aaPrice, not_lt.mpr hg.le, hg.ne', hn, he]
      rw [hf, aaMenu, if_neg (not_lt.mpr hg.le), if_neg hg.ne',
        if_neg (by decide : (3 : ℕ) ≠ 1), if_pos rfl]
      refine ⟨r, le_rfl, hi, hj, ?_⟩
      intro i hi' j hj'
      exact aa_extra_fits a hg i (hextra.1 hi') j (hextra.2 hj')

private theorem aa_sat_stop_rev (a : AAData) (r : AAReq)
    (second : Bool) (c : AAChoice) (h : AASatStop a r second c) :
    AASatStop (aaRev a) r.swap second c := by
  refine ⟨aa_rev_reject a r second c.1 h.reject, ?_, ?_⟩
  · intro hg hl
    have hl' : r ≤ aaPlus a ∨ r ≤ aaMinus a := by
      rcases hl with hl | hl
      · exact Or.inr ⟨hl.2, hl.1⟩
      · exact Or.inl ⟨hl.2, hl.1⟩
    have ht : aaTied (aaRev a) = aaTied a := by
      simp [aaTied, aaRev, or_comm]
    rw [ht]
    exact h.tag hg hl'
  · intro hg hn hadj
    have hn' : aaNested a := by
      rcases hn with hn | hn
      · exact Or.inr ⟨hn.2, hn.1⟩
      · exact Or.inl ⟨hn.2, hn.1⟩
    exact h.adjust hg hn' hadj.symm

private theorem aa_sat_unit_adjust (A B C : AAData) (r : AAReq) (t : ℝ)
    (second : Bool) (c : AAChoice)
    (h : AADiagonal A B C r t) (ha : AASatStop A r second c)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (i k : Fin 4) (hi : i ∈ r.1) (hk : k ∈ r.1) (hik : i ≠ k)
    (heq : A.D i = A.D k) (hg : 0 < A.g)
    (hE : ∀ j ∈ r.2, A.E j ≤ 2 * t)
    (hsat : ∃ j ∈ r.2, 1 ≤ A.E j) :
    t = 1 / 2 ∧ A.even = c.1 := by
  obtain ⟨j, hj, hj₁⟩ := hsat
  have ht := h.pos
  have ht' : t < 1 := by linarith [h.half]
  have ht₂ : t = 1 / 2 := by linarith [h.half, hE j hj]
  have he₁ : A.E j = 1 := by linarith [hE j hj]
  obtain ⟨l, hl⟩ := ha.reject.regular.zeroE
  have hjl : j ≠ l := by
    intro e
    rw [e] at he₁
    linarith
  obtain ⟨h₁, h₂⟩ := abs_le.mp (h.stepE j l).1
  obtain ⟨h₃, h₄⟩ := abs_le.mp (h.stepE j l).2
  have hlr : l ∈ r.2 := by
    apply (h.upper j hj l).2.mp
    have hm := (h.upper j hj l).1
    rw [ht₂] at hm ⊢
    linarith
  have hne (u : Fin 4) (hu : u ∈ r.1) (v : Fin 4) (hv : v ∈ r.2) :
      u ≠ v := by
    intro e
    subst v
    exact hdis u hu hv
  have hall := aa_four_labels i k j l hik (hne i hi j hj)
    (hne i hi l hlr) (hne k hk j hj) (hne k hk l hlr) hjl
  have hDj : 0 < A.D j := by
    linarith only [ha.reject.length j, he₁, hg]
  have hDl : 0 < A.D l := by
    linarith only [ha.reject.length l, hl, hg]
  have hDi : A.D i = 0 := by
    obtain ⟨u, hu⟩ := ha.reject.regular.zeroD
    rcases hall u with e | e | e | e
    · rw [e] at hu
      exact hu
    · rw [e] at hu
      exact heq.trans hu
    · rw [e] at hu
      exact (hDj.ne' hu).elim
    · rw [e] at hu
      exact (hDl.ne' hu).elim
  have hDk := heq.symm.trans hDi
  have hD (u : Fin 4) (hu : u ∈ r.1) : A.D u = 0 := by
    rcases hall u with e | e | e | e
    · rw [e]
      exact hDi
    · rw [e]
      exact hDk
    · exact (hne u hu j hj e).elim
    · exact (hne u hu l hlr e).elim
  have hE' (u : Fin 4) (hu : u ∈ r.2) : A.E u ≤ 1 := by
    linarith only [hE u hu, ht₂]
  have hlt : A.g < 1 := by
    by_contra! hn
    have hm : r ≤ aaMinus A := by
      constructor
      · intro u hu
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hD u hu]
        exact aa_narrow_zero hg.le
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hn, hE' u hu⟩⟩
    have hsingle := (ha.reject.minus hg hm).2.2
    exact hik ((hsingle k hk).2 i hi)
  have hei : 1 < A.E i := by linarith only [ha.reject.length i, hDi, hg]
  have hek : 1 < A.E k := by linarith only [ha.reject.length k, hDk, hg]
  have hn : aaNested A := by
    right
    apply (aa_minus_le_iff A).mpr
    intro u hw
    have hw' : A.E u < 1 := hw.resolve_right (fun hh => (not_le.mpr hlt) hh.1)
    rcases hall u with e | e | e | e
    · rw [e] at hw'
      linarith
    · rw [e] at hw'
      linarith
    · rw [e] at hw'
      linarith
    · rw [e, hl]
      exact aa_narrow_zero hg.le
  have hnd : ¬aaDouble A.E := by
    apply aa_not_double A.E l
    intro u hu
    rcases hall u with e | e | e | e
    · rw [e] at hu
      linarith
    · rw [e] at hu
      linarith
    · rw [e] at hu
      linarith
    · exact e
  exact ⟨ht₂, ha.adjust hg hn (Or.inl
    ⟨aa_double_of_two A.D i k hik hDi hDk, hnd, hD, hE'⟩)⟩

private theorem aa_sat_tie_test (a : AAData) (ha : AARegular a)
    (hlen : ∀ u, 1 + a.g ≤ a.D u + a.E u)
    (hg : 0 < a.g) (i k m j : Fin 4)
    (hik : i ≠ k) (him : i ≠ m) (hij : i ≠ j)
    (hkm : k ≠ m) (hkj : k ≠ j) (hmj : m ≠ j)
    (heq : a.D i = a.D k)
    (hi : a.D i < 1) (hk : a.D k < 1) (hm : a.D m < 1)
    (hne : a.D i ≠ a.D m) :
    a.E j = 0 ∧ (aaTied a = true ↔ a.D i < a.D m) := by
  have hall := aa_four_labels i k m j hik him hij hkm hkj hmj
  have hu (u : Fin 4) (h : a.E u = 0) : u = j := by
    rcases hall u with e | e | e | e
    · subst u
      linarith only [hlen i, hi, hg, h]
    · subst u
      linarith only [hlen k, hk, hg, h]
    · subst u
      linarith only [hlen m, hm, hg, h]
    · exact e
  obtain ⟨u, hzero⟩ := ha.zeroE
  have hej : a.E j = 0 := by rw [← hu u hzero]; exact hzero
  have hdj : 1 < a.D j := by linarith only [hlen j, hg, hej]
  refine ⟨hej, ?_⟩
  rw [aaTied, decide_eq_true_eq]
  constructor
  · intro h
    have hd := h.resolve_right (aa_not_double a.E j hu)
    by_contra! hn
    have hpos : 0 < a.D i :=
      (ha.nonnegD m).trans_lt (lt_of_le_of_ne hn (Ne.symm hne))
    apply aa_not_double a.D m _ hd
    intro v hv
    rcases hall v with e | e | e | e
    · rw [e] at hv
      linarith
    · rw [e] at hv
      linarith
    · exact e
    · rw [e] at hv
      linarith
  · intro h
    obtain ⟨v, hv⟩ := ha.zeroD
    have hdi : a.D i = 0 := by
      rcases hall v with e | e | e | e
      · rw [e] at hv
        exact hv
      · rw [e] at hv
        exact heq.trans hv
      · rw [e] at hv
        linarith [ha.nonnegD i]
      · rw [e] at hv
        linarith
    exact Or.inl (aa_double_of_two a.D i k hik hdi (heq.symm.trans hdi))

set_option maxHeartbeats 800000 in
private theorem aa_sat_small_impossible (A B : AAData) (r : AAReq)
    (second : Bool) (c : AAChoice)
    (ha : AASatStop A r second c) (hb : AASatStop B r second c)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (i k : Fin 4) (hi : i ∈ r.1) (hk : k ∈ r.1) (hik : i ≠ k)
    (hai : A.D i = A.D k) (hbi : B.D i = B.D k)
    (hsmall : aaSmall A r) (hsmallB : ∀ u ∈ r.1, B.D u < 1)
    (hpos : ∃ u ∈ r.1, ∃ v ∈ r.2, 0 < aaG A u v)
    (hback : ∀ u ∈ r.1, ∀ v ∈ r.2, aaG A u v < 0 → 0 < aaG B u v)
    (hswitch : ∀ m ∈ r.1, A.D i ≠ A.D m →
      (A.D i < A.D m ∧ B.D m < B.D i) ∨
      (A.D m < A.D i ∧ B.D i < B.D m)) : False := by
  obtain ⟨u, hu, j, hj, hg⟩ := hpos
  have hga : 0 < A.g := hg.trans_le (aa_G_le A ha.reject.regular u j)
  have hDu : A.D u < A.g := by
    unfold aaG at hg
    linarith only [hg, ha.reject.regular.nonnegE j]
  have hEj : A.E j < A.g := by
    unfold aaG at hg
    linarith only [hg, ha.reject.regular.nonnegD u]
  have hex : ∃ v ∈ r.1, A.g < A.D v := by
    by_contra! hn
    have hm := aa_minus_of_small A r hsmall hn
    have hsingle := (ha.reject.minus hga hm).2.2
    exact hik ((hsingle k hk).2 i hi)
  obtain ⟨v, hv, hDv⟩ := hex
  have hne (x : Fin 4) (hx : x ∈ r.1) (y : Fin 4) (hy : y ∈ r.2) :
      x ≠ y := by
    intro e
    subst y
    exact hdis x hx hy
  have hm : ∃ m ∈ r.1, m ≠ i ∧ m ≠ k ∧ A.D i ≠ A.D m := by
    by_cases h : A.D i = A.D u
    · refine ⟨v, hv, ?_, ?_, ?_⟩
      · intro e
        rw [e] at hDv
        linarith
      · intro e
        rw [e] at hDv
        linarith
      · linarith
    · refine ⟨u, hu, ?_, ?_, h⟩
      · intro e
        exact h (by rw [e])
      · intro e
        exact h (by rw [e, hai])
  obtain ⟨m, hm, hmi, hmk, hdiff⟩ := hm
  have hij := hne i hi j hj
  have hkj := hne k hk j hj
  have hmj := hne m hm j hj
  have hall := aa_four_labels i k m j hik hmi.symm hij hmk.symm hkj hmj
  have huniq (l : Fin 4) (hl : l ∈ r.2) : l = j := by
    rcases hall l with e | e | e | e
    · exact (hne i hi l hl e.symm).elim
    · exact (hne k hk l hl e.symm).elim
    · exact (hne m hm l hl e.symm).elim
    · exact e
  have hp : r ≤ aaPlus A := by
    apply aa_plus_of_small A r hsmall
    intro l hl
    rw [huniq l hl]
    exact hEj.le
  have htagA := ha.tag hga (Or.inl hp)
  have hneg := aa_G_neg_D A ha.reject.regular v j hDv
  have hgb' := hback v hv j hj hneg
  have hgb : 0 < B.g := hgb'.trans_le (aa_G_le B hb.reject.regular v j)
  have hsw := hswitch m hm hdiff
  have hdiffB : B.D i ≠ B.D m := by
    rcases hsw with h | h
    · exact h.2.ne'
    · exact h.2.ne
  obtain ⟨_, htA⟩ := aa_sat_tie_test A ha.reject.regular ha.reject.length
    hga i k m j hik hmi.symm hij hmk.symm hkj hmj hai
    (hsmall.1 i hi) (hsmall.1 k hk) (hsmall.1 m hm) hdiff
  obtain ⟨hej, htB⟩ := aa_sat_tie_test B hb.reject.regular hb.reject.length
    hgb i k m j hik hmi.symm hij hmk.symm hkj hmj hbi
    (hsmallB i hi) (hsmallB k hk) (hsmallB m hm) hdiffB
  have hpB : r ≤ aaPlus B := by
    constructor
    · intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (hsmallB l hl)⟩
    · intro l hl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [huniq l hl, hej]
      exact aa_narrow_zero hgb.le
  have htagB := hb.tag hgb (Or.inl hpB)
  rw [htagA] at htA
  rw [htagB] at htB
  rcases hsw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact (not_lt_of_ge h₂.le) (htB.mp (htA.mpr h₁))
  · exact (not_lt_of_ge h₁.le) (htA.mp (htB.mpr h₂))

private theorem aa_sat_weight_switch (t x y : ℝ) (ht : 0 < t) (ht' : t < 1)
    (hm : (1 - t) * x + t * y = 0) (hx : x ≠ 0) :
    (x < 0 ∧ 0 < y) ∨ (0 < x ∧ y < 0) := by
  rcases lt_or_gt_of_ne hx with h | h
  · left
    refine ⟨h, ?_⟩
    by_contra! hn
    have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr ht') h
    have h₂ := mul_nonpos_of_nonneg_of_nonpos ht.le hn
    linarith only [h₁, h₂, hm]
  · right
    refine ⟨h, ?_⟩
    by_contra! hn
    have h₁ := mul_pos (sub_pos.mpr ht') h
    have h₂ := mul_nonneg ht.le hn
    linarith only [h₁, h₂, hm]

private theorem aa_sat_force_lower (A B C : AAData) (r : AAReq) (t : ℝ)
    (second : Bool) (c : AAChoice)
    (ha : AASatStop A r second c) (hb : AASatStop B r second c)
    (hc : AARegular C) (h : AADiagonal A B C r t)
    (hdis : ∀ i ∈ r.1, i ∉ r.2) (hj : r.2.Nonempty)
    (hpos : (∃ i ∈ r.1, ∃ j ∈ r.2, 0 < aaG A i j) ∨
      (∃ i ∈ r.1, ∃ j ∈ r.2, 0 < aaG B i j))
    (hs : ∃ i ∈ r.1, 1 ≤ C.D i) :
    t = 1 / 2 ∧ A.even = c.1 ∧ ¬aaSmall A r := by
  obtain ⟨i, hi, k, hk, hik, hai, hbi, hspan, hgap⟩ :=
    aa_sat_pair A B C r t h hc hs
  obtain ⟨hda, hdb⟩ := aa_sat_lower_small A B C r t h ha.reject.regular
    hb.reject.regular ha.reject.length hb.reject.length hdis hj
    i k hi hk hik hai hbi hspan
  have ht := h.pos
  have ht' : t < 1 := by linarith [h.half]
  have hbackA (u : Fin 4) (hu : u ∈ r.1) (v : Fin 4) (hv : v ∈ r.2)
      (hn : aaG A u v < 0) : 0 < aaG B u v := by
    by_contra! h'
    have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr ht') hn
    have h₂ := mul_nonpos_of_nonneg_of_nonpos ht.le h'
    linarith only [h₁, h₂, h.gaps u hu v hv]
  have hbackB (u : Fin 4) (hu : u ∈ r.1) (v : Fin 4) (hv : v ∈ r.2)
      (hn : aaG B u v < 0) : 0 < aaG A u v := by
    by_contra! h'
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht'.le) h'
    have h₂ := mul_neg_of_pos_of_neg ht hn
    linarith only [h₁, h₂, h.gaps u hu v hv]
  have hswA (m : Fin 4) (hm : m ∈ r.1) (hne : A.D i ≠ A.D m) :
      (A.D i < A.D m ∧ B.D m < B.D i) ∨
      (A.D m < A.D i ∧ B.D i < B.D m) := by
    have hh := aa_sat_weight_switch t (A.D i - A.D m) (B.D i - B.D m)
      ht ht' ((h.lower i hi m).2.mpr hm) (sub_ne_zero.mpr hne)
    rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hswB (m : Fin 4) (hm : m ∈ r.1) (hne : B.D i ≠ B.D m) :
      (B.D i < B.D m ∧ A.D m < A.D i) ∨
      (B.D m < B.D i ∧ A.D i < A.D m) := by
    have he := (h.lower i hi m).2.mpr hm
    have hh := aa_sat_weight_switch (1 - t) (B.D i - B.D m) (A.D i - A.D m)
      (sub_pos.mpr ht') (by linarith) (by linarith only [he])
      (sub_ne_zero.mpr hne)
    rcases hh with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  by_cases hp : ∃ u ∈ r.1, ∃ v ∈ r.2, 0 < aaG A u v
  · have hn : ¬aaSmall A r := by
      intro hs'
      exact aa_sat_small_impossible A B r second c ha hb hdis i k hi hk hik
        hai hbi hs' hdb hp hbackA hswA
    have hlarge : ∃ v ∈ r.2, 1 ≤ A.E v := by
      by_contra! he
      exact hn ⟨hda, he⟩
    obtain ⟨u, hu, v, hv, hpos'⟩ := hp
    have hg := hpos'.trans_le (aa_G_le A ha.reject.regular u v)
    obtain ⟨ht₂, he⟩ := aa_sat_unit_adjust A B C r t second c h ha hdis
      i k hi hk hik hai hg (aa_sat_upper_near A B C r t h ha.reject.regular)
      hlarge
    exact ⟨ht₂, he, hn⟩
  · have hp' := hpos.resolve_left hp
    have hn (j : Fin 4) (hj' : j ∈ r.2) : aaG A i j ≤ 0 :=
      not_lt.mp (fun h' => hp ⟨i, hi, j, hj', h'⟩)
    have heb := aa_sat_upper_far A B C r t h hb.reject.regular i hi hgap hn
    exact (aa_sat_small_impossible B A r second c hb ha hdis i k hi hk hik
      hbi hai ⟨hdb, heb⟩ hda hp' hbackB hswB).elim

private theorem aa_sat_force (A B C : AAData) (r : AAReq) (t : ℝ)
    (second : Bool) (c : AAChoice)
    (ha : AASatStop A r second c) (hb : AASatStop B r second c)
    (hc : AARegular C) (h : AADiagonal A B C r t)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (hi : r.1.Nonempty) (hj : r.2.Nonempty)
    (hpos : (∃ i ∈ r.1, ∃ j ∈ r.2, 0 < aaG A i j) ∨
      (∃ i ∈ r.1, ∃ j ∈ r.2, 0 < aaG B i j))
    (hs : ¬aaSmall C r) :
    t = 1 / 2 ∧ A.even = c.1 ∧ ¬aaSmall A r := by
  by_cases hd : ∃ i ∈ r.1, 1 ≤ C.D i
  · exact aa_sat_force_lower A B C r t second c ha hb hc h hdis hj hpos hd
  · have he : ∃ j ∈ r.2, 1 ≤ C.E j := by
      by_contra! hn
      apply hs
      exact ⟨fun i hi' => lt_of_not_ge (fun hh => hd ⟨i, hi', hh⟩), hn⟩
    have hp : (∃ i ∈ r.swap.1, ∃ j ∈ r.swap.2, 0 < aaG (aaRev A) i j) ∨
        (∃ i ∈ r.swap.1, ∃ j ∈ r.swap.2, 0 < aaG (aaRev B) i j) := by
      rcases hpos with ⟨i, hi', j, hj', h'⟩ | ⟨i, hi', j, hj', h'⟩
      · exact Or.inl ⟨j, hj', i, hi', by rw [aa_rev_G]; exact h'⟩
      · exact Or.inr ⟨j, hj', i, hi', by rw [aa_rev_G]; exact h'⟩
    obtain ⟨ht, heven, hn⟩ := aa_sat_force_lower (aaRev A) (aaRev B)
      (aaRev C) r.swap t second c (aa_sat_stop_rev A r second c ha)
      (aa_sat_stop_rev B r second c hb)
      ⟨hc.nonnegE, hc.nonnegD, hc.zeroE, hc.zeroD⟩
      (aa_rev_diagonal A B C r t h)
      (fun i hi' hj' => hdis i hj' hi') hi hp he
    exact ⟨ht, heven, fun h' => hn (aa_rev_small A r h')⟩

private theorem aa_square_saturation {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice)
    (p : AAPoint d) (hp : IsVertex (movingIntervalsBody L s) p)
    (hind : IntervalColsIndep L (aaFrac p.1))
    (hrank : (aaFrac p.1).card + 1 ≤
      (aaReq L s p).1.card + (aaReq L s p).2.card)
    (hi : (aaReq L s p).1.Nonempty) (hj : (aaReq L s p).2.Nonempty)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (he : ∀ j, j ∉ aaFrac p.1 → q j = p.1 j)
    (j k : Fin d) (hjk : j ≠ k) (hf : aaFrac q = {j, k})
    (hdiag : aaRad (q j) = aaRad (q k))
    (hD : ∀ i ∈ (aaReq L s p).1, intervalLowerSlack L i q = 0)
    (hE : ∀ i ∈ (aaReq L s p).2, intervalUpperSlack L s i q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (hfull : q = p.1 ∨ 4 ≤ (aaReq L s p).1.card + (aaReq L s p).2.card)
    (z : Bool) (hd : aaDist q (cornerVec (aaEnd q k z)) = 1)
    (hsat : ¬aaSmall (aaAt L s (aaEnd q k z)) (aaReq L s p)) :
    aaHit L s second c p.1 (aaReq L s p) := by
  by_contra hbad
  let r := aaReq L s p
  let t := aaRad (q j)
  have hjq : j ∈ aaFrac q := by simp [hf]
  have hkq : k ∈ aaFrac q := by simp [hf]
  have ht : 0 < t := aa_rad_pos q j hjq
  have ht' : t ≤ 1 / 2 := by
    unfold t aaRad
    rcases le_total (q j) (1 - q j) with h | h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      linarith
  have hdis (i : Fin 4) (hi' : i ∈ r.1) (hj' : i ∈ r.2) : False := by
    have h₁ : p.2 = L i p.1 := (Finset.mem_filter.mp hi').2
    have h₂ : p.2 = L i p.1 + s i := (Finset.mem_filter.mp hj').2
    linarith only [h₁, h₂, hNorm.1 i]
  obtain ⟨heD, heE⟩ := aa_sat_extremes L s hNorm p hp.1 hi hj q hD hE hg hfull
  have hstop (b : AACorner d) (hb : aaFace q b) :
      AASatStop (aaAt L s b) r second c := by
    apply aa_sat_stop L s hmin b second c r hi hj
    intro h
    exact hbad ⟨b, aa_face_of_agree p.1 q he b hb, h⟩
  have hturn (w : Bool) : aaTurn (aaEnd q k w) k = aaEnd q k (!w) := by
    funext l
    by_cases hl : l = k
    · subst l
      simp [aaTurn, aaEnd]
    · simp [aaTurn, aaEnd, hl]
  have hforce (w : Bool)
      (hdist : 1 ≤ aaDist q (cornerVec (aaEnd q k w)))
      (hs : ¬aaSmall (aaAt L s (aaEnd q k w)) r) :
      t = 1 / 2 ∧ (aaAt L s (aaEnd q k (!w))).even = c.1 ∧
        ¬aaSmall (aaAt L s (aaEnd q k (!w))) r := by
    let b := aaEnd q k w
    let a := aaTurn b k
    let u := aaTurn b j
    have hb : aaFace q b := aa_end_face q k hkq w
    have ha : aaFace q a := aa_turn_face q b hb k hkq
    have hu : aaFace q u := aa_turn_face q b hb j hjq
    have hmix : (1 - t) • cornerVec a + t • cornerVec u = q :=
      aa_diag_mix q hq j k hjk hf hdiag w hdist
    have hdata : AADiagonal (aaAt L s a) (aaAt L s u) (aaAt L s b) r t :=
      aa_sat_diagonal_data L s hLe q r heD heE hg b j k t ht ht' hmix
    have hcard : (aaFrac q).card = 2 := by simp [hf, hjk]
    have hpos := aa_sat_positive_gap L s p hp q he a u ha hu t ht
      (by linarith) hmix hi hj hcard hdata.gaps
    have hh := aa_sat_force (aaAt L s a) (aaAt L s u) (aaAt L s b) r t
      second c (hstop a ha) (hstop u hu) (aa_regular L s b) hdata
      hdis hi hj hpos hs
    have heq : a = aaEnd q k (!w) := hturn w
    rw [heq] at hh
    exact hh
  obtain ⟨ht₂, he₁, hs₁⟩ := hforce z hd.ge hsat
  have hkhalf : q k = 1 / 2 := by
    have hh : aaRad (q k) = 1 / 2 := hdiag.symm.trans ht₂
    unfold aaRad at hh
    rcases le_total (q k) (1 - q k) with h | h
    · rw [min_eq_left h] at hh
      exact hh
    · rw [min_eq_right h] at hh
      linarith
  have hd' : 1 ≤ aaDist q (cornerVec (aaEnd q k (!z))) := by
    rw [aa_dist_face q hq _ (aa_end_face q k hkq (!z)), hf,
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton,
      aa_end_other q hq j k hjk (!z)]
    change 1 ≤ t + |cornerVec (aaEnd q k (!z)) k - q k|
    rw [ht₂, hkhalf]
    cases z <;> norm_num [cornerVec, aaEnd]
  obtain ⟨_, he₂, _⟩ := hforce (!z) hd' hs₁
  rw [Bool.not_not] at he₂
  have hpar := aa_end_parity L s q k
  cases z
  · exact hpar (he₂.trans he₁.symm)
  · exact hpar (he₁.trans he₂.symm)

private theorem aa_G_step {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hLe : ∀ j, intervalSpread L j ≤ 1) (b : AACorner d) (k : Fin d)
    (i l : Fin 4) :
    |aaG (aaAt L s (aaTurn b k)) i l - aaG (aaAt L s b) i l| ≤ 1 := by
  have h₁ := aa_gain L hLe i l (cornerVec b) (cornerVec (aaTurn b k))
  have h₂ := aa_gain L hLe l i (cornerVec b) (cornerVec (aaTurn b k))
  rw [aa_turn_dist] at h₁ h₂
  rw [aa_G_corner, aa_G_corner]
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem aa_corner_length {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1) (b : AACorner d) (i : Fin 4) :
    1 + (aaAt L s b).g ≤ (aaAt L s b).D i + (aaAt L s b).E i := by
  have hs : 1 ≤ s i := by
    rw [← hmin]
    exact Finset.inf'_le s (Finset.mem_univ i)
  simp only [aaAt, intervalLowerSlack, intervalUpperSlack, intervalGap]
  linarith only [hs]

private theorem aa_far_jump (A B C : AAData) (r : AAReq)
    (ha : AARegular A) (hc : AARegular C)
    (hla : ∀ i, 1 + A.g ≤ A.D i + A.E i)
    (hlc : ∀ i, 1 + C.g ≤ C.D i + C.E i)
    (hr : AAReach A B C r)
    (hba : ∀ i j, aaG B i j ≤ aaG A i j + 1)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (hs : aaSmall A r) (hg : 0 < A.g)
    (i j k l : Fin 4)
    (hi : i ∈ r.1) (hj : j ∈ r.2)
    (hmi : A.g < A.D i) (hmj : A.g < A.E j)
    (hk : A.D k = 0) (hl : A.E l = 0)
    (hlarge : ∃ u ∈ r.1, 1 ≤ C.D u) :
    1 ≤ C.D i - C.D k := by
  have hij : i ≠ j := by
    intro h
    subst j
    exact hdis i hi hj
  have hik : i ≠ k := by
    intro h
    rw [h] at hmi
    linarith
  have hil : i ≠ l := by
    intro h
    subst l
    linarith only [hla i, hl, hs.1 i hi, hg]
  have hjk : j ≠ k := by
    intro h
    subst k
    linarith only [hla j, hk, hs.2 j hj, hg]
  have hjl : j ≠ l := by
    intro h
    rw [h] at hmj
    linarith
  have hkl : k ≠ l := by
    intro h
    subst l
    linarith only [hla k, hk, hl, hg]
  have hall := aa_four_labels i j k l hij hik hil hjk hjl hkl
  obtain ⟨u, hu, hcu⟩ := hlarge
  obtain ⟨v, hv⟩ := hc.zeroD
  have horder : A.D v ≤ A.D u := by
    linarith only [hr.lower u v, hcu, hv]
  have hvl : v ≠ l := by
    intro h
    subst v
    linarith only [horder, hla l, hl, hs.1 u hu, hg]
  have hvj : v ≠ j := by
    intro h
    subst v
    have hC : aaG C u j ≤ -2 := by
      unfold aaG
      linarith only [hlc j, hv, hcu]
    have hA : aaG A u j ≤ -1 := by
      linarith only [hr.gap u j, hC]
    have hB : aaG B u j ≤ 0 := by
      linarith only [hba u j, hA]
    have hpos := aa_reach_nonneg A B C r hr u hu j hj
      (by linarith only [hA]) hB
    linarith only [hC, hpos]
  have huv : u ≠ v := by
    intro h
    rw [h] at hcu
    linarith
  have huj : u ≠ j := by
    intro h
    subst u
    exact hdis j hu hj
  have hul : u ≠ l := by
    intro h
    subst u
    linarith only [hla l, hl, hs.1 l hu, hg]
  have hu' : u = i ∨ u = k := by
    rcases hall u with h | h | h | h
    · exact Or.inl h
    · exact (huj h).elim
    · exact Or.inr h
    · exact (hul h).elim
  have hv' : v = i ∨ v = k := by
    rcases hall v with h | h | h | h
    · exact Or.inl h
    · exact (hvj h).elim
    · exact Or.inr h
    · exact (hvl h).elim
  rcases aa_two_orders i k u v huv hu' hv' with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩
  · rw [hu₁] at hcu
    rw [hv₁] at hv
    linarith only [hcu, hv]
  · rw [hu₁, hv₁] at horder
    linarith only [horder, hk, hmi, hg]

private theorem aa_rev_length (a : AAData)
    (h : ∀ i, 1 + a.g ≤ a.D i + a.E i) :
    ∀ i, 1 + (aaRev a).g ≤ (aaRev a).D i + (aaRev a).E i := by
  intro i
  change 1 + a.g ≤ a.E i + a.D i
  rw [add_comm (a.E i)]
  exact h i

private theorem aa_rev_regular (a : AAData) (h : AARegular a) :
    AARegular (aaRev a) :=
  ⟨h.nonnegE, h.nonnegD, h.zeroE, h.zeroD⟩

set_option maxHeartbeats 800000 in
private theorem aa_far_lower_impossible (A B C D : AAData) (r : AAReq)
    (ha : AARegular A) (hb : AARegular B)
    (hc : AARegular C) (hd : AARegular D)
    (hla : ∀ i, 1 + A.g ≤ A.D i + A.E i)
    (hlb : ∀ i, 1 + B.g ≤ B.D i + B.E i)
    (hlc : ∀ i, 1 + C.g ≤ C.D i + C.E i)
    (hld : ∀ i, 1 + D.g ≤ D.D i + D.E i)
    (hr : AAReach A B C r) (hr' : AAReach B A D r)
    (hab : ∀ i j, |aaG B i j - aaG A i j| ≤ 1)
    (hac : ∀ i j, |aaG C i j - aaG A i j| ≤ 1)
    (hcd : ∀ i j, |(D.D i - D.D j) - (C.D i - C.D j)| ≤ 1)
    (hce : ∀ i j, |(D.E i - D.E j) - (C.E i - C.E j)| ≤ 1)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (hsa : aaSmall A r) (hsb : aaSmall B r)
    (hca : aaCrash A r) (hcb : aaCrash B r)
    (hlarge : ∃ u ∈ r.1, 1 ≤ C.D u)
    (hfar : ¬aaSmall D r) : False := by
  obtain ⟨hga, ⟨i, hi, hmi⟩, ⟨j, hj, hmj⟩⟩ := hca
  obtain ⟨hgb, ⟨i', hi', hmi'⟩, ⟨j', hj', hmj'⟩⟩ := hcb
  obtain ⟨k, hk⟩ := ha.zeroD
  obtain ⟨l, hl⟩ := ha.zeroE
  have hba (u v : Fin 4) : aaG B u v ≤ aaG A u v + 1 := by
    linarith only [(abs_le.mp (hab u v)).2]
  have hab' (u v : Fin 4) : aaG A u v ≤ aaG B u v + 1 := by
    linarith only [(abs_le.mp (hab u v)).1]
  have hjump := aa_far_jump A B C r ha hc hla hlc hr hba hdis hsa hga
    i j k l hi hj hmi hmj hk hl hlarge
  have hCneg : aaG C i j < 0 := by
    have h₂ := aa_G_neg_E A ha k j hmj
    have h₃ := (abs_le.mp (hac k j)).2
    unfold aaG at h₂ h₃ ⊢
    linarith only [h₂, h₃, hjump]
  have hBij : 0 < aaG B i j := by
    by_contra! hn
    have h₁ := aa_reach_nonneg A B C r hr i hi j hj
      (aa_G_neg_D A ha i j hmi).le hn
    exact (not_lt_of_ge h₁) hCneg
  have hii' : i' ≠ i := by
    intro he
    subst i'
    exact (not_lt_of_ge hBij.le) (aa_G_neg_D B hb i j hmi')
  have hjj' : j' ≠ j := by
    intro he
    subst j'
    exact (not_lt_of_ge hBij.le) (aa_G_neg_E B hb i j hmj')
  have hne (u : Fin 4) (hu : u ∈ r.1) (v : Fin 4) (hv : v ∈ r.2) :
      u ≠ v := by
    intro he
    subst v
    exact hdis u hu hv
  have hall := aa_four_labels i i' j j' hii'.symm
    (hne i hi j hj) (hne i hi j' hj') (hne i' hi' j hj)
    (hne i' hi' j' hj') hjj'.symm
  have hki : k = i' := by
    rcases hall k with h | h | h | h
    · rw [h] at hk
      linarith
    · exact h
    · subst k
      linarith only [hla j, hk, hsa.2 j hj, hga]
    · subst k
      linarith only [hla j', hk, hsa.2 j' hj', hga]
  have hlj : l = j' := by
    rcases hall l with h | h | h | h
    · subst l
      linarith only [hla i, hl, hsa.1 i hi, hga]
    · subst l
      linarith only [hla i', hl, hsa.1 i' hi', hga]
    · rw [h] at hl
      linarith
    · exact h
  subst k
  subst l
  have hbi : B.D i = 0 := by
    obtain ⟨u, hu⟩ := hb.zeroD
    rcases hall u with h | h | h | h
    · rw [h] at hu
      exact hu
    · rw [h] at hu
      linarith
    · subst u
      linarith only [hlb j, hu, hsb.2 j hj, hgb]
    · subst u
      linarith only [hlb j', hu, hsb.2 j' hj', hgb]
  have hbj : B.E j = 0 := by
    obtain ⟨u, hu⟩ := hb.zeroE
    rcases hall u with h | h | h | h
    · subst u
      linarith only [hlb i, hu, hsb.1 i hi, hgb]
    · subst u
      linarith only [hlb i', hu, hsb.1 i' hi', hgb]
    · rw [h] at hu
      exact hu
    · rw [h] at hu
      linarith
  by_cases hD : ∃ u ∈ r.1, 1 ≤ D.D u
  · have h := aa_far_jump B A D r hb hd hlb hld hr' hab' hdis hsb hgb
      i' j' i j hi' hj' hmi' hmj' hbi hbj hD
    linarith only [h, hjump, (abs_le.mp (hcd i i')).1]
  · have hE : ∃ v ∈ r.2, 1 ≤ D.E v := by
      by_contra! hn
      apply hfar
      refine ⟨?_, hn⟩
      intro u hu
      exact lt_of_not_ge (fun h => hD ⟨u, hu, h⟩)
    have hrev (u v : Fin 4) :
        aaG (aaRev A) u v ≤ aaG (aaRev B) u v + 1 := by
      rw [aa_rev_G, aa_rev_G]
      exact hab' v u
    have h := aa_far_jump (aaRev B) (aaRev A) (aaRev D) r.swap
      (aa_rev_regular B hb) (aa_rev_regular D hd)
      (aa_rev_length B hlb) (aa_rev_length D hld)
      (aa_rev_reach B A D r hr') hrev
      (fun u hu hv => hdis u hv hu) (aa_rev_small B r hsb) hgb
      j' i' j i hj' hi' hmj' hmi' hbj hbi hE
    change 1 ≤ D.E j' - D.E j at h
    have horder : C.E j ≤ C.E j' := by
      linarith only [h, (abs_le.mp (hce j' j)).2]
    have hpos := aa_reach_pos A B C r hr i hi j' hj'
      (aa_G_neg_D A ha i j' hmi).le (aa_G_neg_E B hb i j' hmj')
    unfold aaG at hCneg hpos
    linarith only [horder, hCneg, hpos]

private theorem aa_two_large_far {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (j k : Fin d) (hjk : j ≠ k) (hf : aaFrac q = {j, k})
    (hord : aaRad (q j) ≤ aaRad (q k))
    (r : AAReq) (hrank : 3 ≤ r.1.card + r.2.card)
    (hdis : ∀ i ∈ r.1, i ∉ r.2)
    (hD : ∀ i ∈ r.1, intervalLowerSlack L i q = 0)
    (hE : ∀ i ∈ r.2, intervalUpperSlack L s i q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (hnear : ∀ z : Bool, aaSmall (aaAt L s (aaEnd q k z)) r)
    (hcrash : ∀ z : Bool, aaCrash (aaAt L s (aaEnd q k z)) r)
    (hfar : ∀ z : Bool, ¬aaSmall (aaAt L s (aaTurn (aaEnd q k z) j)) r) :
    False := by
  let a := aaEnd q k false
  let b := aaEnd q k true
  let u := aaTurn a j
  let v := aaTurn b j
  let A := aaAt L s a
  let B := aaAt L s b
  let C := aaAt L s u
  let D := aaAt L s v
  have hab' : aaTurn a k = b := by
    funext l
    by_cases h : l = k
    · subst l
      simp [a, b, aaTurn, aaEnd]
    · simp [a, b, aaTurn, aaEnd, h]
  have huv : aaTurn u k = v := by
    funext l
    by_cases h : l = k
    · subst l
      simp [u, v, a, b, aaTurn, aaEnd, hjk.symm]
    · by_cases h' : l = j
      · subst l
        simp [u, v, a, b, aaTurn, aaEnd, hjk]
      · simp [u, v, a, b, aaTurn, aaEnd, h, h']
  have hab (i l : Fin 4) : |aaG B i l - aaG A i l| ≤ 1 := by
    have hh := aa_G_step L s hLe a k i l
    rw [hab'] at hh
    exact hh
  have hac (i l : Fin 4) : |aaG C i l - aaG A i l| ≤ 1 :=
    aa_G_step L s hLe a j i l
  have hcd (i l : Fin 4) :
      |(D.D i - D.D l) - (C.D i - C.D l)| ≤ 1 := by
    have hh := aa_side_step L s hLe true u k i l
    rw [huv] at hh
    exact hh
  have hce (i l : Fin 4) :
      |(D.E i - D.E l) - (C.E i - C.E l)| ≤ 1 := by
    have hh := aa_side_step L s hLe false u k i l
    rw [huv] at hh
    exact hh
  have hr : AAReach A B C r :=
    aa_square_reach L s hLe q hq j k hjk hf hord r hD hE hg false
  have hr' : AAReach B A D r :=
    aa_square_reach L s hLe q hq j k hjk hf hord r hD hE hg true
  have ha : AARegular A := aa_regular L s a
  have hb : AARegular B := aa_regular L s b
  have hc : AARegular C := aa_regular L s u
  have hd : AARegular D := aa_regular L s v
  have hla : ∀ i, 1 + A.g ≤ A.D i + A.E i := aa_corner_length L s hmin a
  have hlb : ∀ i, 1 + B.g ≤ B.D i + B.E i := aa_corner_length L s hmin b
  have hlc : ∀ i, 1 + C.g ≤ C.D i + C.E i := aa_corner_length L s hmin u
  have hld : ∀ i, 1 + D.g ≤ D.D i + D.E i := aa_corner_length L s hmin v
  by_cases hlarge : ∃ i ∈ r.1, 1 ≤ C.D i
  · exact aa_far_lower_impossible A B C D r ha hb hc hd hla hlb hlc hld
      hr hr' hab hac hcd hce hdis (hnear false) (hnear true)
      (hcrash false) (hcrash true) hlarge (hfar true)
  · have hlarge' : ∃ i ∈ r.2, 1 ≤ C.E i := by
      by_contra! h
      apply hfar false
      refine ⟨?_, h⟩
      intro i hi
      exact lt_of_not_ge (fun hh => hlarge ⟨i, hi, hh⟩)
    have habR (i l : Fin 4) :
        |aaG (aaRev B) i l - aaG (aaRev A) i l| ≤ 1 := by
      rw [aa_rev_G, aa_rev_G]
      exact hab l i
    have hacR (i l : Fin 4) :
        |aaG (aaRev C) i l - aaG (aaRev A) i l| ≤ 1 := by
      rw [aa_rev_G, aa_rev_G]
      exact hac l i
    have hfarR : ¬aaSmall (aaRev D) r.swap := by
      intro h
      exact hfar true ⟨h.2, h.1⟩
    exact aa_far_lower_impossible (aaRev A) (aaRev B) (aaRev C) (aaRev D)
      r.swap (aa_rev_regular A ha) (aa_rev_regular B hb)
      (aa_rev_regular C hc) (aa_rev_regular D hd)
      (aa_rev_length A hla) (aa_rev_length B hlb)
      (aa_rev_length C hlc) (aa_rev_length D hld)
      (aa_rev_reach A B C r hr) (aa_rev_reach B A D r hr')
      habR hacR hce hcd (fun i hi hi' => hdis i hi' hi)
      (aa_rev_small A r (hnear false)) (aa_rev_small B r (hnear true))
      (aa_rev_crash A r (hcrash false)) (aa_rev_crash B r (hcrash true))
      hlarge' hfarR

private theorem aa_mixed_square {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice)
    (p : AAPoint d) (hp : IsVertex (movingIntervalsBody L s) p)
    (hind : IntervalColsIndep L (aaFrac p.1))
    (hf3 : (aaFrac p.1).card ≤ 3)
    (hrank : (aaFrac p.1).card + 1 ≤
      (aaReq L s p).1.card + (aaReq L s p).2.card)
    (hi : (aaReq L s p).1.Nonempty) (hj : (aaReq L s p).2.Nonempty)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (he : ∀ j, j ∉ aaFrac p.1 → q j = p.1 j)
    (hf : (aaFrac q).card = 2)
    (hD : ∀ i ∈ (aaReq L s p).1, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ (aaReq L s p).2, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q)
    (hfull : q = p.1 ∨ 4 ≤ (aaReq L s p).1.card + (aaReq L s p).2.card) :
    aaHit L s second c p.1 (aaReq L s p) := by
  have hsub : aaFrac q ⊆ aaFrac p.1 := by
    intro l hl
    by_contra hn
    have hh := (Finset.mem_filter.mp hl).2
    rw [he l hn] at hh
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  have hrank' : 3 ≤ (aaReq L s p).1.card + (aaReq L s p).2.card := by
    have hh := Finset.card_le_card hsub
    omega
  have hdis : ∀ i ∈ (aaReq L s p).1, i ∉ (aaReq L s p).2 := by
    intro i h₁ h₂
    have h₃ : p.2 = L i p.1 := (Finset.mem_filter.mp h₁).2
    have h₄ : p.2 = L i p.1 + s i := (Finset.mem_filter.mp h₂).2
    linarith only [h₃, h₄, hNorm.1 i]
  have hcoords : ∃ j k : Fin d, j ≠ k ∧ aaFrac q = {j, k} ∧
      aaRad (q j) ≤ aaRad (q k) := by
    obtain ⟨j, k, hjk, hset⟩ := Finset.card_eq_two.mp hf
    rcases le_total (aaRad (q j)) (aaRad (q k)) with h | h
    · exact ⟨j, k, hjk, hset, h⟩
    · exact ⟨k, j, hjk.symm, by rw [hset, Finset.pair_comm], h⟩
  obtain ⟨j, k, hjk, hset, hord⟩ := hcoords
  let r := aaReq L s p
  let N := fun z : Bool => aaEnd q k z
  let F := fun z : Bool => aaTurn (N z) j
  have hjq : j ∈ aaFrac q := by simp [hset]
  have hkq : k ∈ aaFrac q := by simp [hset]
  have hN (z : Bool) : aaFace q (N z) := aa_end_face q k hkq z
  have hF (z : Bool) : aaFace q (F z) := aa_turn_face q (N z) (hN z) j hjq
  by_cases hnear : ∀ z : Bool, aaSmall (aaAt L s (N z)) r
  · by_contra hbad
    have hreject (b : AACorner d) (hb : aaFace q b) :
        AAReject (aaAt L s b) r second c.1 := by
      apply aa_reject L s hmin b second c r hi hj
      intro h
      exact hbad ⟨b, aa_face_of_agree p.1 q he b hb, h⟩
    let A := aaAt L s (N false)
    let B := aaAt L s (N true)
    let C := aaAt L s (F false)
    let D := aaAt L s (F true)
    have hab : A.even ≠ B.even := aa_end_parity L s q k
    have hac : A.even ≠ C.even := (aa_turn_parity L s (N false) j).symm
    have hbd : B.even ≠ D.even := (aa_turn_parity L s (N true) j).symm
    have hcd : C.even ≠ D.even := by
      intro h
      rcases aa_bool_choice A.even B.even C.even hab with h' | h'
      · exact hac h'
      · exact hbd (h'.trans h)
    have hAC : AAReach A B C r :=
      aa_square_reach L s hLe q hq j k hjk hset hord r hD hE hg false
    have hBD : AAReach B A D r :=
      aa_square_reach L s hLe q hq j k hjk hset hord r hD hE hg true
    obtain ⟨hca, hcb, hlargeC, hlargeD⟩ :=
      aa_near_failures A B C D r second c.1
        (hreject _ (hN false)) (hreject _ (hN true))
        (hreject _ (hF false)) (hreject _ (hF true))
        hAC hBD hi hj hdis (hnear false) (hnear true) hab hac hbd hcd
    apply aa_two_large_far L s hmin hLe q hq j k hjk hset hord r
      hrank' hdis hD hE hg hnear
    · intro z
      cases z
      · exact hca
      · exact hcb
    · intro z
      cases z
      · exact hlargeC
      · exact hlargeD
  · push Not at hnear
    obtain ⟨z, hsat⟩ := hnear
    have hd : 1 ≤ aaDist q (cornerVec (N z)) := by
      by_contra! h
      exact hsat (aa_small_of_close L s hLe q r hD hE (N z) h)
    have hd' : aaDist q (cornerVec (N z)) = 1 :=
      le_antisymm (aa_square_near_dist q hq j k hjk hset hord z) hd
    have hdiag : aaRad (q j) = aaRad (q k) := by
      apply le_antisymm hord
      by_contra! h
      exact (not_lt_of_ge hd) (aa_square_dist q hq j k hjk hset h z)
    exact aa_square_saturation L s hNorm hmin hLe second c p hp hind hrank
      hi hj q hq he j k hjk hset hdiag hD hE hg hfull z hd' hsat

private theorem aa_mixed_nontrivial_face {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice)
    (p : AAPoint d) (hp : IsVertex (movingIntervalsBody L s) p)
    (hind : IntervalColsIndep L (aaFrac p.1))
    (hf3 : (aaFrac p.1).card ≤ 3)
    (hrank : (aaFrac p.1).card + 1 ≤
      (aaReq L s p).1.card + (aaReq L s p).2.card)
    (hi : (aaReq L s p).1.Nonempty) (hj : (aaReq L s p).2.Nonempty)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (he : ∀ j, j ∉ aaFrac p.1 → q j = p.1 j)
    (hf : 1 ≤ (aaFrac q).card) (hf2 : (aaFrac q).card ≤ 2)
    (hD : ∀ i ∈ (aaReq L s p).1, intervalLowerSlack L i q = 0)
    (hE : ∀ j ∈ (aaReq L s p).2, intervalUpperSlack L s j q = 0)
    (hg : 0 ≤ intervalGap L s q) :
    aaHit L s second c p.1 (aaReq L s p) := by
  by_cases hf1 : (aaFrac q).card = 1
  · obtain ⟨b, hb, ha⟩ :=
      aa_mixed_edge L s hLe second c q (aaReq L s p) hq hf1 hi hj hD hE hg
    exact ⟨b, aa_face_of_agree p.1 q he b hb, ha⟩
  have hq2 : (aaFrac q).card = 2 := by omega
  by_cases hfull : 4 ≤ (aaReq L s p).1.card + (aaReq L s p).2.card
  · exact aa_mixed_square L s hNorm hmin hLe second c p hp hind hf3 hrank
      hi hj q hq he hq2 hD hE hg (Or.inr hfull)
  · have hsub : aaFrac q ⊆ aaFrac p.1 := by
      intro j hj'
      by_contra hn
      have h := (Finset.mem_filter.mp hj').2
      rw [he j hn] at h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hcard := Finset.card_le_card hsub
    have hp2 : (aaFrac p.1).card = 2 := by omega
    obtain ⟨hDp, hEp⟩ := aa_tight_slacks L s p hp.1
    have hgp : 0 ≤ intervalGap L s p.1 := by
      obtain ⟨i, hii⟩ := hi
      obtain ⟨j, hjj⟩ := hj
      have h1 : p.2 = L i p.1 := (Finset.mem_filter.mp hii).2
      have h2 : p.2 = L j p.1 + s j := (Finset.mem_filter.mp hjj).2
      have ht := aa_gap_identity L s p.1 i j
      rw [hDp i hii, hEp j hjj] at ht
      linarith
    exact aa_mixed_square L s hNorm hmin hLe second c p hp hind hf3 hrank
      hi hj p.1 hp.1.1 (fun _ _ => rfl) hp2 hDp hEp hgp (Or.inl rfl)

private theorem aa_vertex_hit {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice)
    (p : AAPoint d) (hp : IsVertex (movingIntervalsBody L s) p) :
    aaHit L s second c p.1 (aaReq L s p) := by
  obtain ⟨hind, hf3, hrank, hmove⟩ :=
    lemma_Z_move (by decide : 2 ≤ 4) L s hNorm p hp
  by_cases hm : (aaReq L s p).1.Nonempty ∧ (aaReq L s p).2.Nonempty
  · obtain ⟨q, hq, he, hf2, hD, hE, hg⟩ := hmove hm.1 hm.2
    by_cases hf : (aaFrac q).card = 0
    · obtain ⟨b, hb, ha⟩ :=
        aa_mixed_fixed L s second c q (aaReq L s p) hq hf hm.1 hm.2 hD hE hg
      exact ⟨b, aa_face_of_agree p.1 q he b hb, ha⟩
    · exact aa_mixed_nontrivial_face L s hNorm hmin hLe second c p hp
        hind hf3 hrank hm.1 hm.2 q hq he (by omega) hf2 hD hE hg
  · have hpure :
        ¬(aaReq L s p).1.Nonempty ∨ ¬(aaReq L s p).2.Nonempty :=
      not_and_or.mp hm
    by_cases hf : (aaFrac p.1).card = 0
    · exact aa_pure_fixed L s second c p hp.1 hpure hf
    · exact aa_pure_nontrivial_face L s hNorm hmin hLe second c p hp hpure
        hind (by omega) hf3 hrank

/-! ## Assembling and averaging the covers -/

private theorem aa_cover_bound {d : ℕ}
    (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1)
    (second : Bool) (c : AAChoice) :
    illuminationNumber (movingIntervalsBody L s) ≤
      ∑ b : AACorner d, aaFee (aaAt L s b) second c := by
  classical
  choose W hcard hserve using aa_realize L s hNorm hmin second c
  let V := Finset.univ.biUnion W
  have hVcard : V.card ≤ ∑ b : AACorner d, aaFee (aaAt L s b) second c := by
    apply le_trans (Finset.card_biUnion_le)
    exact Finset.sum_le_sum fun b _ => hcard b
  have hall (p : AAPoint d) (hp : p ∈ movingIntervalsBody L s) :
      ∃ w ∈ V, IlluminatesBy (movingIntervalsBody L s) w p := by
    obtain ⟨x, hx, hface, hreq⟩ := aa_tight_vertex L s p hp
    obtain ⟨b, hb, hhit⟩ := aa_vertex_hit L s hNorm hmin hLe second c x hx
    obtain ⟨w, hw, hserv⟩ := hserve b (aaReq L s x) hhit
    have hwV : w ∈ V :=
      Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hw⟩
    refine ⟨w, hwV, ?_⟩
    exact movingIntervals_illuminatesBy_of_reqs L s hNorm p hp b (hface b hb) w
      (aa_serves_mono L b hreq hserv)
  have hVne : V.Nonempty := by
    obtain ⟨p, hp⟩ := hNorm.2.1
    obtain ⟨w, hw, _⟩ := hall p (interior_subset hp)
    exact ⟨w, hw⟩
  have hclosed : IsClosed (movingIntervalsBody L s) := by
    have hbase : IsClosed {p : AAPoint d | p.1 ∈ unitCube d} :=
      (isConvexBody_unitCube d).isClosed.preimage continuous_fst
    have hcont (i : Fin 4) : Continuous (fun p : AAPoint d => L i p.1) := by
      have he (x : Fin d → ℝ) : L i x = (L i).linear x + L i 0 := by
        simpa [vadd_eq_add] using (L i).map_vadd (0 : Fin d → ℝ) x
      have he' : (fun p : AAPoint d => L i p.1) =
          (fun p : AAPoint d => (L i).linear p.1 + L i 0) :=
        funext fun p => he p.1
      rw [he']
      exact ((L i).linear.continuous_of_finiteDimensional.comp continuous_fst).add
        continuous_const
    have hrows : IsClosed {p : AAPoint d |
        ∀ i, L i p.1 ≤ p.2 ∧ p.2 ≤ L i p.1 + s i} := by
      rw [Set.setOf_forall]
      apply isClosed_iInter
      intro i
      rw [Set.setOf_and]
      exact (isClosed_le (hcont i) continuous_snd).inter
        (isClosed_le continuous_snd ((hcont i).add continuous_const))
    exact hbase.inter hrows
  have hill : Illuminates (movingIntervalsBody L s) (V : Set (AAPoint d)) := by
    intro p hp
    rw [intrinsicFrontier_eq_sdiff hclosed] at hp
    exact hall p hp.1
  exact (illuminationNumber_le_of_illuminates_body hill hVne).trans hVcard

private theorem aa_average_bound {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hcover : ∀ second : Bool, ∀ c : AAChoice,
      illuminationNumber (movingIntervalsBody L s) ≤
        ∑ b : AACorner d, aaFee (aaAt L s b) second c) :
    24 * illuminationNumber (movingIntervalsBody L s) +
      4 * posCornerCount L s + 3 * flatCornerCount L s ≤ 24 * 2 ^ (d + 1) := by
  have hsum (second : Bool) :
      16 * illuminationNumber (movingIntervalsBody L s) ≤
        ∑ b : AACorner d, ∑ c : AAChoice, aaFee (aaAt L s b) second c := by
    calc
      _ = ∑ _c : AAChoice, illuminationNumber (movingIntervalsBody L s) := by
        simp [AAChoice]
      _ ≤ ∑ c : AAChoice, ∑ b : AACorner d, aaFee (aaAt L s b) second c :=
        Finset.sum_le_sum fun c _ => hcover second c
      _ = _ := Finset.sum_comm
  have htotal := Finset.sum_congr (s₁ := (Finset.univ : Finset (AACorner d)))
    rfl (fun b _ => aa_fee_sum (aaAt L s b))
  have hpos :
      (∑ b : AACorner d, if 0 < (aaAt L s b).g then 8 else 0 : ℕ) =
        posCornerCount L s * 8 := by
    change (∑ b : AACorner d, if 0 < intervalGap L s (cornerVec b)
      then 8 else 0 : ℕ) = _
    rw [← Finset.sum_filter]
    simp [posCornerCount]
  have hflat :
      (∑ b : AACorner d, if (aaAt L s b).g = 0 then 6 else 0 : ℕ) =
        flatCornerCount L s * 6 := by
    change (∑ b : AACorner d, if intervalGap L s (cornerVec b) = 0
      then 6 else 0 : ℕ) = _
    rw [← Finset.sum_filter]
    simp [flatCornerCount]
  have hc : (∑ _b : AACorner d, (96 : ℕ)) = 2 ^ d * 96 := by
    simp [AACorner, Fintype.card_fun]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htotal
  rw [hpos, hflat, hc] at htotal
  have hfirst := hsum false
  have hsecond := hsum true
  rw [pow_succ]
  omega

private theorem aa_unit_bound {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (hmin : intervalMinLen s = 1)
    (hLe : ∀ j, intervalSpread L j ≤ 1) :
    24 * illuminationNumber (movingIntervalsBody L s) +
      4 * posCornerCount L s + 3 * flatCornerCount L s ≤ 24 * 2 ^ (d + 1) := by
  exact aa_average_bound L s (aa_cover_bound L s hNorm hmin hLe)

/-! ## Rescaling the last coordinate -/

private theorem aa_sup_mul (r : ℝ) (hr : 0 < r) (f : Fin 4 → ℝ) :
    Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => r * f i) =
      r * Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ f := by
  obtain ⟨i, hi, hmax⟩ :=
    Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  have he : Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ f = f i := by
    apply le_antisymm
    · apply Finset.sup'_le
      exact hmax
    · exact Finset.le_sup' f hi
  rw [he]
  apply le_antisymm
  · apply Finset.sup'_le
    intro j hj
    exact mul_le_mul_of_nonneg_left (hmax j hj) hr.le
  · exact Finset.le_sup' (fun j => r * f j) hi

private theorem aa_inf_mul (r : ℝ) (hr : 0 < r) (f : Fin 4 → ℝ) :
    Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => r * f i) =
      r * Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ f := by
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ _⟩
  have he : Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ f = f i := by
    apply le_antisymm
    · exact Finset.inf'_le f hi
    · apply Finset.le_inf'
      exact hmin
  rw [he]
  apply le_antisymm
  · exact Finset.inf'_le (fun j => r * f j) hi
  · apply Finset.le_inf'
    intro j hj
    exact mul_le_mul_of_nonneg_left (hmin j hj) hr.le

private def aaScale {d : ℕ} (r : ℝ) :
    AAPoint d →ₗ[ℝ] AAPoint d where
  toFun p := (p.1, r * p.2)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · exact mul_add r x.2 y.2
  map_smul' a x := by
    apply Prod.ext
    · rfl
    · change r * (a * x.2) = a * (r * x.2)
      ring

private theorem aa_scale_left_inv {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (p : AAPoint d) : aaScale r⁻¹ (aaScale r p) = p := by
  apply Prod.ext
  · rfl
  · change r⁻¹ * (r * p.2) = p.2
    rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]

private theorem aa_scale_right_inv {d : ℕ} {r : ℝ} (hr : r ≠ 0)
    (p : AAPoint d) : aaScale r (aaScale r⁻¹ p) = p := by
  apply Prod.ext
  · rfl
  · change r * (r⁻¹ * p.2) = p.2
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]

private theorem aa_scale_injective {d : ℕ} {r : ℝ} (hr : r ≠ 0) :
    Function.Injective (aaScale (d := d) r) := by
  intro x y h
  have hh := congrArg (aaScale (d := d) r⁻¹) h
  simpa only [aa_scale_left_inv hr] using hh

private theorem aa_scale_mem {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (r : ℝ) (hr : 0 < r) (p : AAPoint d) :
    aaScale r p ∈ movingIntervalsBody (fun i => r • L i) (fun i => r * s i) ↔
      p ∈ movingIntervalsBody L s := by
  change (p.1 ∈ unitCube d ∧ ∀ i,
    r * L i p.1 ≤ r * p.2 ∧ r * p.2 ≤ r * L i p.1 + r * s i) ↔
    (p.1 ∈ unitCube d ∧ ∀ i, L i p.1 ≤ p.2 ∧ p.2 ≤ L i p.1 + s i)
  simp only [← mul_add, mul_le_mul_iff_right₀ hr]

private theorem aa_scale_image {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (r : ℝ) (hr : 0 < r) :
    (aaScale (d := d) r).toAffineMap '' movingIntervalsBody L s =
      movingIntervalsBody (fun i => r • L i) (fun i => r * s i) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (aa_scale_mem L s r hr q).mpr hq
  · intro hp
    refine ⟨aaScale r⁻¹ p, ?_, aa_scale_right_inv hr.ne' p⟩
    apply (aa_scale_mem L s r hr _).mp
    rw [aa_scale_right_inv hr.ne']
    exact hp

private theorem aa_scale_normalized {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (r : ℝ) (hr : 0 < r) :
    IsNormalizedMovingIntervals (fun i => r • L i) (fun i => r * s i) := by
  refine ⟨fun i => mul_pos hr (hNorm.1 i), ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hNorm.2.1
    let U := (aaScale (d := d) r⁻¹) ⁻¹' interior (movingIntervalsBody L s)
    have hopen : IsOpen U :=
      isOpen_interior.preimage (aaScale (d := d) r⁻¹).continuous_of_finiteDimensional
    have hsub : U ⊆ movingIntervalsBody (fun i => r • L i) (fun i => r * s i) := by
      intro q hq
      have hh := (aa_scale_mem L s r hr (aaScale r⁻¹ q)).mpr (interior_subset hq)
      rw [aa_scale_right_inv hr.ne'] at hh
      exact hh
    refine ⟨aaScale r p, interior_maximal hsub hopen ?_⟩
    change aaScale r⁻¹ (aaScale r p) ∈ interior (movingIntervalsBody L s)
    rw [aa_scale_left_inv hr.ne']
    exact hp
  · intro j
    obtain ⟨⟨p, hp, hpj⟩, ⟨q, hq, hqj⟩⟩ := hNorm.2.2.1 j
    exact ⟨⟨aaScale r p, (aa_scale_mem L s r hr p).mpr hp, hpj⟩,
      ⟨aaScale r q, (aa_scale_mem L s r hr q).mpr hq, hqj⟩⟩
  · intro i
    obtain ⟨⟨p, hp, hpi⟩, ⟨q, hq, hqi⟩⟩ := hNorm.2.2.2 i
    constructor
    · refine ⟨aaScale r p, (aa_scale_mem L s r hr p).mpr hp, ?_⟩
      change r * p.2 = r * L i p.1
      rw [hpi]
    · refine ⟨aaScale r q, (aa_scale_mem L s r hr q).mpr hq, ?_⟩
      change r * q.2 = r * L i q.1 + r * s i
      rw [hqi, mul_add]

private theorem aa_scale_gap {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (r : ℝ) (hr : 0 < r) (x : Fin d → ℝ) :
    intervalGap (fun i => r • L i) (fun i => r * s i) x =
      r * intervalGap L s x := by
  change
    Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => r * L i x) -
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => r * L i x + r * s i) =
    r * (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => L i x) -
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => L i x + s i))
  simp only [← mul_add]
  rw [aa_sup_mul r hr (fun i => L i x),
    aa_inf_mul r hr (fun i => L i x + s i), mul_sub]

private theorem aa_scale_spread {d : ℕ} (L : AAForms d)
    (r : ℝ) (hr : 0 < r) (j : Fin d) :
    intervalSpread (fun i => r • L i) j = r * intervalSpread L j := by
  change
    Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => r * intervalSlope L i j) -
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => r * intervalSlope L i j) =
    r * (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun i => intervalSlope L i j) -
      Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => intervalSlope L i j))
  rw [aa_sup_mul r hr (fun i => intervalSlope L i j),
    aa_inf_mul r hr (fun i => intervalSlope L i j), mul_sub]

private theorem aa_min_pos (s : Fin 4 → ℝ) (hs : ∀ i, 0 < s i) :
    0 < intervalMinLen s := by
  obtain ⟨i, hi, hmin⟩ :=
    Finset.exists_min_image Finset.univ s ⟨0, Finset.mem_univ _⟩
  have hh : s i ≤ intervalMinLen s := by
    unfold intervalMinLen
    apply Finset.le_inf'
    exact hmin
  exact (hs i).trans_le hh

private theorem aa_integer_bound {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hLe : ∀ j, intervalSpread L j ≤ intervalMinLen s) :
    24 * illuminationNumber (movingIntervalsBody L s) +
      4 * posCornerCount L s + 3 * flatCornerCount L s ≤ 24 * 2 ^ (d + 1) := by
  let r := (intervalMinLen s)⁻¹
  have hpos := aa_min_pos s hNorm.1
  have hr : 0 < r := inv_pos.mpr hpos
  have he : r * intervalMinLen s = 1 := inv_mul_cancel₀ hpos.ne'
  let L' : AAForms d := fun i => r • L i
  let s' : Fin 4 → ℝ := fun i => r * s i
  have hn : IsNormalizedMovingIntervals L' s' := aa_scale_normalized L s hNorm r hr
  have hm : intervalMinLen s' = 1 := by
    change Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ (fun i => r * s i) = 1
    rw [aa_inf_mul r hr s]
    exact he
  have hl (j : Fin d) : intervalSpread L' j ≤ 1 := by
    change intervalSpread (fun i => r • L i) j ≤ 1
    rw [aa_scale_spread L r hr j]
    exact (mul_le_mul_of_nonneg_left (hLe j) hr.le).trans he.le
  have hnum :
      illuminationNumber (movingIntervalsBody L' s') =
        illuminationNumber (movingIntervalsBody L s) := by
    have hinj : Set.InjOn (aaScale (d := d) r).toAffineMap
        (affineSpan ℝ (movingIntervalsBody L s)) :=
      (aa_scale_injective hr.ne').injOn
    have hh := illuminationNumber_image_of_injOn
      (K := movingIntervalsBody L s) (aaScale (d := d) r).toAffineMap hinj
    rw [aa_scale_image L s r hr] at hh
    exact hh
  have hg (x : Fin d → ℝ) : intervalGap L' s' x = r * intervalGap L s x :=
    aa_scale_gap L s r hr x
  have hmul (x : ℝ) : 0 < r * x ↔ 0 < x := by
    constructor
    · intro h
      by_contra! hx
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le hx)) h
    · exact mul_pos hr
  have hp : posCornerCount L' s' = posCornerCount L s := by
    simp only [posCornerCount, hg, hmul]
  have hf : flatCornerCount L' s' = flatCornerCount L s := by
    simp only [flatCornerCount, hg, mul_eq_zero, hr.ne', false_or]
  have h := aa_unit_bound L' s' hn hm hl
  rw [hnum, hp, hf] at h
  exact h

/-! ## Dimension, integrality, and equality -/

private theorem aa_vectorSpan_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (hK : (interior K).Nonempty) : vectorSpan ℝ K = ⊤ := by
  obtain ⟨p, hp⟩ := hK
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  apply top_unique
  intro v _
  by_cases hv : v = 0
  · rw [hv]
    exact Submodule.zero_mem _
  have hnv := norm_pos_iff.mpr hv
  let t : ℝ := ε / (2 * ‖v‖)
  have ht : 0 < t := div_pos hε (by positivity)
  have htn : t * ‖v‖ = ε / 2 := by
    unfold t
    field_simp
  have hz : p + t • v ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, htn]
    linarith
  have hpK : p ∈ K := interior_subset hp
  have htv : t • v ∈ vectorSpan ℝ K := by
    have hh := sub_mem_vectorSpan_of_mem_affineSpan
      (subset_affineSpan ℝ K hz) (subset_affineSpan ℝ K hpK)
    simpa using hh
  have hh := (vectorSpan ℝ K).smul_mem t⁻¹ htv
  simpa [smul_smul, ht.ne'] using hh

private theorem aa_dimension {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) :
    affineDim (movingIntervalsBody L s) = d + 1 := by
  unfold affineDim
  rw [aa_vectorSpan_top _ hNorm.2.1]
  simp [Module.finrank_prod]

private theorem aa_ceil_bound (I h f N : ℕ)
    (hbound : 24 * I + 4 * h + 3 * f ≤ 24 * N) :
    I + Nat.ceil ((h : ℝ) / 6 + (f : ℝ) / 8) ≤ N := by
  have hnat : 4 * h + 3 * f ≤ 24 * (N - I) := by omega
  have hreal :
      4 * (h : ℝ) + 3 * (f : ℝ) ≤ 24 * ((N - I : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hceil : Nat.ceil ((h : ℝ) / 6 + (f : ℝ) / 8) ≤ N - I := by
    apply Nat.ceil_le.mpr
    linarith
  omega

private theorem aa_all_open_of_counts {d : ℕ} (L : AAForms d) (s : Fin 4 → ℝ)
    (hp : posCornerCount L s = 0) (hf : flatCornerCount L s = 0) :
    ∀ b : AACorner d, intervalGap L s (cornerVec b) < 0 := by
  intro b
  rcases lt_trichotomy (intervalGap L s (cornerVec b)) 0 with h | h | h
  · exact h
  · have hne : 0 < flatCornerCount L s := by
      unfold flatCornerCount
      apply Finset.card_pos.mpr
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    omega
  · have hne : 0 < posCornerCount L s := by
      unfold posCornerCount
      apply Finset.card_pos.mpr
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    omega

/-- **Theorem 1.13(a) (`\label{four}`(a), App. E):** For `m = 4` normalized moving intervals with
inclusive spreads `c_j ≤ min_i s_i`, `I(K) ≤ 2^(d' + 1)` with equality iff `IsParallelotope K`,
and `I(K) + ⌈h / 6 + f_0 / 8⌉ ≤ 2^(d' + 1)`. -/
theorem theorem_1_13_part_a {d' : ℕ}
    (L : Fin 4 → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hLe : ∀ j : Fin d', intervalSpread L j ≤ intervalMinLen s) :
    illuminationNumber (movingIntervalsBody L s) ≤ 2 ^ (d' + 1) ∧
    (illuminationNumber (movingIntervalsBody L s) = 2 ^ (d' + 1) ↔
      IsParallelotope (movingIntervalsBody L s)) ∧
    illuminationNumber (movingIntervalsBody L s) +
      Nat.ceil ((posCornerCount L s : ℝ) / 6 + (flatCornerCount L s : ℝ) / 8) ≤ 2 ^ (d' + 1) := by
  have hbound := aa_integer_bound L s hNorm hLe
  refine ⟨by omega, ?_, aa_ceil_bound _ _ _ _ hbound⟩
  constructor
  · intro he
    have hp : posCornerCount L s = 0 := by omega
    have hf : flatCornerCount L s = 0 := by omega
    have hopen := aa_all_open_of_counts L s hp hf
    exact ((lemma_Z_open (by decide : 1 ≤ 4) L s hNorm).2 hopen).2.mp he
  · intro hpar
    rw [illuminationNumber_of_isParallelotope hpar, aa_dimension L s hNorm]

end SlabsIllumination
