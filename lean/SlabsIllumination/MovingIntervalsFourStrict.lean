-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.MovingIntervalsCore
import Mathlib.Tactic

/-!
# Family AAZ (Appendix D `Z:strictapp`): Four Moving Intervals with Strict Spreads (`Theorem 1.13(b)`)

Proves `theorem_1_13_part_b`: for a normalized moving-interval polytope with `m = 4` and strict
spreads `c_j < min_i s_i`, `I(K) ≤ 2^d - ⌈(h + f_0) / 3⌉`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

open scoped Classical

private abbrev Row := Fin 4
private abbrev Base (d : ℕ) := Fin d → ℝ
private abbrev Corner (d : ℕ) := Fin d → Bool
private abbrev Dir (d : ℕ) := Base d × ℝ
private abbrev Rows (d : ℕ) := Row → Base d →ᵃ[ℝ] ℝ

private def lowerSet {d : ℕ} (L : Rows d) (p : Dir d) : Finset Row :=
  Finset.univ.filter fun i => p.2 = L i p.1

private def upperSet {d : ℕ} (L : Rows d) (s : Row → ℝ) (p : Dir d) : Finset Row :=
  Finset.univ.filter fun i => p.2 = L i p.1 + s i

private def freeSet {d : ℕ} (x : Base d) : Finset (Fin d) :=
  Finset.univ.filter fun j => 0 < x j ∧ x j < 1

private def respects {d : ℕ} (x : Base d) (b : Corner d) : Prop :=
  ∀ j, (x j = 0 → b j = false) ∧ (x j = 1 → b j = true)

private def parity {d : ℕ} (b : Corner d) : Bool :=
  decide ((∑ j, if b j then 1 else 0 : ℕ) % 2 = 0)

private def thin {d : ℕ} (p : Option Bool) (b : Corner d) : Prop :=
  p = some (parity b)

private def rich {d : ℕ} (p : Option Bool) (b : Corner d) : Prop :=
  p = some (!parity b)

private lemma minLen_le (s : Row → ℝ) (i : Row) :
    intervalMinLen s ≤ s i := by
  unfold intervalMinLen
  exact Finset.inf'_le s (Finset.mem_univ i)

private lemma minLen_pos {s : Row → ℝ} (hs : ∀ i, 0 < s i) :
    0 < intervalMinLen s := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_inf'
    (show (Finset.univ : Finset Row).Nonempty from ⟨0, Finset.mem_univ _⟩) s
  unfold intervalMinLen
  rw [hi]
  exact hs i

private lemma lowerSlack_nonneg {d : ℕ} (L : Rows d) (i : Row) (x : Base d) :
    0 ≤ intervalLowerSlack L i x := by
  unfold intervalLowerSlack
  exact sub_nonneg.mpr (Finset.le_sup' (fun k => L k x) (Finset.mem_univ i))

private lemma upperSlack_nonneg {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (i : Row) (x : Base d) :
    0 ≤ intervalUpperSlack L s i x := by
  unfold intervalUpperSlack
  exact sub_nonneg.mpr
    (Finset.inf'_le (fun k => L k x + s k) (Finset.mem_univ i))

private lemma lowerSlack_zero {d : ℕ} (L : Rows d) (x : Base d) :
    ∃ i, intervalLowerSlack L i x = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_sup'
    (show (Finset.univ : Finset Row).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k x)
  exact ⟨i, sub_eq_zero.mpr hi⟩

private lemma upperSlack_zero {d : ℕ} (L : Rows d) (s : Row → ℝ) (x : Base d) :
    ∃ i, intervalUpperSlack L s i x = 0 := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_inf'
    (show (Finset.univ : Finset Row).Nonempty from ⟨0, Finset.mem_univ _⟩)
    (fun k => L k x + s k)
  exact ⟨i, sub_eq_zero.mpr hi.symm⟩

private lemma slack_identity {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (i j : Row) (x : Base d) :
    intervalGap L s x - (intervalLowerSlack L i x + intervalUpperSlack L s j x) =
      L i x - (L j x + s j) := by
  unfold intervalGap intervalLowerSlack intervalUpperSlack
  ring

private lemma lowerSet_zero {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (p : Dir d) (hp : p ∈ movingIntervalsBody L s) :
    ∀ i ∈ lowerSet L p, intervalLowerSlack L i p.1 = 0 := by
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  apply le_antisymm _ (lowerSlack_nonneg L i p.1)
  unfold intervalLowerSlack
  apply sub_nonpos.mpr
  apply Finset.sup'_le
  intro k _
  exact (hp.2 k).1.trans_eq he

private lemma upperSet_zero {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (p : Dir d) (hp : p ∈ movingIntervalsBody L s) :
    ∀ i ∈ upperSet L s p, intervalUpperSlack L s i p.1 = 0 := by
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  apply le_antisymm _ (upperSlack_nonneg L s i p.1)
  unfold intervalUpperSlack
  apply sub_nonpos.mpr
  apply Finset.le_inf'
  intro k _
  exact he.symm.le.trans (hp.2 k).2

private lemma serves_mono {d : ℕ} {L : Rows d} {b : Corner d}
    {I J I' J' : Finset Row} {w : Dir d}
    (h : ServesIntervalReqs L b I J w) (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    ServesIntervalReqs L b I' J' w :=
  ⟨h.1, fun i hi => h.2.1 i (hI hi), fun j hj => h.2.2 j (hJ hj)⟩

private lemma pure_directions {d : ℕ} (L : Rows d) (b : Corner d) :
    ∃ W : Finset (Dir d), W.card ≤ 2 ∧
      ∀ I J : Finset Row, I = ∅ ∨ J = ∅ →
        ∃ w ∈ W, ServesIntervalReqs L b I J w := by
  let u : Base d := fun j => if b j then -1 else 1
  have hu : IsStrictlyInwardAtCorner b u := by
    intro j
    cases h : b j <;> simp [u, h]
  let f : Row → ℝ := fun i => (L i).linear u
  let lo := Finset.univ.inf' (show (Finset.univ : Finset Row).Nonempty from
    ⟨0, Finset.mem_univ _⟩) f
  let hi := Finset.univ.sup' (show (Finset.univ : Finset Row).Nonempty from
    ⟨0, Finset.mem_univ _⟩) f
  refine ⟨{(u, hi + 1), (u, lo - 1)}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · intro I J h
    rcases h with rfl | rfl
    · refine ⟨(u, lo - 1), by simp, hu, by simp, ?_⟩
      intro j _
      have hj : lo ≤ f j := Finset.inf'_le f (Finset.mem_univ j)
      change lo - 1 < f j
      linarith
    · refine ⟨(u, hi + 1), by simp, hu, ?_, by simp⟩
      intro i _
      have hi' : f i ≤ hi := Finset.le_sup' f (Finset.mem_univ i)
      change f i < hi + 1
      linarith

/-! ## Changing the vertical scale in the compatibility lemma -/

private lemma scaled_normalization {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (a : ℝ) (ha : 0 < a) :
    IsNormalizedMovingIntervals (fun i => a • L i) (fun i => a * s i) := by
  let L' : Rows d := fun i => a • L i
  let s' : Row → ℝ := fun i => a * s i
  let F : Dir d → Dir d := fun p => (p.1, a * p.2)
  let G : Dir d → Dir d := fun p => (p.1, p.2 / a)
  have hF : ∀ p ∈ movingIntervalsBody L s, F p ∈ movingIntervalsBody L' s' := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    intro i
    change a * L i p.1 ≤ a * p.2 ∧ a * p.2 ≤ a * L i p.1 + a * s i
    rw [← mul_add]
    exact ⟨mul_le_mul_of_nonneg_left (hp.2 i).1 ha.le,
      mul_le_mul_of_nonneg_left (hp.2 i).2 ha.le⟩
  have hG : G ⁻¹' movingIntervalsBody L s ⊆ movingIntervalsBody L' s' := by
    intro p hp
    change G p ∈ movingIntervalsBody L s at hp
    have h := hF (G p) hp
    have he : F (G p) = p := by
      apply Prod.ext
      · rfl
      · change a * (p.2 / a) = p.2
        field_simp
    rwa [he] at h
  change IsNormalizedMovingIntervals L' s'
  refine ⟨fun i => mul_pos ha (hNorm.1 i), ?_, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hNorm.2.1
    have hc : Continuous G := by
      unfold G
      fun_prop
    refine ⟨F p, interior_maximal
      ((Set.preimage_mono interior_subset).trans hG)
      (isOpen_interior.preimage hc) ?_⟩
    change G (F p) ∈ interior (movingIntervalsBody L s)
    have he : G (F p) = p := by
      ext <;> simp [F, G, ha.ne']
    rwa [he]
  · intro j
    obtain ⟨⟨p, hp, he⟩, ⟨q, hq, hf⟩⟩ := hNorm.2.2.1 j
    exact ⟨⟨F p, hF p hp, he⟩, ⟨F q, hF q hq, hf⟩⟩
  · intro i
    obtain ⟨⟨p, hp, he⟩, ⟨q, hq, hf⟩⟩ := hNorm.2.2.2 i
    refine ⟨⟨F p, hF p hp, ?_⟩, ⟨F q, hF q hq, ?_⟩⟩
    · change a * p.2 = a * L i p.1
      rw [he]
    · change a * q.2 = a * L i q.1 + a * s i
      rw [hf, mul_add]

private lemma compat_general {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (b : Corner d) (hcross : 0 ≤ intervalGap L s (cornerVec b)) :
    ∃ W : Finset (Dir d), W.card ≤ 3 ∧
      ∀ I J : Finset Row, I.Nonempty → J.Nonempty →
        (∀ i ∈ I, ∀ j ∈ J,
          L j (cornerVec b) + s j - L i (cornerVec b) < intervalMinLen s) →
        ∃ w ∈ W, ServesIntervalReqs L b I J w := by
  let a := (intervalMinLen s)⁻¹
  have hm := minLen_pos hNorm.1
  have ha : 0 < a := inv_pos.mpr hm
  have ha1 : a * intervalMinLen s = 1 := inv_mul_cancel₀ hm.ne'
  let L' : Rows d := fun i => a • L i
  let s' : Row → ℝ := fun i => a * s i
  have hn : IsNormalizedMovingIntervals L' s' :=
    scaled_normalization L s hNorm a ha
  have hmin : intervalMinLen s' = 1 := by
    apply le_antisymm
    · obtain ⟨i, _, hi⟩ := Finset.univ.exists_mem_eq_inf'
        (show (Finset.univ : Finset Row).Nonempty from
          ⟨0, Finset.mem_univ _⟩) s
      have he : intervalMinLen s = s i := hi
      exact (minLen_le s' i).trans (by
        change a * s i ≤ 1
        rw [← he, ha1])
    · unfold intervalMinLen
      apply Finset.le_inf'
      intro i _
      change 1 ≤ a * s i
      rw [← ha1]
      exact mul_le_mul_of_nonneg_left (minLen_le s i) ha.le
  have hc : 0 ≤ intervalGap L' s' (cornerVec b) := by
    obtain ⟨i, hi⟩ := lowerSlack_zero L (cornerVec b)
    obtain ⟨j, hj⟩ := upperSlack_zero L s (cornerVec b)
    have hh := slack_identity L s i j (cornerVec b)
    have h₁ : 0 ≤ L i (cornerVec b) - (L j (cornerVec b) + s j) := by
      linarith
    have h₂ := slack_identity L' s' i j (cornerVec b)
    have h₃ := lowerSlack_nonneg L' i (cornerVec b)
    have h₄ := upperSlack_nonneg L' s' j (cornerVec b)
    have h₅ : 0 ≤ L' i (cornerVec b) - (L' j (cornerVec b) + s' j) := by
      change 0 ≤ a * L i (cornerVec b) -
        (a * L j (cornerVec b) + a * s j)
      rw [← mul_add, ← mul_sub]
      exact mul_nonneg ha.le h₁
    linarith
  obtain ⟨W, hW, hserve⟩ := lemma_AA_compat L' s' hn hmin b hc
  let back : Dir d → Dir d := fun w => (w.1, w.2 / a)
  refine ⟨W.image back, Finset.card_image_le.trans hW, ?_⟩
  intro I J hI hJ hIJ
  have hc' : ∀ i ∈ I, ∀ j ∈ J,
      L' j (cornerVec b) + s' j - L' i (cornerVec b) < 1 := by
    intro i hi j hj
    change a * L j (cornerVec b) + a * s j - a * L i (cornerVec b) < 1
    rw [← mul_add, ← mul_sub, ← ha1]
    exact mul_lt_mul_of_pos_left (hIJ i hi j hj) ha
  obtain ⟨w, hw, h⟩ := hserve I J hI hJ hc'
  refine ⟨back w, Finset.mem_image.mpr ⟨w, hw, rfl⟩, h.1, ?_, ?_⟩
  · intro i hi
    change (L i).linear w.1 < w.2 / a
    apply (lt_div_iff₀ ha).mpr
    rw [mul_comm]
    exact h.2.1 i hi
  · intro j hj
    change w.2 / a < (L j).linear w.1
    apply (div_lt_iff₀ ha).mpr
    rw [mul_comm]
    exact h.2.2 j hj

/-! ## The two lists at a crossing -/

private structure Site (s : Row → ℝ) where
  D : Row → ℝ
  E : Row → ℝ
  g : ℝ
  dnonneg : ∀ i, 0 ≤ D i
  enonneg : ∀ i, 0 ≤ E i
  dzero : ∃ i, D i = 0
  ezero : ∃ j, E j = 0
  diag : ∀ i, D i + E i = g + s i

private def site {d : ℕ} (L : Rows d) (s : Row → ℝ) (x : Base d) : Site s where
  D i := intervalLowerSlack L i x
  E i := intervalUpperSlack L s i x
  g := intervalGap L s x
  dnonneg i := lowerSlack_nonneg L i x
  enonneg i := upperSlack_nonneg L s i x
  dzero := lowerSlack_zero L x
  ezero := upperSlack_zero L s x
  diag i := by
    have h := slack_identity L s i i x
    linarith

private def atCorner {d : ℕ} (L : Rows d) (s : Row → ℝ) (b : Corner d) : Site s :=
  site L s (cornerVec b)

namespace Site

variable {s : Fin 4 → ℝ}

private def flip (z : Site s) : Site s where
  D := z.E
  E := z.D
  g := z.g
  dnonneg := z.enonneg
  enonneg := z.dnonneg
  dzero := z.ezero
  ezero := z.dzero
  diag i := by rw [add_comm, z.diag]

private def G (z : Site s) (i j : Row) : ℝ :=
  z.g - (z.D i + z.E j)

private lemma G_flip (z : Site s) (i j : Row) :
    z.flip.G i j = z.G j i := by
  change z.g - (z.E i + z.D j) = z.g - (z.D j + z.E i)
  rw [add_comm]

private lemma G_lower (z : Site s) (i j : Row) :
    z.G i j = z.D j - z.D i - s j := by
  unfold G
  linarith [z.diag j]

private lemma G_upper (z : Site s) (i j : Row) :
    z.G i j = z.E i - z.E j - s i := by
  unfold G
  linarith [z.diag i]

private lemma G_le (z : Site s) (i j : Row) : z.G i j ≤ z.g := by
  unfold G
  linarith [z.dnonneg i, z.enonneg j]

private lemma G_diag (z : Site s) (i : Row) : z.G i i = -s i := by
  rw [G_lower]
  ring

private def broad (z : Site s) : Finset Row :=
  Finset.univ.filter fun i => z.D i < intervalMinLen s

private def narrow (z : Site s) : Finset Row :=
  z.broad.filter fun i => z.D i ≤ z.g

private lemma mem_broad {z : Site s} {i : Row} :
    i ∈ z.broad ↔ z.D i < intervalMinLen s := by
  simp [broad]

private lemma mem_narrow {z : Site s} {i : Row} :
    i ∈ z.narrow ↔ z.D i < intervalMinLen s ∧ z.D i ≤ z.g := by
  simp [narrow, mem_broad]

private lemma narrow_sub (z : Site s) : z.narrow ⊆ z.broad :=
  Finset.filter_subset _ _

private lemma narrow_nonempty (z : Site s)
    (hm : 0 < intervalMinLen s) (hc : 0 ≤ z.g) : z.narrow.Nonempty := by
  obtain ⟨i, hi⟩ := z.dzero
  exact ⟨i, mem_narrow.mpr ⟨by rw [hi]; exact hm, by rw [hi]; exact hc⟩⟩

private lemma broad_nonempty (z : Site s)
    (hm : 0 < intervalMinLen s) : z.broad.Nonempty := by
  obtain ⟨i, hi⟩ := z.dzero
  exact ⟨i, mem_broad.mpr (by rw [hi]; exact hm)⟩

private lemma narrow_disjoint_broad (z : Site s) :
    Disjoint z.narrow z.flip.broad := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have h₁ := (mem_narrow.mp hi).2
  have h₂ : z.E i < intervalMinLen s := mem_broad.mp hj
  linarith [z.diag i, minLen_le s i]

private lemma broad_disjoint_narrow (z : Site s) :
    Disjoint z.broad z.flip.narrow :=
  (narrow_disjoint_broad z.flip).symm

private lemma compat_left (z : Site s) :
    ∀ i ∈ z.narrow, ∀ j ∈ z.flip.broad,
      -intervalMinLen s < z.G i j := by
  intro i hi j hj
  have h₁ := (mem_narrow.mp hi).2
  have h₂ : z.E j < intervalMinLen s := mem_broad.mp hj
  unfold G
  linarith

private lemma compat_right (z : Site s) :
    ∀ i ∈ z.broad, ∀ j ∈ z.flip.narrow,
      -intervalMinLen s < z.G i j := by
  intro i hi j hj
  have h₁ := mem_broad.mp hi
  have h₂ : z.E j ≤ z.g := (mem_narrow.mp hj).2
  unfold G
  linarith

private def joined (z : Site s) : Prop :=
  z.broad ⊆ z.narrow ∨ z.flip.broad ⊆ z.flip.narrow

private lemma joined_flip (z : Site s) : z.flip.joined ↔ z.joined := by
  change (z.flip.broad ⊆ z.flip.narrow ∨ z.broad ⊆ z.narrow) ↔
    (z.broad ⊆ z.narrow ∨ z.flip.broad ⊆ z.flip.narrow)
  exact or_comm

private lemma joined_of_large_gap (z : Site s) (h : intervalMinLen s ≤ z.g) :
    z.joined := by
  left
  intro i hi
  have hi' := mem_broad.mp hi
  exact mem_narrow.mpr ⟨hi', hi'.le.trans h⟩

private lemma compat_joined (z : Site s) (h : z.joined) :
    ∀ i ∈ z.broad, ∀ j ∈ z.flip.broad,
      -intervalMinLen s < z.G i j := by
  intro i hi j hj
  rcases h with h | h
  · exact z.compat_left i (h hi) j hj
  · exact z.compat_right i hi j (h hj)

private lemma card_narrow (z : Site s) (h : ¬z.joined) :
    z.narrow.card < 2 ∨ z.flip.narrow.card < 2 := by
  have hn : ¬z.broad ⊆ z.narrow := fun h' => h (Or.inl h')
  have hlt : z.narrow.card < z.broad.card :=
    Finset.card_lt_card ⟨z.narrow_sub, hn⟩
  have hle : (z.broad ∪ z.flip.narrow).card ≤ 4 := by
    simpa using Finset.card_le_univ (z.broad ∪ z.flip.narrow)
  rw [Finset.card_union_of_disjoint z.broad_disjoint_narrow] at hle
  omega

private def wide (z : Site s) (I : Finset Row) : Prop :=
  ∀ i ∈ I, z.D i < intervalMinLen s

private def small (z : Site s) (I : Finset Row) : Prop :=
  ∀ i ∈ I, z.D i ≤ z.g

private lemma wide_iff (z : Site s) (I : Finset Row) :
    z.wide I ↔ I ⊆ z.broad := by
  constructor
  · intro h i hi
    exact mem_broad.mpr (h i hi)
  · intro h i hi
    exact mem_broad.mp (h hi)

private lemma narrow_iff (z : Site s) (I : Finset Row) :
    I ⊆ z.narrow ↔ z.wide I ∧ z.small I := by
  constructor
  · intro h
    exact ⟨fun i hi => (mem_narrow.mp (h hi)).1,
      fun i hi => (mem_narrow.mp (h hi)).2⟩
  · rintro ⟨hw, hs⟩ i hi
    exact mem_narrow.mpr ⟨hw i hi, hs i hi⟩

private def line (z : Site s) (I J : Finset Row) (t : Prop) : Prop :=
  z.small I ∧ (z.flip.small J ∨ 2 ≤ I.card ∨ ¬t ∨ z.joined)

private def fits (z : Site s) (I J : Finset Row) (t r : Prop) : Prop :=
  (z.g < 0 ∧ (I = ∅ ∨ J = ∅)) ∨
  (0 ≤ z.g ∧
    ((z.wide I ∧ z.flip.wide J ∧ (z.line I J t ∨ z.flip.line J I t)) ∨
      (r ∧ z.joined ∧ I.Nonempty ∧ J.Nonempty ∧
        ∀ i ∈ I, ∀ j ∈ J, -intervalMinLen s < z.G i j)))

private def cost (z : Site s) (t r : Prop) : ℕ :=
  if z.g < 0 then 2 else
  if z.joined then (if r then 3 else 1) else (if t then 1 else 2)

private lemma fits_both {z : Site s} {I J : Finset Row} {t r : Prop}
    (hc : 0 ≤ z.g) (hI : z.wide I) (hJ : z.flip.wide J)
    (h₁ : z.small I) (h₂ : z.flip.small J) : z.fits I J t r :=
  Or.inr ⟨hc, Or.inl ⟨hI, hJ, Or.inl ⟨h₁, Or.inl h₂⟩⟩⟩

private lemma fits_full {z : Site s} {I J : Finset Row} {t r : Prop}
    (hc : 0 ≤ z.g) (hI : z.wide I) (hJ : z.flip.wide J)
    (hf : ¬t ∨ z.joined) (hs : z.small I ∨ z.flip.small J) :
    z.fits I J t r := by
  refine Or.inr ⟨hc, Or.inl ⟨hI, hJ, ?_⟩⟩
  rcases hs with hs | hs
  · exact Or.inl ⟨hs, Or.inr (Or.inr hf)⟩
  · refine Or.inr ⟨hs, Or.inr (Or.inr ?_)⟩
    exact hf.imp_right z.joined_flip.mpr

private lemma fits_flip {z : Site s} {I J : Finset Row} {t r : Prop} :
    z.flip.fits J I t r ↔ z.fits I J t r := by
  have h : ∀ (z : Site s) (I J : Finset Row),
      z.fits I J t r → z.flip.fits J I t r := by
    intro z I J hz
    rcases hz with ⟨hg, h⟩ | ⟨hg, h⟩
    · exact Or.inl ⟨hg, h.symm⟩
    · right
      refine ⟨hg, ?_⟩
      rcases h with ⟨hI, hJ, hl⟩ | ⟨hr, hj, hI, hJ, hc⟩
      · exact Or.inl ⟨hJ, hI, hl.symm⟩
      · refine Or.inr ⟨hr, z.joined_flip.mpr hj, hJ, hI, ?_⟩
        intro j hj' i hi
        rw [G_flip]
        exact hc i hi j hj'
  exact ⟨h z.flip J I, h z I J⟩

private lemma fits_empty (z : Site s) (t r : Prop) : z.fits ∅ ∅ t r := by
  rcases lt_or_ge z.g 0 with hg | hg
  · exact Or.inl ⟨hg, Or.inl rfl⟩
  · apply fits_both hg <;> simp [wide, small]

private lemma cost_sum (z : Site s) (a : Bool) :
    z.cost (none = some a) (none = some (!a)) +
      z.cost (some false = some a) (some false = some (!a)) +
      z.cost (some true = some a) (some true = some (!a)) +
      (if 0 ≤ z.g then 1 else 0) ≤ 6 := by
  by_cases hg : z.g < 0
  · have h' := not_le.mpr hg
    simp [cost, hg, h']
  · have h' := le_of_not_gt hg
    by_cases hj : z.joined <;> cases a <;> simp [cost, hg, h', hj]

end Site

/-! ## Realizing the local lists by finite sets of directions -/

private def coversAt {d : ℕ} (L : Rows d) (b : Corner d)
    (W : Finset (Dir d)) (I J : Finset Row) : Prop :=
  ∃ w ∈ W, ServesIntervalReqs L b I J w

private lemma coversAt_mono {d : ℕ} {L : Rows d} {b : Corner d}
    {W : Finset (Dir d)} {I J I' J' : Finset Row}
    (h : coversAt L b W I J) (hI : I' ⊆ I) (hJ : J' ⊆ J) :
    coversAt L b W I' J' := by
  obtain ⟨w, hw, hs⟩ := h
  exact ⟨w, hw, serves_mono hs hI hJ⟩

private lemma crossing_pack {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (b : Corner d)
    (hc : 0 ≤ (atCorner L s b).g) :
    ∃ W : Finset (Dir d), W.card ≤ 3 ∧
      ∀ I J : Finset Row, I.Nonempty → J.Nonempty →
        (∀ i ∈ I, ∀ j ∈ J,
          -intervalMinLen s < (atCorner L s b).G i j) →
        coversAt L b W I J := by
  obtain ⟨W, hW, h⟩ := compat_general L s hNorm b hc
  refine ⟨W, hW, ?_⟩
  intro I J hI hJ hIJ
  apply h I J hI hJ
  intro i hi j hj
  have h' := hIJ i hi j hj
  change -intervalMinLen s <
    intervalGap L s (cornerVec b) -
      (intervalLowerSlack L i (cornerVec b) +
       intervalUpperSlack L s j (cornerVec b)) at h'
  rw [slack_identity] at h'
  linarith

private lemma local_cover {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s) (b : Corner d) (t r : Prop) :
    ∃ W : Finset (Dir d),
      W.card ≤ (atCorner L s b).cost t r ∧
      ∀ I J, (atCorner L s b).fits I J t r → coversAt L b W I J := by
  let z := atCorner L s b
  change ∃ W : Finset (Dir d), W.card ≤ z.cost t r ∧
    ∀ I J, z.fits I J t r → coversAt L b W I J
  by_cases hneg : z.g < 0
  · obtain ⟨W, hW, h⟩ := pure_directions L b
    refine ⟨W, by simpa [Site.cost, hneg] using hW, ?_⟩
    intro I J hf
    rcases hf with ⟨_, hp⟩ | ⟨hc, _⟩
    · exact h I J hp
    · exact (not_le.mpr hneg hc).elim
  have hc : 0 ≤ z.g := le_of_not_gt hneg
  have hm := minLen_pos hNorm.1
  obtain ⟨W, hW, hpack⟩ := crossing_pack L s hNorm b hc
  have hL : coversAt L b W z.narrow z.flip.broad :=
    hpack _ _ (z.narrow_nonempty hm hc) (z.flip.broad_nonempty hm) z.compat_left
  have hR : coversAt L b W z.broad z.flip.narrow :=
    hpack _ _ (z.broad_nonempty hm) (z.flip.narrow_nonempty hm hc) z.compat_right
  by_cases hj : z.joined
  · have hB : coversAt L b W z.broad z.flip.broad :=
      hpack _ _ (z.broad_nonempty hm) (z.flip.broad_nonempty hm) (z.compat_joined hj)
    by_cases hr : r
    · refine ⟨W, by simpa [Site.cost, hneg, hj, hr] using hW, ?_⟩
      intro I J hf
      rcases hf with ⟨hn, _⟩ | ⟨_, ⟨hI, hJ, _⟩ | ⟨_, _, hI, hJ, hIJ⟩⟩
      · exact (hneg hn).elim
      · exact coversAt_mono hB ((z.wide_iff I).mp hI) ((z.flip.wide_iff J).mp hJ)
      · exact hpack _ _ hI hJ hIJ
    · obtain ⟨w, _, hw⟩ := hB
      refine ⟨{w}, by simp [Site.cost, hneg, hj, hr], ?_⟩
      intro I J hf
      rcases hf with ⟨hn, _⟩ | ⟨_, ⟨hI, hJ, _⟩ | ⟨hr', _⟩⟩
      · exact (hneg hn).elim
      · exact ⟨w, by simp, serves_mono hw ((z.wide_iff I).mp hI)
          ((z.flip.wide_iff J).mp hJ)⟩
      · exact (hr hr').elim
  obtain ⟨u, _, hu⟩ := hL
  obtain ⟨v, _, hv⟩ := hR
  have hj' : ¬z.flip.joined := fun h => hj (z.joined_flip.mp h)
  have lines : ∀ I J, z.fits I J t r →
      z.wide I ∧ z.flip.wide J ∧ (z.line I J t ∨ z.flip.line J I t) := by
    intro I J hf
    rcases hf with ⟨hn, _⟩ | ⟨_, h | ⟨_, h, _⟩⟩
    · exact (hneg hn).elim
    · exact h
    · exact (hj h).elim
  by_cases ht : t
  · rcases z.card_narrow hj with hsmall | hsmall
    · refine ⟨{v}, by simp [Site.cost, hneg, hj, ht], ?_⟩
      intro I J hf
      obtain ⟨hI, hJ, hl⟩ := lines I J hf
      have hs : z.flip.small J := by
        rcases hl with ⟨hs, h | h | h | h⟩ | ⟨hs, _⟩
        · exact h
        · have hsub := (z.narrow_iff I).mpr ⟨hI, hs⟩
          have hle := Finset.card_le_card hsub
          omega
        · exact (h ht).elim
        · exact (hj h).elim
        · exact hs
      exact ⟨v, by simp, serves_mono hv ((z.wide_iff I).mp hI)
        ((z.flip.narrow_iff J).mpr ⟨hJ, hs⟩)⟩
    · refine ⟨{u}, by simp [Site.cost, hneg, hj, ht], ?_⟩
      intro I J hf
      obtain ⟨hI, hJ, hl⟩ := lines I J hf
      have hs : z.small I := by
        rcases hl with ⟨hs, _⟩ | ⟨hs, h | h | h | h⟩
        · exact hs
        · exact h
        · have hsub := (z.flip.narrow_iff J).mpr ⟨hJ, hs⟩
          have hle := Finset.card_le_card hsub
          omega
        · exact (h ht).elim
        · exact (hj' h).elim
      exact ⟨u, by simp, serves_mono hu ((z.narrow_iff I).mpr ⟨hI, hs⟩)
        ((z.flip.wide_iff J).mp hJ)⟩
  · refine ⟨{u, v}, ?_, ?_⟩
    · have hcard : ({u, v} : Finset (Dir d)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      simpa [Site.cost, hneg, hj, ht] using hcard
    · intro I J hf
      obtain ⟨hI, hJ, hl⟩ := lines I J hf
      rcases hl with ⟨hs, _⟩ | ⟨hs, _⟩
      · exact ⟨u, by simp, serves_mono hu ((z.narrow_iff I).mpr ⟨hI, hs⟩)
          ((z.flip.wide_iff J).mp hJ)⟩
      · exact ⟨v, by simp, serves_mono hv ((z.wide_iff I).mp hI)
          ((z.flip.narrow_iff J).mpr ⟨hJ, hs⟩)⟩

/-! ## Geometry of the requests -/

namespace Site

variable {s : Fin 4 → ℝ}

private def tied (z : Site s) (I J : Finset Row) : Prop :=
  (∀ i ∈ I, z.D i = 0) ∧ (∀ j ∈ J, z.E j = 0) ∧ 0 ≤ z.g

private def step (z y : Site s) : Prop :=
  ∀ i j, |z.G i j - y.G i j| < intervalMinLen s

private lemma step_symm {z y : Site s} (h : z.step y) : y.step z := by
  intro i j
  rw [abs_sub_comm]
  exact h i j

private lemma step_flip {z y : Site s} (h : z.step y) : z.flip.step y.flip := by
  intro i j
  rw [G_flip, G_flip]
  exact h j i

private lemma step_D {z y : Site s} (h : z.step y) (i j : Row) :
    |(z.D i - z.D j) - (y.D i - y.D j)| < intervalMinLen s := by
  have hh := h j i
  rw [G_lower, G_lower, sub_sub_sub_cancel_right] at hh
  exact hh

private lemma step_E {z y : Site s} (h : z.step y) (i j : Row) :
    |(z.E i - z.E j) - (y.E i - y.E j)| < intervalMinLen s :=
  step_D (step_flip h) i j

private lemma step_gap {z y : Site s} (h : z.step y) :
    z.g - y.g < intervalMinLen s := by
  obtain ⟨i, hi⟩ := z.dzero
  obtain ⟨j, hj⟩ := z.ezero
  have h₁ := (abs_lt.mp (h i j)).2
  have h₂ := y.G_le i j
  have h₃ : z.G i j = z.g := by simp [G, hi, hj]
  linarith

private lemma tied_flip {z : Site s} {I J : Finset Row} (h : z.tied I J) :
    z.flip.tied J I :=
  ⟨h.2.1, h.1, h.2.2⟩

private lemma tied_G {z : Site s} {I J : Finset Row} (h : z.tied I J)
    {i j : Row} (hi : i ∈ I) (hj : j ∈ J) :
    0 ≤ z.G i j := by
  simpa [G, h.1 i hi, h.2.1 j hj] using h.2.2

private lemma tied_disjoint {z : Site s} {I J : Finset Row}
    (hs : ∀ i, 0 < s i) (h : z.tied I J) : Disjoint I J := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hh := tied_G h hi hj
  rw [G_diag] at hh
  linarith [hs i]

private lemma wide_of_step {z y : Site s} {I : Finset Row}
    (h : z.step y) (hi : ∀ i ∈ I, z.D i = 0) : y.wide I := by
  intro i hI
  obtain ⟨k, hk⟩ := y.dzero
  have hh := (abs_lt.mp (step_D h i k)).1
  linarith [hi i hI, z.dnonneg k]

private lemma fits_tied {z : Site s} {I J : Finset Row}
    (hm : 0 < intervalMinLen s) (h : z.tied I J) (t r : Prop) :
    z.fits I J t r := by
  apply fits_both h.2.2
  · intro i hi
    rw [h.1 i hi]
    exact hm
  · intro j hj
    change z.E j < intervalMinLen s
    rw [h.2.1 j hj]
    exact hm
  · intro i hi
    rw [h.1 i hi]
    exact h.2.2
  · intro j hj
    change z.E j ≤ z.g
    rw [h.2.1 j hj]
    exact h.2.2

private lemma fits_pure_full {z : Site s} {I J : Finset Row} {t r : Prop}
    (hp : I = ∅ ∨ J = ∅) (hI : z.wide I) (hJ : z.flip.wide J)
    (ht : ¬t) : z.fits I J t r := by
  rcases lt_or_ge z.g 0 with hg | hg
  · exact Or.inl ⟨hg, hp⟩
  · apply fits_full hg hI hJ (Or.inl ht)
    rcases hp with rfl | rfl
    · left
      simp [small]
    · right
      simp [small]

private lemma fits_pure_tied {z : Site s} {I J : Finset Row}
    (hm : 0 < intervalMinLen s) (hp : I = ∅ ∨ J = ∅)
    (hI : ∀ i ∈ I, z.D i = 0) (hJ : ∀ j ∈ J, z.E j = 0)
    (t r : Prop) : z.fits I J t r := by
  rcases lt_or_ge z.g 0 with hg | hg
  · exact Or.inl ⟨hg, hp⟩
  · exact fits_tied hm ⟨hI, hJ, hg⟩ t r

private def missed (z : Site s) (I : Finset Row) : Prop :=
  ∃ i ∈ I, z.g < z.D i

private lemma missed_iff {z : Site s} {I : Finset Row} :
    z.missed I ↔ ¬z.small I := by
  simp [missed, small]

private lemma negative_of_missed {z : Site s} {i : Row} (h : z.g < z.D i)
    (j : Row) : z.G i j < 0 := by
  unfold G
  linarith [z.enonneg j]

private lemma negative_of_missed_upper {z : Site s} {j : Row}
    (h : z.g < z.E j) (i : Row) : z.G i j < 0 := by
  unfold G
  linarith [z.dnonneg i]

private lemma failed_full {z : Site s} {I J : Finset Row} {t r : Prop}
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hwI : z.wide I) (hwJ : z.flip.wide J)
    (ht : ¬t) (hf : ¬z.fits I J t r) :
    z.missed I ∧ z.flip.missed J := by
  rcases lt_or_ge z.g 0 with hg | hg
  · obtain ⟨i, hi⟩ := hI
    obtain ⟨j, hj⟩ := hJ
    exact ⟨⟨i, hi, hg.trans_le (z.dnonneg i)⟩,
      ⟨j, hj, hg.trans_le (z.enonneg j)⟩⟩
  · rw [missed_iff, missed_iff]
    exact ⟨fun h => hf (fits_full hg hwI hwJ (Or.inl ht) (Or.inl h)),
      fun h => hf (fits_full hg hwI hwJ (Or.inl ht) (Or.inr h))⟩

private lemma failed_either {z : Site s} {I J : Finset Row} {t r : Prop}
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hwI : z.wide I) (hwJ : z.flip.wide J)
    (hf : ¬z.fits I J t r) :
    z.missed I ∨ z.flip.missed J := by
  rcases lt_or_ge z.g 0 with hg | hg
  · obtain ⟨i, hi⟩ := hI
    exact Or.inl ⟨i, hi, hg.trans_le (z.dnonneg i)⟩
  · rw [missed_iff, missed_iff]
    by_contra h
    push_neg at h
    exact hf (fits_both hg hwI hwJ h.1 h.2)

private lemma edge_cover {q w v : Site s} {I J : Finset Row}
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hq : q.tied I J) (hw : q.step w) (hv : q.step v)
    (hseg : ∀ i j, w.G i j < 0 → v.G i j < 0 → q.G i j < 0)
    (tw rw tv rv : Prop) (ht : ¬tv) :
    w.fits I J tw rw ∨ v.fits I J tv rv := by
  by_contra h
  push_neg at h
  have fw := failed_either hI hJ (wide_of_step hw hq.1)
    (wide_of_step (step_flip hw) hq.2.1) h.1
  have fv := failed_full hI hJ (wide_of_step hv hq.1)
    (wide_of_step (step_flip hv) hq.2.1) ht h.2
  rcases fw with ⟨i, hi, hwi⟩ | ⟨j, hj, hwj⟩
  · obtain ⟨j, hj, hvj⟩ := fv.2
    exact (not_lt.mpr (tied_G hq hi hj))
      (hseg i j (negative_of_missed hwi j) (negative_of_missed_upper hvj i))
  · obtain ⟨i, hi, hvi⟩ := fv.1
    exact (not_lt.mpr (tied_G hq hi hj))
      (hseg i j (negative_of_missed_upper hwj i) (negative_of_missed hvi j))

private structure Triangle (q w v c : Site s) (a b : ℝ) : Prop where
  apos : 0 < a
  bpos : 0 < b
  sum_le : a + b ≤ 1
  eqn : ∀ i j, q.G i j =
    (1 - a - b) * w.G i j + b * v.G i j + a * c.G i j

private lemma Triangle.positive {q w v c : Site s} {a b : ℝ}
    (h : Triangle q w v c a b) {i j : Row}
    (hq : 0 ≤ q.G i j) (hw : w.G i j < 0) (hv : v.G i j < 0) :
    0 < c.G i j := by
  by_contra! hc
  have h₁ := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 1 - a - b by linarith [h.sum_le]) hw.le
  have h₂ := mul_neg_of_pos_of_neg h.bpos hv
  have h₃ := mul_nonpos_of_nonneg_of_nonpos h.apos.le hc
  linarith [h.eqn i j]

private lemma Triangle.flip {q w v c : Site s} {a b : ℝ}
    (h : Triangle q w v c a b) :
    Triangle q.flip w.flip v.flip c.flip a b := by
  refine ⟨h.apos, h.bpos, h.sum_le, ?_⟩
  intro i j
  simp only [G_flip]
  exact h.eqn j i

private lemma Triangle.lower_eqn {q w v c : Site s} {a b : ℝ}
    (h : Triangle q w v c a b) (i k : Row) :
    q.D i - q.D k =
      (1 - a - b) * (w.D i - w.D k) + b * (v.D i - v.D k) +
      a * (c.D i - c.D k) := by
  have he := h.eqn k i
  simp only [G_lower] at he
  linarith

private lemma Triangle.compatible {q w v c : Site s} {a b : ℝ}
    (h : Triangle q w v c a b) (hwc : w.step c)
    {i j : Row} (hq : 0 ≤ q.G i j) (hv : v.G i j < 0)
    (hm : 0 < intervalMinLen s) : -intervalMinLen s < c.G i j := by
  rcases lt_or_ge (w.G i j) 0 with hw | hw
  · exact (neg_neg_of_pos hm).trans (h.positive hq hw hv)
  · have hh := (abs_lt.mp (hwc i j)).2
    linarith

private lemma four_rows :
    ∀ a b c d : Row, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∀ x : Row, x = a ∨ x = b ∨ x = c ∨ x = d := by
  intro a b c d hab hac had hbc hbd hcd x
  have he : ({a, b, c, d} : Finset Row) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [hab, hac, had, hbc, hbd, hcd]
  have hx : x ∈ ({a, b, c, d} : Finset Row) := by
    rw [he]
    exact Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma positive_slacks {z : Site s} {i j : Row}
    (h : 0 < z.G i j) : 0 < z.g ∧ z.D i < z.g ∧ z.E j < z.g := by
  unfold G at h
  have hd := z.dnonneg i
  have he := z.enonneg j
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma lost_line {q w v c : Site s} {a b : ℝ} {I J : Finset Row}
    (hm : 0 < intervalMinLen s) (hs : ∀ i, 0 < s i)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hq : q.tied I J) (htri : Triangle q w v c a b)
    (hwc : w.step c)
    (hwI : w.wide I) (hwJ : w.flip.wide J)
    (hv : v.flip.missed J)
    (tw rw tc rc : Prop) (htc : ¬tc) (hr : tw → rc)
    (hf : ¬w.fits I J tw rw)
    (hsmall : w.flip.small J) :
    c.fits I J tc rc := by
  obtain ⟨j, hj⟩ := hJ
  have hwg : 0 ≤ w.g := (w.enonneg j).trans (hsmall j hj)
  have hmiss : w.missed I := by
    rw [missed_iff]
    intro h
    exact hf (fits_both hwg hwI hwJ h hsmall)
  obtain ⟨i, hi, hmi⟩ := hmiss
  have ht : tw := by
    by_contra hn
    exact hf (fits_full hwg hwI hwJ (Or.inl hn) (Or.inr hsmall))
  have hcard : J.card < 2 := by
    by_contra! h2
    exact hf (Or.inr ⟨hwg, Or.inl
      ⟨hwI, hwJ, Or.inr ⟨hsmall, Or.inr (Or.inl h2)⟩⟩⟩)
  have hsingle : ∀ k ∈ J, k = j := by
    intro k hk
    by_contra hne
    have hsub : ({k, j} : Finset Row) ⊆ J := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.card_le_card hsub
    have hh : ({k, j} : Finset Row).card = 2 := by simp [hne]
    omega
  obtain ⟨l, hl, hvl⟩ := hv
  have hvj : v.g < v.E j := by
    have he := hsingle l hl
    subst l
    exact hvl
  have hneg : ∀ k, v.G k j < 0 := negative_of_missed_upper hvj
  have hpos := htri.positive (tied_G hq hi hj)
    (negative_of_missed hmi j) (hneg i)
  obtain ⟨hcg, hdi, hej⟩ := positive_slacks hpos
  have hcompat : ∀ k ∈ I, ∀ l ∈ J, -intervalMinLen s < c.G k l := by
    intro k hk l hl
    rw [hsingle l hl]
    exact htri.compatible hwc (tied_G hq hk hj) (hneg k) hm
  by_cases hjoin : c.joined
  · exact Or.inr ⟨hcg.le, Or.inr ⟨hr ht, hjoin, hI, ⟨j, hj⟩, hcompat⟩⟩
  have hcg' : c.g < intervalMinLen s :=
    lt_of_not_ge fun h => hjoin (c.joined_of_large_gap h)
  have hcwJ : c.flip.wide J := by
    intro l hl
    rw [hsingle l hl]
    exact hej.trans hcg'
  have hcsJ : c.flip.small J := by
    intro l hl
    rw [hsingle l hl]
    exact hej.le
  have hcwI : c.wide I := by
    intro k hk
    by_contra! hklarge
    have hgk : c.G k j < 0 := by
      unfold G
      linarith [c.enonneg j]
    have hwk : 0 < w.G k j := by
      by_contra! hn
      have h₁ := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 1 - a - b by linarith [htri.sum_le]) hn
      have h₂ := mul_neg_of_pos_of_neg htri.bpos (hneg k)
      have h₃ := mul_neg_of_pos_of_neg htri.apos hgk
      linarith [htri.eqn k j, tied_G hq hk hj]
    have hki : k ≠ i := by
      intro he
      subst k
      linarith
    have hkj : k ≠ j := by
      intro he
      subst k
      rw [G_diag] at hwk
      linarith [hs j]
    have hij : i ≠ j := by
      intro he
      subst i
      rw [G_diag] at hpos
      linarith [hs j]
    have hwki : w.D k < w.D i := by
      unfold G at hwk
      linarith [w.enonneg j]
    have hwkj : w.D k < w.D j := by
      rw [G_lower] at hwk
      linarith [hs j]
    obtain ⟨u, hu⟩ := c.dzero
    have huk : u ≠ k := by
      intro he
      subst u
      linarith
    have hui : u ≠ i := by
      intro he
      subst u
      have hh := (abs_lt.mp (step_D hwc k i)).1
      linarith
    have huj : u ≠ j := by
      intro he
      subst u
      have hh := (abs_lt.mp (step_D hwc k j)).1
      linarith
    apply hjoin
    left
    intro x hx
    have hx' := mem_broad.mp hx
    apply mem_narrow.mpr
    refine ⟨hx', ?_⟩
    rcases four_rows k i j u hki hkj huk.symm hij hui.symm huj.symm x with
      he | he | he | he
    · subst x
      linarith
    · subst x
      exact hdi.le
    · subst x
      linarith [c.diag j, minLen_le s j]
    · subst x
      linarith
  exact fits_full hcg.le hcwI hcwJ (Or.inl htc) (Or.inr hcsJ)

private lemma far_small_or_two {w v c q : Site s} {a b : ℝ}
    {I J : Finset Row} (hq : q.tied I J)
    (htri : Triangle q w v c a b)
    (hw : w.missed I ∧ w.flip.missed J)
    (hv : v.missed I ∧ v.flip.missed J)
    (hdis : Disjoint I J) :
    0 < c.g ∧
      ((c.small I ∧ (c.flip.small J ∨ 2 ≤ I.card)) ∨
       (c.flip.small J ∧ (c.small I ∨ 2 ≤ J.card))) := by
  obtain ⟨⟨i, hi, hwi⟩, ⟨j, hj, hwj⟩⟩ := hw
  obtain ⟨⟨k, hk, hvk⟩, ⟨l, hl, hvl⟩⟩ := hv
  have h₁ := htri.positive (tied_G hq hi hl)
    (negative_of_missed hwi l) (negative_of_missed_upper hvl i)
  have h₂ := htri.positive (tied_G hq hk hj)
    (negative_of_missed_upper hwj k) (negative_of_missed hvk j)
  obtain ⟨hg, hdi, hel⟩ := positive_slacks h₁
  obtain ⟨_, hdk, hej⟩ := positive_slacks h₂
  have hne : ∀ x ∈ I, ∀ y ∈ J, x ≠ y := by
    intro x hx y hy he
    subst y
    exact Finset.disjoint_left.mp hdis hx hy
  have hsome : c.small I ∨ c.flip.small J := by
    by_contra h
    push_neg at h
    obtain ⟨x, hx, hdx⟩ := missed_iff.mpr h.1
    obtain ⟨y, hy, hey⟩ := missed_iff.mpr h.2
    change c.g < c.E y at hey
    have hxi : x ≠ i := by
      intro he
      subst x
      linarith
    have hyj : y ≠ j := by
      intro he
      subst y
      linarith
    have hall := four_rows x i y j hxi (hne x hx y hy) (hne x hx j hj)
      (hne i hi y hy) (hne i hi j hj) hyj
    have hki : k = i := by
      rcases hall k with he | he | he | he
      · subst k
        linarith
      · exact he
      · exact (hne k hk y hy he).elim
      · exact (hne k hk j hj he).elim
    have hlj : l = j := by
      rcases hall l with he | he | he | he
      · exact (hne x hx l hl he.symm).elim
      · exact (hne i hi l hl he.symm).elim
      · subst l
        linarith
      · exact he
    subst k
    subst l
    have h₃ := htri.positive (tied_G hq hx hj)
      (negative_of_missed_upper hwj x) (negative_of_missed_upper hvl x)
    linarith [(positive_slacks h₃).2.1]
  have hcard : ∀ (S : Finset Row) (x y : Row), x ∈ S → y ∈ S → x ≠ y →
      2 ≤ S.card := by
    intro S x y hx hy hxy
    have hsub : ({x, y} : Finset Row) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    simpa [hxy] using Finset.card_le_card hsub
  refine ⟨hg, ?_⟩
  rcases hsome with hI | hJ
  · left
    refine ⟨hI, ?_⟩
    by_cases h2 : 2 ≤ I.card
    · exact Or.inr h2
    · have hik : i = k := by
        by_contra hn
        exact h2 (hcard I i k hi hk hn)
      subst k
      left
      intro y hy
      have hh := htri.positive (tied_G hq hi hy)
        (negative_of_missed hwi y) (negative_of_missed hvk y)
      exact (positive_slacks hh).2.2.le
  · right
    refine ⟨hJ, ?_⟩
    by_cases h2 : 2 ≤ J.card
    · exact Or.inr h2
    · have hjl : j = l := by
        by_contra hn
        exact h2 (hcard J j l hj hl hn)
      subst l
      left
      intro x hx
      have hh := htri.positive (tied_G hq hx hj)
        (negative_of_missed_upper hwj x) (negative_of_missed_upper hvl x)
      exact (positive_slacks hh).2.1.le

private lemma far_fits {w v c q : Site s} {a b : ℝ}
    {I J : Finset Row} (hq : q.tied I J)
    (htri : Triangle q w v c a b)
    (hw : w.missed I ∧ w.flip.missed J)
    (hv : v.missed I ∧ v.flip.missed J)
    (hdis : Disjoint I J)
    (hcI : c.wide I) (hcJ : c.flip.wide J) (t r : Prop) :
    c.fits I J t r := by
  obtain ⟨hg, h⟩ := far_small_or_two hq htri hw hv hdis
  refine Or.inr ⟨hg.le, Or.inl ⟨hcI, hcJ, ?_⟩⟩
  rcases h with ⟨hI, hJ | h2⟩ | ⟨hJ, hI | h2⟩
  · exact Or.inl ⟨hI, Or.inl hJ⟩
  · exact Or.inl ⟨hI, Or.inr (Or.inl h2)⟩
  · exact Or.inr ⟨hJ, Or.inl hI⟩
  · exact Or.inr ⟨hJ, Or.inr (Or.inl h2)⟩

private structure Square (q w v c e : Site s) (a b : ℝ) : Prop where
  first : Triangle q w v c a b
  second : Triangle q v w e a (1 - b)
  near_w : q.step w
  near_v : q.step v
  wv : w.step v
  wc : w.step c
  ve : v.step e
  ce : c.step e
  parallel : ∀ i j, c.G i j - w.G i j = e.G i j - v.G i j

private lemma Square.flip {q w v c e : Site s} {a b : ℝ}
    (h : Square q w v c e a b) :
    Square q.flip w.flip v.flip c.flip e.flip a b := by
  refine ⟨h.first.flip, h.second.flip, step_flip h.near_w, step_flip h.near_v,
    step_flip h.wv, step_flip h.wc, step_flip h.ve, step_flip h.ce, ?_⟩
  intro i j
  simp only [G_flip]
  exact h.parallel j i

private lemma Square.turn {q w v c e : Site s} {a b : ℝ}
    (h : Square q w v c e a b) : Square q v w e c a (1 - b) := by
  refine ⟨h.second, ?_, h.near_v, h.near_w, step_symm h.wv, h.ve, h.wc,
    step_symm h.ce, fun i j => (h.parallel i j).symm⟩
  rw [show 1 - (1 - b) = b by ring]
  exact h.first

private lemma far_wide_of_open {q w v c : Site s} {a b : ℝ}
    {I J : Finset Row} (hq : q.tied I J)
    (htri : Triangle q w v c a b) (hwc : w.step c)
    (hw : w.g < 0) (hv : v.missed I ∧ v.flip.missed J) :
    c.wide I ∧ c.flip.wide J := by
  have hcg : c.g < intervalMinLen s := by
    linarith [step_gap (step_symm hwc)]
  obtain ⟨⟨k, hk, hvk⟩, ⟨l, hl, hvl⟩⟩ := hv
  constructor
  · intro i hi
    have hp := htri.positive (tied_G hq hi hl)
      ((w.G_le i l).trans_lt hw) (negative_of_missed_upper hvl i)
    exact (positive_slacks hp).2.1.trans hcg
  · intro j hj
    have hp := htri.positive (tied_G hq hk hj)
      ((w.G_le k j).trans_lt hw) (negative_of_missed hvk j)
    exact (positive_slacks hp).2.2.trans hcg

private lemma near_order {q w : Site s} {I J : Finset Row}
    (hq : q.tied I J) (hw : q.step w)
    {i j : Row} (hi : i ∈ I) (hj : j ∈ J) :
    w.D i < w.D j ∧ w.E j < w.E i := by
  have hg : -intervalMinLen s < w.G i j := by
    linarith [(abs_lt.mp (hw i j)).2, tied_G hq hi hj]
  have hd := w.G_lower i j
  have he := w.G_upper i j
  exact ⟨by linarith [minLen_le s j], by linarith [minLen_le s i]⟩

private lemma large_far_pair {q w v c e : Site s} {a b : ℝ}
    {I J : Finset Row}
    (hm : 0 < intervalMinLen s) (hs : ∀ i, 0 < s i)
    (hcard : 3 ≤ I.card + J.card)
    (hq : q.tied I J) (hrect : Square q w v c e a b)
    (hwg : 0 ≤ w.g) (hvg : 0 ≤ v.g)
    (hw : w.missed I ∧ w.flip.missed J)
    (hv : v.missed I ∧ v.flip.missed J)
    (hbad : ¬c.wide I) :
    ∃ k ∈ I, ∃ r ∈ I, k ≠ r ∧
      (∀ i ∈ I, i = k ∨ i = r) ∧
      w.g < w.D k ∧ intervalMinLen s ≤ c.D k - c.D r := by
  unfold wide at hbad
  push_neg at hbad
  obtain ⟨k, hk, hck⟩ := hbad
  obtain ⟨r, hr⟩ := c.dzero
  have hkr : k ≠ r := by
    intro h
    subst k
    linarith
  have hwkr : w.D r < w.D k := by
    linarith [(abs_lt.mp (step_D hrect.wc k r)).1]
  have hrJ : r ∉ J := by
    intro h
    exact (not_lt.mpr hwkr.le) (near_order hq hrect.near_w hk h).1
  obtain ⟨j, hj, hwj⟩ := hw.2
  change w.g < w.E j at hwj
  obtain ⟨m, hme⟩ := w.ezero
  have hmI : m ∉ I := by
    intro h
    linarith [(near_order hq hrect.near_w h hj).2]
  have hmj : m ≠ j := by
    intro h
    subst m
    linarith
  have hmr : m ≠ r := by
    intro h
    subst m
    have hwk := wide_of_step hrect.near_w hq.1 k hk
    linarith [w.diag r, minLen_le s r]
  have hdis := tied_disjoint hs hq
  have hkJ : k ∉ J := fun h => Finset.disjoint_left.mp hdis hk h
  have hjI : j ∉ I := fun h => Finset.disjoint_left.mp hdis h hj
  have hall := four_rows k r j m hkr
    (fun h => hkJ (h.symm ▸ hj)) (fun h => hmI (h ▸ hk))
    (fun h => hrJ (h.symm ▸ hj)) hmr.symm hmj.symm
  have hI : ∀ i ∈ I, i = k ∨ i = r := by
    intro i hi
    rcases hall i with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hjI (h ▸ hi)).elim
    · exact (hmI (h ▸ hi)).elim
  have hmiss : w.g < w.D k := by
    obtain ⟨i, hi, hwi⟩ := hw.1
    rcases hI i hi with h | h
    · rwa [← h]
    · rw [h] at hwi
      exact hwi.trans hwkr
  have hrI : r ∈ I := by
    by_contra hn
    have hsingle : ∀ i ∈ I, i = k := by
      intro i hi
      exact (hI i hi).resolve_right (fun h => hn (h ▸ hi))
    have hmJ : m ∈ J := by
      by_contra hn'
      have hsubI : I ⊆ {k} := by
        intro i hi
        exact Finset.mem_singleton.mpr (hsingle i hi)
      have hsubJ : J ⊆ {j} := by
        intro i hi
        apply Finset.mem_singleton.mpr
        rcases hall i with h | h | h | h
        · exact (hkJ (h ▸ hi)).elim
        · exact (hrJ (h ▸ hi)).elim
        · exact h
        · exact (hn' (h ▸ hi)).elim
      have h₁ := Finset.card_le_card hsubI
      have h₂ := Finset.card_le_card hsubJ
      simp only [Finset.card_singleton] at h₁ h₂
      omega
    have hvk : v.g < v.D k := by
      obtain ⟨i, hi, hvi⟩ := hv.1
      rwa [← hsingle i hi]
    have hvkr : v.D r < v.D k := by
      obtain ⟨u, hu⟩ := v.dzero
      rcases hall u with h | h | h | h
      · subst u
        linarith
      · subst u
        linarith
      · subst u
        linarith [(near_order hq hrect.near_v hk hj).1]
      · subst u
        linarith [(near_order hq hrect.near_v hk hmJ).1]
    have h₁ := mul_nonneg
      (show 0 ≤ 1 - a - b by linarith [hrect.first.sum_le])
      (sub_nonneg.mpr hwkr.le)
    have h₂ := mul_pos hrect.first.bpos (sub_pos.mpr hvkr)
    have h₃ := mul_pos hrect.first.apos
      (show 0 < c.D k - c.D r by linarith)
    have he := hrect.first.lower_eqn k r
    linarith [hq.1 k hk, q.dnonneg r]
  exact ⟨k, hk, r, hrI, hkr, hI, hmiss, by linarith⟩

private lemma far_same_impossible {q w v c e : Site s} {a b : ℝ}
    {I J : Finset Row} {k r : Row}
    (hm : 0 < intervalMinLen s)
    (hq : q.tied I J) (h : Square q w v c e a b)
    (hk : k ∈ I) (hr : r ∈ I)
    (hc : intervalMinLen s ≤ c.D k - c.D r)
    (he : intervalMinLen s ≤ e.D k - e.D r) : False := by
  have hq' : q.G r k = -s k := by
    rw [G_lower, hq.1 k hk, hq.1 r hr]
    ring
  have hc' : intervalMinLen s ≤ s k + c.G r k := by
    rw [G_lower]
    linarith
  have he' : intervalMinLen s ≤ s k + e.G r k := by
    rw [G_lower]
    linarith
  have hb := h.first.bpos
  have hb' := h.second.bpos
  have ha := h.first.apos
  have ha' : 0 < 1 - a := by linarith [h.first.sum_le]
  have hmix :
      (1 - b) * (s k + c.G r k) + b * (s k + e.G r k) =
        (1 - a) * (c.G r k - w.G r k) := by
    have hqeq := h.first.eqn r k
    rw [hq'] at hqeq
    linear_combination -hqeq - b * h.parallel r k
  have hl := mul_le_mul_of_nonneg_left hc' hb'.le
  have hu := mul_le_mul_of_nonneg_left he' hb.le
  have hstep : c.G r k - w.G r k < intervalMinLen s := by
    linarith [(abs_lt.mp (h.wc r k)).1]
  have hlt := mul_lt_mul_of_pos_left hstep ha'
  have hp := mul_pos ha hm
  apply lt_irrefl (0 : ℝ)
  linear_combination hl + hu + hmix + hlt + hp

private lemma far_growth {q w v c : Site s} {a b : ℝ}
    {I J : Finset Row} {k r : Row}
    (hq : q.tied I J) (h : Triangle q w v c a b)
    (hwv : w.step v) (hk : k ∈ I) (hr : r ∈ I)
    (hc : intervalMinLen s ≤ c.D k - c.D r) :
    (1 - b) * intervalMinLen s < (1 - a) * (c.G r k - w.G r k) := by
  have he := h.lower_eqn k r
  rw [hq.1 k hk, hq.1 r hr] at he
  have hb := h.bpos
  have hv := (abs_lt.mp (step_D hwv k r)).2
  rw [G_lower, G_lower]
  linear_combination hc + b * hv - he

private lemma far_opposite_impossible {q w v c e : Site s} {a b : ℝ}
    {I J : Finset Row} {k r j l : Row}
    (hm : 0 < intervalMinLen s)
    (hq : q.tied I J) (h : Square q w v c e a b)
    (hk : k ∈ I) (hr : r ∈ I) (hj : j ∈ J) (hl : l ∈ J)
    (hwk : w.g < w.D k) (hvj : v.g < v.E j)
    (hc : intervalMinLen s ≤ c.D k - c.D r)
    (he : intervalMinLen s ≤ e.E j - e.E l) : False := by
  have h₁ := far_growth hq h.first h.wv hk hr hc
  have h₂ := far_growth (tied_flip hq) h.second.flip
    (step_flip (step_symm h.wv)) hj hl he
  rw [G_flip, G_flip] at h₂
  have hneg := negative_of_missed hwk j
  have hpos := h.first.positive (tied_G hq hk hj) hneg
    (negative_of_missed_upper hvj k)
  have hsplit :
      c.G r k - w.G r k + (e.G j l - v.G j l) +
        (c.G k j - w.G k j) = c.G r l - w.G r l := by
    rw [← h.parallel j l]
    simp only [G_lower]
    ring
  have hstep : c.G r l - w.G r l < intervalMinLen s := by
    linarith [(abs_lt.mp (h.wc r l)).1]
  have hsum : c.G r k - w.G r k + (e.G j l - v.G j l) <
      intervalMinLen s := by linarith
  have ha := h.first.apos
  have ha' : 0 < 1 - a := by linarith [h.first.sum_le, h.first.bpos]
  have h₃ := mul_lt_mul_of_pos_left hsum ha'
  have h₄ := mul_pos ha hm
  apply lt_irrefl (0 : ℝ)
  linear_combination h₁ + h₂ + h₃ + h₄

private lemma far_lower_failure {q w v c e : Site s} {a b : ℝ}
    {I J : Finset Row}
    (hm : 0 < intervalMinLen s) (hs : ∀ i, 0 < s i)
    (hcard : 3 ≤ I.card + J.card)
    (hq : q.tied I J) (hrect : Square q w v c e a b)
    (hwg : 0 ≤ w.g) (hvg : 0 ≤ v.g)
    (hw : w.missed I ∧ w.flip.missed J)
    (hv : v.missed I ∧ v.flip.missed J)
    (hc : ¬c.wide I) : e.wide I ∧ e.flip.wide J := by
  obtain ⟨k, hk, r, hr, hkr, hall, hwk, hck⟩ :=
    large_far_pair hm hs hcard hq hrect hwg hvg hw hv hc
  constructor
  · by_contra he
    obtain ⟨u, hu, t, ht, hut, _, _, heu⟩ :=
      large_far_pair hm hs hcard hq hrect.turn hvg hwg hv hw he
    rcases hall u hu with h | h <;> rcases hall t ht with h' | h'
    · exact hut (h.trans h'.symm)
    · subst u
      subst t
      exact far_same_impossible hm hq hrect hk hr hck heu
    · subst u
      subst t
      linarith [(abs_lt.mp (step_D hrect.ce k r)).2]
    · exact hut (h.trans h'.symm)
  · by_contra he
    obtain ⟨j, hj, l, hl, _, _, hvj, hej⟩ :=
      large_far_pair hm hs (show 3 ≤ J.card + I.card by omega)
        (tied_flip hq) hrect.turn.flip hvg hwg
        ⟨hv.2, hv.1⟩ ⟨hw.2, hw.1⟩ he
    exact far_opposite_impossible hm hq hrect hk hr hj hl hwk hvj hck hej

private lemma far_wide_crossed {q w v c e : Site s} {a b : ℝ}
    {I J : Finset Row}
    (hm : 0 < intervalMinLen s) (hs : ∀ i, 0 < s i)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hcard : 3 ≤ I.card + J.card)
    (hq : q.tied I J) (hrect : Square q w v c e a b)
    (hwg : 0 ≤ w.g) (hvg : 0 ≤ v.g)
    (hw : w.missed I ∧ w.flip.missed J)
    (hv : v.missed I ∧ v.flip.missed J) :
    (c.wide I ∧ c.flip.wide J) ∨ (e.wide I ∧ e.flip.wide J) := by
  by_cases hc : c.wide I
  · by_cases hc' : c.flip.wide J
    · exact Or.inl ⟨hc, hc'⟩
    · have h := far_lower_failure hm hs
        (show 3 ≤ J.card + I.card by omega) (tied_flip hq) hrect.flip
        hwg hvg ⟨hw.2, hw.1⟩ ⟨hv.2, hv.1⟩ hc'
      exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inr (far_lower_failure hm hs hcard hq hrect hwg hvg hw hv hc)

private lemma square_cover {q w v c e : Site s} {a b : ℝ}
    {I J : Finset Row}
    (hm : 0 < intervalMinLen s) (hs : ∀ i, 0 < s i)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (hcard : 3 ≤ I.card + J.card)
    (hq : q.tied I J) (hrect : Square q w v c e a b)
    (tw rw tv rv tc rc te re : Prop)
    (htv : ¬tv) (htc : ¬tc) (hr : tw → rc) :
    w.fits I J tw rw ∨ v.fits I J tv rv ∨
      c.fits I J tc rc ∨ e.fits I J te re := by
  by_cases hfw : w.fits I J tw rw
  · exact Or.inl hfw
  by_cases hfv : v.fits I J tv rv
  · exact Or.inr (Or.inl hfv)
  have hwI := wide_of_step hrect.near_w hq.1
  have hwJ := wide_of_step (step_flip hrect.near_w) hq.2.1
  have hvI := wide_of_step hrect.near_v hq.1
  have hvJ := wide_of_step (step_flip hrect.near_v) hq.2.1
  have hv := failed_full hI hJ hvI hvJ htv hfv
  right
  right
  by_cases hsw : w.flip.small J
  · exact Or.inl (lost_line hm hs hI hJ hq hrect.first hrect.wc
      hwI hwJ hv.2 tw rw tc rc htc hr hfw hsw)
  by_cases hsw' : w.small I
  · have hn : ¬w.flip.fits J I tw rw := fun h => hfw (fits_flip.mp h)
    have hh := lost_line hm hs hJ hI (tied_flip hq) hrect.first.flip
      (step_flip hrect.wc) hwJ hwI hv.1 tw rw tc rc htc hr hn hsw'
    exact Or.inl (fits_flip.mp hh)
  have hw : w.missed I ∧ w.flip.missed J :=
    ⟨missed_iff.mpr hsw', missed_iff.mpr hsw⟩
  have hd := tied_disjoint hs hq
  have hwide : (c.wide I ∧ c.flip.wide J) ∨ (e.wide I ∧ e.flip.wide J) := by
    rcases lt_or_ge w.g 0 with hg | hg
    · exact Or.inl (far_wide_of_open hq hrect.first hrect.wc hg hv)
    rcases lt_or_ge v.g 0 with hg' | hg'
    · exact Or.inr (far_wide_of_open hq hrect.second hrect.ve hg' hw)
    exact far_wide_crossed hm hs hI hJ hcard hq hrect hg hg' hw hv
  rcases hwide with ⟨hcI, hcJ⟩ | ⟨heI, heJ⟩
  · exact Or.inl (far_fits hq hrect.first hw hv hd hcI hcJ tc rc)
  · exact Or.inr (far_fits hq hrect.second hv hw hd heI heJ te re)

end Site

/-! ## Rounding the free coordinates of a face -/

private lemma slope_difference {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (i k : Row) (j : Fin d) :
    |intervalSlope L i j - intervalSlope L k j| < intervalMinLen s := by
  have hup (r : Row) :
      intervalSlope L r j ≤
        Finset.univ.sup' (show (Finset.univ : Finset Row).Nonempty from
          ⟨0, Finset.mem_univ _⟩) (fun l => intervalSlope L l j) :=
    Finset.le_sup' (fun l => intervalSlope L l j) (Finset.mem_univ r)
  have hlo (r : Row) :
      Finset.univ.inf' (show (Finset.univ : Finset Row).Nonempty from
        ⟨0, Finset.mem_univ _⟩) (fun l => intervalSlope L l j) ≤
        intervalSlope L r j :=
    Finset.inf'_le (fun l => intervalSlope L l j) (Finset.mem_univ r)
  have h := hStrict j
  unfold intervalSpread at h
  exact abs_lt.mpr ⟨by linarith [hup k, hlo i], by linarith [hup i, hlo k]⟩

private lemma affine_difference {d : ℕ} (f : Base d →ᵃ[ℝ] ℝ) (x y : Base d) :
    f x - f y = f.linear (x - y) := by
  have h : f ((x - y) + y) = f.linear (x - y) + f y := by
    simpa [vadd_eq_add] using f.map_vadd y (x - y)
  rw [sub_add_cancel] at h
  linarith

private lemma site_G {d : ℕ} (L : Rows d) (s : Row → ℝ) (x : Base d)
    (i j : Row) :
    (site L s x).G i j = L i x - (L j x + s j) :=
  slack_identity L s i j x

private lemma step_of_single {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (x y : Base d) (j : Fin d) (t : ℝ) (ht : |t| ≤ 1)
    (he : x - y = t • Pi.single j (1 : ℝ)) :
    (site L s x).step (site L s y) := by
  intro i k
  have h₁ := affine_difference (L i) x y
  have h₂ := affine_difference (L k) x y
  rw [he, map_smul, smul_eq_mul] at h₁ h₂
  rw [site_G, site_G]
  have heq :
      L i x - (L k x + s k) - (L i y - (L k y + s k)) =
        t * (intervalSlope L i j - intervalSlope L k j) := by
    unfold intervalSlope
    linarith
  rw [heq, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans_lt
    (slope_difference L s hStrict i k j)

private lemma step_of_edge {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (u v : Corner d) (j : Fin d) (he : ∀ k, k ≠ j → u k = v k) :
    (atCorner L s u).step (atCorner L s v) := by
  apply step_of_single L s hStrict (cornerVec u) (cornerVec v) j
    (cornerVec u j - cornerVec v j)
  · cases h₁ : u j <;> cases h₂ : v j <;>
      norm_num [cornerVec, h₁, h₂]
  · ext k
    by_cases hk : k = j
    · subst k
      simp
    · simp [Pi.single_apply, hk, cornerVec, he k hk]

private lemma G_affine {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (x w v c : Base d) (a b : ℝ)
    (he : x = (a • (c - w) + b • (v - w)) + w) (i j : Row) :
    (site L s x).G i j =
      (1 - a - b) * (site L s w).G i j +
        b * (site L s v).G i j + a * (site L s c).G i j := by
  have ha (k : Row) :
      L k x - L k w = a * (L k c - L k w) + b * (L k v - L k w) := by
    rw [affine_difference, affine_difference (L k) c w,
      affine_difference (L k) v w]
    rw [he, add_sub_cancel_right, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
  simp only [site_G]
  linarith [ha i, ha j]

private lemma step_of_triangle {s : Row → ℝ}
    {q w v c : Site s} {a b : ℝ}
    (h : Site.Triangle q w v c a b)
    (h₁ : w.step v) (h₂ : w.step c) :
    q.step w := by
  intro i j
  have hv := abs_lt.mp (h₁ i j)
  have hc := abs_lt.mp (h₂ i j)
  have hm : 0 < intervalMinLen s :=
    (abs_nonneg _).trans_lt (h₁ i j)
  have hsum := mul_le_mul_of_nonneg_right h.sum_le hm.le
  have h₁' := mul_lt_mul_of_pos_left hv.1 h.bpos
  have h₂' := mul_lt_mul_of_pos_left hv.2 h.bpos
  have h₃' := mul_lt_mul_of_pos_left hc.1 h.apos
  have h₄' := mul_lt_mul_of_pos_left hc.2 h.apos
  rw [h.eqn]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private def nearest {d : ℕ} (x : Base d) : Corner d :=
  fun j => decide (1 / 2 < x j)

private def turnBit {d : ℕ} (b : Corner d) (j : Fin d) : Corner d :=
  fun k => if k = j then !(b k) else b k

private def distanceBit {d : ℕ} (x : Base d) (j : Fin d) : ℝ :=
  |x j - cornerVec (nearest x) j|

private lemma nearest_respects {d : ℕ} (x : Base d) : respects x (nearest x) := by
  intro j
  constructor
  · intro h
    norm_num [nearest, h]
  · intro h
    norm_num [nearest, h]

private lemma turn_respects {d : ℕ} {x : Base d} {b : Corner d}
    (hb : respects x b) {j : Fin d} (hj : j ∈ freeSet x) :
    respects x (turnBit b j) := by
  intro k
  by_cases hk : k = j
  · subst k
    obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨fun h => (ne_of_gt h₁ h).elim, fun h => (ne_of_lt h₂ h).elim⟩
  · simpa [turnBit, hk] using hb k

private lemma turn_parity {d : ℕ} (b : Corner d) (j : Fin d) :
    parity (turnBit b j) = !(parity b) := by
  let f : Corner d → Fin d → ℕ := fun v k => if v k then 1 else 0
  have he : ∑ k ∈ Finset.univ.erase j, f (turnBit b j) k =
      ∑ k ∈ Finset.univ.erase j, f b k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hne := (Finset.mem_erase.mp hk).1
    simp [f, turnBit, hne]
  have h₁ := Finset.add_sum_erase Finset.univ (f b) (Finset.mem_univ j)
  have h₂ := Finset.add_sum_erase Finset.univ (f (turnBit b j)) (Finset.mem_univ j)
  rw [he] at h₂
  change decide ((∑ k, f (turnBit b j) k) % 2 = 0) =
    !(decide ((∑ k, f b k) % 2 = 0))
  rw [← h₁, ← h₂]
  cases hb : b j <;> simp only [f, turnBit, hb, ↓reduceIte, Bool.not_false,
    Bool.not_true, Bool.false_eq_true] <;>
    apply Bool.eq_iff_iff.mpr <;> simp <;> omega

private lemma distanceBit_bounds {d : ℕ} {x : Base d} {j : Fin d}
    (hj : j ∈ freeSet x) : 0 < distanceBit x j ∧ distanceBit x j ≤ 1 / 2 := by
  obtain ⟨h₁, h₂⟩ := (Finset.mem_filter.mp hj).2
  by_cases h : 1 / 2 < x j
  · simp only [distanceBit, cornerVec, nearest, decide_eq_true h, ↓reduceIte]
    rw [abs_of_neg (by linarith : x j - 1 < 0)]
    constructor <;> linarith
  · simp only [distanceBit, cornerVec, nearest, decide_eq_false h,
      Bool.false_eq_true, ↓reduceIte, sub_zero, abs_of_pos h₁]
    exact ⟨h₁, le_of_not_gt h⟩

private lemma nearest_fixed {d : ℕ} {x : Base d} (hx : x ∈ unitCube d)
    {j : Fin d} (hj : j ∉ freeSet x) :
    x j = cornerVec (nearest x) j := by
  have hh : ¬(0 < x j ∧ x j < 1) := by
    simpa [freeSet] using hj
  obtain ⟨h₁, h₂⟩ := hx j
  by_cases he : x j = 0
  · norm_num [cornerVec, nearest, he]
  have he' : x j = 1 := by
    by_contra hn
    exact hh ⟨lt_of_le_of_ne h₁ (Ne.symm he), lt_of_le_of_ne h₂ hn⟩
  norm_num [cornerVec, nearest, he']

private lemma nearest_interpolate {d : ℕ} (x : Base d) (j : Fin d) :
    x j = distanceBit x j *
      (cornerVec (turnBit (nearest x) j) j - cornerVec (nearest x) j) +
      cornerVec (nearest x) j ∨ x j < 0 ∨ 1 < x j := by
  by_cases h₁ : x j < 0
  · exact Or.inr (Or.inl h₁)
  by_cases h₂ : 1 < x j
  · exact Or.inr (Or.inr h₂)
  left
  by_cases h : 1 / 2 < x j
  · simp only [distanceBit, cornerVec, turnBit, nearest, decide_eq_true h,
      ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [abs_of_nonpos (by linarith : x j - 1 ≤ 0)]
    ring
  · simp only [distanceBit, cornerVec, turnBit, nearest, decide_eq_false h,
      ↓reduceIte, Bool.false_eq_true, Bool.not_false, sub_zero]
    rw [abs_of_nonneg (le_of_not_gt h₁)]
    ring

private lemma interpolate_in_cube {d : ℕ} {x : Base d} (hx : x ∈ unitCube d)
    (j : Fin d) :
    x j = distanceBit x j *
      (cornerVec (turnBit (nearest x) j) j - cornerVec (nearest x) j) +
      cornerVec (nearest x) j := by
  rcases nearest_interpolate x j with h | h | h
  · exact h
  · exact (not_lt.mpr (hx j).1 h).elim
  · exact (not_lt.mpr (hx j).2 h).elim

private lemma edge_position {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (x : Base d) (hx : x ∈ unitCube d) (j : Fin d)
    (hf : freeSet x = {j}) :
    ∃ w v : Corner d, respects x w ∧ respects x v ∧
      parity v = !(parity w) ∧
      (site L s x).step (atCorner L s w) ∧
      (site L s x).step (atCorner L s v) ∧
      ∀ i k, (atCorner L s w).G i k < 0 →
        (atCorner L s v).G i k < 0 → (site L s x).G i k < 0 := by
  let w := nearest x
  let v := turnBit w j
  let b := distanceBit x j
  have hj : j ∈ freeSet x := by simp [hf]
  obtain ⟨hb, hb'⟩ := distanceBit_bounds hj
  have hb₁ : b < 1 := by
    dsimp [b]
    linarith
  have hpos : 0 < b := hb
  have hstep : (atCorner L s w).step (atCorner L s v) := by
    apply step_of_edge L s hStrict w v j
    intro k hk
    simp [v, turnBit, hk]
  have he : x = ((0 : ℝ) • (cornerVec w - cornerVec w) +
      b • (cornerVec v - cornerVec w)) + cornerVec w := by
    ext k
    by_cases hk : k = j
    · subst k
      simpa [b, v, w] using interpolate_in_cube hx j
    · have hn : k ∉ freeSet x := by simp [hf, hk]
      simpa [w, v, turnBit, cornerVec, hk] using nearest_fixed hx hn
  have hG (i k : Row) : (site L s x).G i k =
      (1 - b) * (atCorner L s w).G i k + b * (atCorner L s v).G i k := by
    simpa [atCorner] using G_affine L s x (cornerVec w) (cornerVec v)
      (cornerVec w) 0 b he i k
  refine ⟨w, v, nearest_respects x, turn_respects (nearest_respects x) hj,
    turn_parity w j, ?_, ?_, ?_⟩
  · intro i k
    rw [hG]
    have hh := abs_lt.mp (hstep i k)
    have hm : 0 < intervalMinLen s := (abs_nonneg _).trans_lt (hstep i k)
    have hl := mul_lt_mul_of_pos_left hh.1 hpos
    have hu := mul_lt_mul_of_pos_left hh.2 hpos
    have hm' := mul_lt_mul_of_pos_right hb₁ hm
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro i k
    rw [hG]
    have hh := abs_lt.mp (hstep i k)
    have hm : 0 < intervalMinLen s := (abs_nonneg _).trans_lt (hstep i k)
    have hl := mul_lt_mul_of_pos_left hh.1 (sub_pos.mpr hb₁)
    have hu := mul_lt_mul_of_pos_left hh.2 (sub_pos.mpr hb₁)
    have hm' := mul_lt_mul_of_pos_right (show 1 - b < 1 by linarith) hm
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro i k hw hv
    rw [hG]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr hb₁) hw)
      (mul_neg_of_pos_of_neg hpos hv)

private lemma ordered_pair {d : ℕ} (x : Base d) (S : Finset (Fin d))
    (h : S.card = 2) :
    ∃ i j, i ≠ j ∧ S = {i, j} ∧ distanceBit x i ≤ distanceBit x j := by
  obtain ⟨i, j, hij, he⟩ := Finset.card_eq_two.mp h
  rcases le_total (distanceBit x i) (distanceBit x j) with hl | hl
  · exact ⟨i, j, hij, he, hl⟩
  · exact ⟨j, i, hij.symm, he.trans (by ext k; simp [or_comm]), hl⟩

private lemma square_position {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (x : Base d) (hx : x ∈ unitCube d) (hf : (freeSet x).card = 2) :
    ∃ (w v c e : Corner d) (a b : ℝ),
      respects x w ∧ respects x v ∧ respects x c ∧ respects x e ∧
      parity v = !(parity w) ∧ parity c = !(parity w) ∧ parity e = parity w ∧
      Site.Square (site L s x) (atCorner L s w) (atCorner L s v)
        (atCorner L s c) (atCorner L s e) a b := by
  obtain ⟨i, j, hij, hset, hab⟩ := ordered_pair x (freeSet x) hf
  have hi : i ∈ freeSet x := by simp [hset]
  have hj : j ∈ freeSet x := by simp [hset]
  let w := nearest x
  let v := turnBit w j
  let c := turnBit w i
  let e := turnBit v i
  let a := distanceBit x i
  let b := distanceBit x j
  have ha : 0 < a := (distanceBit_bounds hi).1
  have hb : 0 < b := (distanceBit_bounds hj).1
  have ha' : a ≤ 1 / 2 := (distanceBit_bounds hi).2
  have hb' : b ≤ 1 / 2 := (distanceBit_bounds hj).2
  have hab' : a ≤ b := hab
  have hw : respects x w := nearest_respects x
  have hv : respects x v := turn_respects hw hj
  have hc : respects x c := turn_respects hw hi
  have he : respects x e := turn_respects hv hi
  have hwv : (atCorner L s w).step (atCorner L s v) := by
    apply step_of_edge L s hStrict w v j
    intro k hk
    simp [v, turnBit, hk]
  have hwc : (atCorner L s w).step (atCorner L s c) := by
    apply step_of_edge L s hStrict w c i
    intro k hk
    simp [c, turnBit, hk]
  have hve : (atCorner L s v).step (atCorner L s e) := by
    apply step_of_edge L s hStrict v e i
    intro k hk
    simp [e, turnBit, hk]
  have hce : (atCorner L s c).step (atCorner L s e) := by
    apply step_of_edge L s hStrict c e j
    intro k hk
    simp [e, c, v, turnBit, hk]
  have hpar : cornerVec e - cornerVec v = cornerVec c - cornerVec w := by
    ext k
    by_cases hk : k = i
    · subst k
      simp [e, v, c, cornerVec, turnBit, hij]
    · simp [e, c, cornerVec, turnBit, hk]
  have hpos : x = (a • (cornerVec c - cornerVec w) +
      b • (cornerVec v - cornerVec w)) + cornerVec w := by
    ext k
    by_cases hki : k = i
    · subst k
      simpa [a, w, c, v, cornerVec, turnBit, hij] using
        interpolate_in_cube hx i
    by_cases hkj : k = j
    · subst k
      simpa [b, w, c, v, cornerVec, turnBit, hij.symm] using
        interpolate_in_cube hx j
    have hn : k ∉ freeSet x := by simp [hset, hki, hkj]
    simpa [w, c, v, cornerVec, turnBit, hki, hkj] using nearest_fixed hx hn
  have hpos' : x = (a • (cornerVec e - cornerVec v) +
      (1 - b) • (cornerVec w - cornerVec v)) + cornerVec v := by
    rw [hpar]
    calc
      x = _ := hpos
      _ = _ := by
        ext k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have h₁ : Site.Triangle (site L s x) (atCorner L s w)
      (atCorner L s v) (atCorner L s c) a b :=
    ⟨ha, hb, by linarith, G_affine L s x (cornerVec w)
      (cornerVec v) (cornerVec c) a b hpos⟩
  have h₂ : Site.Triangle (site L s x) (atCorner L s v)
      (atCorner L s w) (atCorner L s e) a (1 - b) :=
    ⟨ha, by linarith, by linarith, G_affine L s x (cornerVec v)
      (cornerVec w) (cornerVec e) a (1 - b) hpos'⟩
  refine ⟨w, v, c, e, a, b, hw, hv, hc, he,
    turn_parity w j, turn_parity w i, ?_, h₁, h₂,
    step_of_triangle h₁ hwv hwc, step_of_triangle h₂ (Site.step_symm hwv) hve,
    hwv, hwc, hve, hce, ?_⟩
  · simp [e, v, turn_parity]
  · intro r t
    have hh (k : Row) :
        L k (cornerVec e) - L k (cornerVec v) =
          L k (cornerVec c) - L k (cornerVec w) := by
      rw [affine_difference, affine_difference (L k) (cornerVec c) (cornerVec w),
        hpar]
    simp only [atCorner, site_G]
    linarith [hh r, hh t]

private lemma unit_coordinates (f : Row → ℝ) (M : ℝ) (hM : 0 < M)
    (h : ∀ i j, |f i - f j| < M) :
    ∃ X : Row → ℝ, (∀ i, 0 < X i ∧ X i < 1) ∧
      ∀ i j, f i - f j = M * (X i - X j) := by
  have hn : (Finset.univ : Finset Row).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨u, _, hu⟩ := Finset.exists_min_image Finset.univ f hn
  obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ f hn
  let t := (f u + f v - M) / 2
  have hgap := (abs_lt.mp (h v u)).2
  refine ⟨fun i => (f i - t) / M, ?_, ?_⟩
  · intro i
    obtain ⟨hl, hr⟩ : t < f i ∧ f i < t + M := by
      unfold t
      constructor <;> linarith [hu i (Finset.mem_univ i), hv i (Finset.mem_univ i)]
    exact ⟨div_pos (sub_pos.mpr hl) hM, (div_lt_one hM).mpr (by linarith)⟩
  · intro i j
    dsimp
    field_simp
    <;> ring

private lemma mass_one (f : Row → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Row) :
    f i ≤ ∑ r, f r :=
  Finset.single_le_sum (fun r _ => hf r) (Finset.mem_univ i)

private lemma mass_two (f : Row → ℝ) (hf : ∀ i, 0 ≤ f i)
    (i j : Row) (hij : i ≠ j) : f i + f j ≤ ∑ r, f r := by
  have h : ∑ r ∈ ({i, j} : Finset Row), f r ≤ ∑ r, f r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun r _ _ => hf r)
  simpa [hij] using h

private lemma projected_mass (f g : Row → ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (i j k l : Row) (h : i ≠ j ∨ k ≠ l) :
    f i + f j + g k + g l ≤ (∑ r, f r) + (∑ r, g r) + 1 := by
  rcases h with h | h
  · have h₁ := mass_two f (fun r => (hf r).1) i j h
    have h₂ := mass_one g (fun r => (hg r).1) k
    linarith [(hg l).2]
  · have h₁ := mass_one f (fun r => (hf r).1) i
    have h₂ := mass_two g (fun r => (hg r).1) k l h
    linarith [(hf j).2]

private lemma full_mass (X f : Row → ℝ)
    (hx : ∀ i, 0 < X i ∧ X i < 1) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (i j : Row) :
    (1 - X i) * f i + X j * f j ≤ ∑ r, f r := by
  by_cases h : i = j
  · subst j
    rw [show (1 - X i) * f i + X i * f i = f i by ring]
    exact mass_one f (fun r => (hf r).1) i
  · have h₁ := mul_le_of_le_one_left (hf i).1
      (show 1 - X i ≤ 1 by linarith [(hx i).1])
    have h₂ := mul_le_of_le_one_left (hf j).1 (hx j).2.le
    exact (add_le_add h₁ h₂).trans (mass_two f (fun r => (hf r).1) i j h)

private lemma complement_unit {x : ℝ} (h : 0 < x ∧ x < 1) :
    0 < 1 - x ∧ 1 - x < 1 :=
  ⟨sub_pos.mpr h.2, by linarith [h.1]⟩

private lemma product_unit {x y : ℝ} (hx : 0 < x ∧ x < 1)
    (hy : 0 < y ∧ y < 1) : 0 ≤ x * y ∧ x * y ≤ 1 :=
  ⟨mul_nonneg hx.1.le hy.1.le,
    (mul_le_of_le_one_right hx.1.le hy.2.le).trans hx.2.le⟩

private lemma weighted_loss {a b c x y z : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hx : 0 < x ∧ x < 1) (hy : 0 < y ∧ y < 1) (hz : 0 < z ∧ z < 1) :
    a * (1 - (1 - x) * ((1 - y) * (1 - z))) +
      (b - a) * (1 - (1 - y) * (1 - z)) < a * x + b * y + c * z := by
  have h₁ : 1 - (1 - y) * (1 - z) < y + z := by
    linear_combination mul_pos hy.1 hz.1
  have h₂ : (1 - y) * (1 - z) ≤ 1 :=
    (product_unit (complement_unit hy) (complement_unit hz)).2
  have h₃ : 1 - (1 - x) * ((1 - y) * (1 - z)) < x + y + z := by
    linear_combination h₁ + mul_le_mul_of_nonneg_left h₂ hx.1.le
  have h₄ := mul_lt_mul_of_pos_left h₃ ha
  have h₅ := mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hab)
  have h₆ := mul_le_mul_of_nonneg_right hbc hz.1.le
  linear_combination h₄ + h₅ + h₆

set_option maxHeartbeats 2000000 in
private lemma three_gain_impossible (a b c : ℝ)
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1 / 2)
    (X Y Z : Row → ℝ)
    (hx : ∀ i, 0 < X i ∧ X i < 1)
    (hy : ∀ i, 0 < Y i ∧ Y i < 1)
    (hz : ∀ i, 0 < Z i ∧ Z i < 1)
    (i₀ j₀ i₁ j₁ i₂ j₂ i₃ j₃ : Row)
    (h₀ : 1 ≤ -a * (X i₀ - X j₀) - b * (Y i₀ - Y j₀) - c * (Z i₀ - Z j₀))
    (h₁ : 1 ≤ (1 - a) * (X i₁ - X j₁) - b * (Y i₁ - Y j₁) - c * (Z i₁ - Z j₁))
    (h₂ : 1 ≤ -a * (X i₂ - X j₂) + (1 - b) * (Y i₂ - Y j₂) - c * (Z i₂ - Z j₂))
    (h₃ : 1 ≤ -a * (X i₃ - X j₃) - b * (Y i₃ - Y j₃) + (1 - c) * (Z i₃ - Z j₃)) :
    False := by
  have hb : 0 < b := ha.trans_le hab
  have hcp : 0 < c := hb.trans_le hbc
  have ha' : 0 < 1 - a := by linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have h01 : i₀ ≠ i₁ ∨ j₀ ≠ j₁ := by
    by_contra h
    push_neg at h
    obtain ⟨rfl, rfl⟩ := h
    have hY : Y j₀ - Y i₀ < 1 := by linarith [(hy j₀).2, (hy i₀).1]
    have hZ : Z j₀ - Z i₀ < 1 := by linarith [(hz j₀).2, (hz i₀).1]
    have hlt : 1 < b + c := by
      linear_combination (1 - a) * h₀ + a * h₁ + b * hY + c * hZ
    linarith
  have h23 : i₂ ≠ j₃ ∨ j₂ ≠ i₃ := by
    by_contra h
    push_neg at h
    have hi := h.1
    have hj := h.2
    rw [← hi, ← hj] at h₃
    have hY : Y i₂ - Y j₂ < 1 := by linarith [(hy i₂).2, (hy j₂).1]
    have hZ : Z j₂ - Z i₂ < 1 := by linarith [(hz j₂).2, (hz i₂).1]
    apply lt_irrefl (0 : ℝ)
    linear_combination h₂ + h₃ + hY + hZ
  let F := fun i => (1 - Y i) * (1 - Z i)
  let G := fun i => Y i * Z i
  let H := fun i => Y i * (1 - Z i)
  let K := fun i => (1 - Y i) * Z i
  have hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1 :=
    fun i => product_unit (complement_unit (hy i)) (complement_unit (hz i))
  have hG : ∀ i, 0 ≤ G i ∧ G i ≤ 1 :=
    fun i => product_unit (hy i) (hz i)
  have hH : ∀ i, 0 ≤ H i ∧ H i ≤ 1 :=
    fun i => product_unit (hy i) (complement_unit (hz i))
  have hK : ∀ i, 0 ≤ K i ∧ K i ≤ 1 :=
    fun i => product_unit (complement_unit (hy i)) (hz i)
  have hsum : (∑ i, F i) + (∑ i, G i) + (∑ i, H i) + (∑ i, K i) = 4 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Row, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [F, G, H, K]
        ring
      _ = 4 := by norm_num [Row]
  have hproj : F i₀ + F i₁ + G j₀ + G j₁ +
      H i₂ + H j₃ + K j₂ + K i₃ ≤ 6 := by
    linarith [projected_mass F G hF hG i₀ i₁ j₀ j₁ h01,
      projected_mass H K hH hK i₂ j₃ j₂ i₃ h23]
  have hfull :
      (1 - X i₀) * F i₀ + X i₁ * F i₁ +
      (1 - X j₁) * G j₁ + X j₀ * G j₀ +
      (1 - X i₂) * H i₂ + X j₃ * H j₃ +
      (1 - X i₃) * K i₃ + X j₂ * K j₂ ≤ 4 := by
    linarith [full_mass X F hx hF i₀ i₁, full_mass X G hx hG j₁ j₀,
      full_mass X H hx hH i₂ j₃, full_mass X K hx hK i₃ j₂]
  dsimp [F, G, H, K] at hproj hfull
  have l₀ := weighted_loss ha hab hbc (hx i₀) (hy i₀) (hz i₀)
  have u₀ := weighted_loss ha hab hbc (complement_unit (hx j₀))
    (complement_unit (hy j₀)) (complement_unit (hz j₀))
  have l₁ := weighted_loss ha hab hbc (complement_unit (hx i₁)) (hy i₁) (hz i₁)
  have u₁ := weighted_loss ha hab hbc (hx j₁)
    (complement_unit (hy j₁)) (complement_unit (hz j₁))
  have l₂ := weighted_loss ha hab hbc (hx i₂) (complement_unit (hy i₂)) (hz i₂)
  have u₂ := weighted_loss ha hab hbc (complement_unit (hx j₂))
    (hy j₂) (complement_unit (hz j₂))
  have l₃ := weighted_loss ha hab hbc (hx i₃) (hy i₃) (complement_unit (hz i₃))
  have u₃ := weighted_loss ha hab hbc (complement_unit (hx j₃))
    (complement_unit (hy j₃)) (hz j₃)
  have ex := mul_le_mul_of_nonneg_left
    (show X i₁ - X j₁ ≤ 1 by linarith only [(hx i₁).2, (hx j₁).1])
    (show 0 ≤ 1 - 2 * a by linarith only [hab, hbc, hc])
  have ey := mul_le_mul_of_nonneg_left
    (show Y i₂ - Y j₂ ≤ 1 by linarith only [(hy i₂).2, (hy j₂).1])
    (show 0 ≤ 1 - 2 * b by linarith only [hbc, hc])
  have ez := mul_le_mul_of_nonneg_left
    (show Z i₃ - Z j₃ ≤ 1 by linarith only [(hz i₃).2, (hz j₃).1])
    (show 0 ≤ 1 - 2 * c by linarith only [hc])
  have hlt : 1 < 2 * c := by
    linear_combination h₀ + h₁ + h₂ + h₃ + l₀ + u₀ + l₁ + u₁ +
      l₂ + u₂ + l₃ + u₃ + a * hfull + (b - a) * hproj + ex + ey + ez
  linarith only [hlt, hc]

private lemma ordered_three {d : ℕ} (x : Base d) (hf : (freeSet x).card = 3) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ freeSet x = {i, j, k} ∧
      distanceBit x i ≤ distanceBit x j ∧ distanceBit x j ≤ distanceBit x k := by
  have hn : (freeSet x).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (freeSet x) (distanceBit x) hn
  have hc : ((freeSet x).erase i).card = 2 := by
    rw [Finset.card_erase_of_mem hi, hf]
  obtain ⟨j, k, hjk, he, hle⟩ := ordered_pair x _ hc
  have hj : j ∈ (freeSet x).erase i := by simp [he]
  have hk : k ∈ (freeSet x).erase i := by simp [he]
  have hji := (Finset.mem_erase.mp hj).1
  have hki := (Finset.mem_erase.mp hk).1
  refine ⟨i, j, k, hji.symm, hki.symm, hjk, ?_,
    hmin j (Finset.mem_erase.mp hj).2, hle⟩
  rw [← he, Finset.insert_erase hi]

private lemma open_three {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (x : Base d) (hx : x ∈ unitCube d) (hf : (freeSet x).card = 3)
    (htie : (∀ i, intervalLowerSlack L i x = 0) ∨
      (∀ j, intervalUpperSlack L s j x = 0)) :
    ∃ b : Corner d, respects x b ∧ intervalGap L s (cornerVec b) < 0 := by
  by_contra hn
  push_neg at hn
  obtain ⟨i, j, k, hij, hik, hjk, hset, hab, hbc⟩ := ordered_three x hf
  have hi : i ∈ freeSet x := by simp [hset]
  have hj : j ∈ freeSet x := by simp [hset]
  have hk : k ∈ freeSet x := by simp [hset]
  let w := nearest x
  let u := turnBit w i
  let v := turnBit w j
  let t := turnBit w k
  let a := distanceBit x i
  let b := distanceBit x j
  let c := distanceBit x k
  let M := intervalMinLen s
  have hM : 0 < M := minLen_pos hNorm.1
  have ha : 0 < a := (distanceBit_bounds hi).1
  have hc : c ≤ 1 / 2 := (distanceBit_bounds hk).2
  have hw : respects x w := nearest_respects x
  have hu : respects x u := turn_respects hw hi
  have hv : respects x v := turn_respects hw hj
  have ht : respects x t := turn_respects hw hk
  let Δ := fun (p : Corner d) (r l : Row) =>
    (L r (cornerVec p) - L r x) - (L l (cornerVec p) - L l x)
  have hgap : ∀ r l, (site L s x).G r l ≤ -M := by
    intro r l
    rcases htie with h | h
    · rw [Site.G_lower]
      change intervalLowerSlack L l x - intervalLowerSlack L r x - s l ≤ -M
      rw [h l, h r]
      have hle : M ≤ s l := minLen_le s l
      linarith
    · rw [Site.G_upper]
      change intervalUpperSlack L s r x - intervalUpperSlack L s l x - s r ≤ -M
      rw [h r, h l]
      have hle : M ≤ s r := minLen_le s r
      linarith
  have gain : ∀ p : Corner d, respects x p → ∃ r l, M ≤ Δ p r l := by
    intro p hp
    obtain ⟨r, hr⟩ := lowerSlack_zero L (cornerVec p)
    obtain ⟨l, hl⟩ := upperSlack_zero L s (cornerVec p)
    have hg := hn p hp
    have hh := slack_identity L s r l (cornerVec p)
    have hh' := hgap r l
    rw [site_G] at hh'
    refine ⟨r, l, ?_⟩
    dsimp [Δ]
    linarith
  have normalized (n : Fin d) :
      ∃ X : Row → ℝ, (∀ r, 0 < X r ∧ X r < 1) ∧
        ∀ r l, Δ (turnBit w n) r l - Δ w r l = M * (X r - X l) := by
    let p := turnBit w n
    let f := fun r : Row => L r (cornerVec p) - L r (cornerVec w)
    have hstep : (atCorner L s p).step (atCorner L s w) := by
      apply step_of_edge L s hStrict p w n
      intro m hm
      simp [p, turnBit, hm]
    have hdiff : ∀ r l, |f r - f l| < M := by
      intro r l
      have hh := hstep r l
      simp only [atCorner, site_G] at hh
      have heq : f r - f l =
          L r (cornerVec p) - (L l (cornerVec p) + s l) -
            (L r (cornerVec w) - (L l (cornerVec w) + s l)) := by
        dsimp [f]
        ring
      rw [heq]
      exact hh
    obtain ⟨X, hX, he⟩ := unit_coordinates f M hM hdiff
    refine ⟨X, hX, ?_⟩
    intro r l
    rw [← he]
    dsimp [Δ, f, p]
    ring
  obtain ⟨X, hX, hXu⟩ := normalized i
  obtain ⟨Y, hY, hYv⟩ := normalized j
  obtain ⟨Z, hZ, hZt⟩ := normalized k
  have hpos : x - cornerVec w =
      a • (cornerVec u - cornerVec w) +
      b • (cornerVec v - cornerVec w) +
      c • (cornerVec t - cornerVec w) := by
    ext n
    by_cases hni : n = i
    · subst n
      have h := interpolate_in_cube hx i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [a, u, v, t, w, cornerVec, turnBit] at *
      simp only [hij, hik, ↓reduceIte] at *
      linarith only [h]
    by_cases hnj : n = j
    · subst n
      have h := interpolate_in_cube hx j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [a, b, c, u, v, t, w, cornerVec, turnBit, hij.symm, hjk] at h ⊢
      linarith
    by_cases hnk : n = k
    · subst n
      have h := interpolate_in_cube hx k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp [a, b, c, u, v, t, w, cornerVec, turnBit, hik.symm, hjk.symm] at h ⊢
      linarith
    have hfixed := nearest_fixed hx
      (show n ∉ freeSet x by simp [hset, hni, hnj, hnk])
    simp [u, v, t, w, cornerVec, turnBit, hni, hnj, hnk] at hfixed ⊢
    exact sub_eq_zero.mpr hfixed
  have hrow (r : Row) : L r x - L r (cornerVec w) =
      a * (L r (cornerVec u) - L r (cornerVec w)) +
      b * (L r (cornerVec v) - L r (cornerVec w)) +
      c * (L r (cornerVec t) - L r (cornerVec w)) := by
    rw [affine_difference, affine_difference (L r) (cornerVec u) (cornerVec w),
      affine_difference (L r) (cornerVec v) (cornerVec w),
      affine_difference (L r) (cornerVec t) (cornerVec w), hpos]
    simp only [map_add, map_smul, smul_eq_mul]
  have hbase (r l : Row) : Δ w r l +
      M * (a * (X r - X l) + b * (Y r - Y l) + c * (Z r - Z l)) = 0 := by
    have hx' : Δ u r l - Δ w r l = M * (X r - X l) := hXu r l
    have hy' : Δ v r l - Δ w r l = M * (Y r - Y l) := hYv r l
    have hz' : Δ t r l - Δ w r l = M * (Z r - Z l) := hZt r l
    dsimp [Δ] at hx' hy' hz' ⊢
    linear_combination -hrow r + hrow l - a * hx' - b * hy' - c * hz'
  obtain ⟨i₀, j₀, h₀⟩ := gain w hw
  obtain ⟨i₁, j₁, h₁⟩ := gain u hu
  obtain ⟨i₂, j₂, h₂⟩ := gain v hv
  obtain ⟨i₃, j₃, h₃⟩ := gain t ht
  refine three_gain_impossible a b c ha hab hbc hc X Y Z hX hY hZ
    i₀ j₀ i₁ j₁ i₂ j₂ i₃ j₃ ?_ ?_ ?_ ?_
  · apply le_of_mul_le_mul_left _ hM
    linear_combination h₀ + hbase i₀ j₀
  · apply le_of_mul_le_mul_left _ hM
    have h : Δ u i₁ j₁ - Δ w i₁ j₁ = M * (X i₁ - X j₁) := hXu i₁ j₁
    linear_combination h₁ + hbase i₁ j₁ + h
  · apply le_of_mul_le_mul_left _ hM
    have h : Δ v i₂ j₂ - Δ w i₂ j₂ = M * (Y i₂ - Y j₂) := hYv i₂ j₂
    linear_combination h₂ + hbase i₂ j₂ + h
  · apply le_of_mul_le_mul_left _ hM
    have h : Δ t i₃ j₃ - Δ w i₃ j₃ = M * (Z i₃ - Z j₃) := hZt i₃ j₃
    linear_combination h₃ + hbase i₃ j₃ + h

private lemma thin_other {d : ℕ} (p : Option Bool) {w v : Corner d}
    (h : parity v = !(parity w)) :
    ¬thin p v ∨ ¬thin p w := by
  unfold thin
  rw [h]
  cases p with
  | none => simp
  | some a => cases a <;> cases parity w <;> simp

private lemma pure_coverage {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (x : Base d) (hx : x ∈ unitCube d) (I J : Finset Row)
    (hpure : I = ∅ ∨ J = ∅)
    (hI : ∀ i ∈ I, intervalLowerSlack L i x = 0)
    (hJ : ∀ j ∈ J, intervalUpperSlack L s j x = 0)
    (hf : (freeSet x).card ≤ 3)
    (hrank : (freeSet x).card + 1 ≤ I.card + J.card)
    (p : Option Bool) :
    ∃ b : Corner d, respects x b ∧
      (atCorner L s b).fits I J (thin p b) (rich p b) := by
  have hm := minLen_pos hNorm.1
  have hnear : ∀ b : Corner d, respects x b →
      (site L s x).step (atCorner L s b) → ¬thin p b →
      ∃ b : Corner d, respects x b ∧
        (atCorner L s b).fits I J (thin p b) (rich p b) := by
    intro b hb hs ht
    exact ⟨b, hb, Site.fits_pure_full hpure (Site.wide_of_step hs hI)
      (Site.wide_of_step (Site.step_flip hs) hJ) ht⟩
  have hcases : (freeSet x).card = 0 ∨ (freeSet x).card = 1 ∨
      (freeSet x).card = 2 ∨ (freeSet x).card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · have he : x = cornerVec (nearest x) := by
      ext j
      exact nearest_fixed hx (by simp [Finset.card_eq_zero.mp h0])
    refine ⟨nearest x, nearest_respects x, ?_⟩
    have hi : ∀ i ∈ I, (atCorner L s (nearest x)).D i = 0 := by
      intro i hi
      change intervalLowerSlack L i (cornerVec (nearest x)) = 0
      rw [← he]
      exact hI i hi
    have hj : ∀ j ∈ J, (atCorner L s (nearest x)).E j = 0 := by
      intro j hj
      change intervalUpperSlack L s j (cornerVec (nearest x)) = 0
      rw [← he]
      exact hJ j hj
    exact Site.fits_pure_tied hm hpure hi hj _ _
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    obtain ⟨w, v, hw, hv, hpar, hsw, hsv, _⟩ :=
      edge_position L s hStrict x hx j hj
    rcases thin_other p hpar with ht | ht
    · exact hnear v hv hsv ht
    · exact hnear w hw hsw ht
  · obtain ⟨w, v, c, e, a, b, hw, hv, _, _, hpar, _, _, hs⟩ :=
      square_position L s hStrict x hx h2
    rcases thin_other p hpar with ht | ht
    · exact hnear v hv hs.near_v ht
    · exact hnear w hw hs.near_w ht
  · have htie : (∀ i, intervalLowerSlack L i x = 0) ∨
        (∀ j, intervalUpperSlack L s j x = 0) := by
      rcases hpure with h | h
      · have hcard : J.card = 4 := by
          have hle : J.card ≤ 4 := by simpa using Finset.card_le_univ J
          rw [h, Finset.card_empty] at hrank
          omega
        have hJu : J = Finset.univ := Finset.eq_univ_of_card J
          (by simpa using hcard)
        exact Or.inr fun j => hJ j (by simp [hJu])
      · have hcard : I.card = 4 := by
          have hle : I.card ≤ 4 := by simpa using Finset.card_le_univ I
          rw [h, Finset.card_empty] at hrank
          omega
        have hIu : I = Finset.univ := Finset.eq_univ_of_card I
          (by simpa using hcard)
        exact Or.inl fun i => hI i (by simp [hIu])
    obtain ⟨b, hb, hg⟩ := open_three L s hNorm hStrict x hx h3 htie
    exact ⟨b, hb, Or.inl ⟨hg, hpure⟩⟩

private lemma mixed_coverage {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (q : Base d) (hq : q ∈ unitCube d) (I J : Finset Row)
    (hI : I.Nonempty) (hJ : J.Nonempty)
    (htie : (site L s q).tied I J)
    (hf : (freeSet q).card ≤ 2)
    (hrank : (freeSet q).card + 1 ≤ I.card + J.card)
    (p : Option Bool) :
    ∃ b : Corner d, respects q b ∧
      (atCorner L s b).fits I J (thin p b) (rich p b) := by
  have hm := minLen_pos hNorm.1
  have hcases : (freeSet q).card = 0 ∨ (freeSet q).card = 1 ∨
      (freeSet q).card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have he : q = cornerVec (nearest q) := by
      ext j
      exact nearest_fixed hq (by simp [Finset.card_eq_zero.mp h0])
    refine ⟨nearest q, nearest_respects q, ?_⟩
    have ht : (atCorner L s (nearest q)).tied I J := by
      unfold atCorner
      rw [← he]
      exact htie
    exact Site.fits_tied hm ht _ _
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    obtain ⟨w, v, hw, hv, hpar, hsw, hsv, hseg⟩ :=
      edge_position L s hStrict q hq j hj
    rcases thin_other p hpar with ht | ht
    · rcases Site.edge_cover hI hJ htie hsw hsv hseg
        (thin p w) (rich p w) (thin p v) (rich p v) ht with h | h
      · exact ⟨w, hw, h⟩
      · exact ⟨v, hv, h⟩
    · rcases Site.edge_cover hI hJ htie hsv hsw
        (fun i k hv' hw' => hseg i k hw' hv')
        (thin p v) (rich p v) (thin p w) (rich p w) ht with h | h
      · exact ⟨v, hv, h⟩
      · exact ⟨w, hw, h⟩
  · obtain ⟨w, v, c, e, a, b, hw, hv, hc, he, hpv, hpc, hpe, hs⟩ :=
      square_position L s hStrict q hq h2
    have hcard : 3 ≤ I.card + J.card := by omega
    rcases thin_other p hpv with ht | ht
    · have htc : ¬thin p c := by
        unfold thin at *
        rwa [hpc, ← hpv]
      have hr : thin p w → rich p c := by
        simp [thin, rich, hpc]
      rcases Site.square_cover hm hNorm.1 hI hJ hcard htie hs
          (thin p w) (rich p w) (thin p v) (rich p v)
          (thin p c) (rich p c) (thin p e) (rich p e)
          ht htc hr with h | h | h | h
      · exact ⟨w, hw, h⟩
      · exact ⟨v, hv, h⟩
      · exact ⟨c, hc, h⟩
      · exact ⟨e, he, h⟩
    · have hte : ¬thin p e := by
        unfold thin at *
        rwa [hpe]
      have hr : thin p v → rich p e := by
        simp [thin, rich, hpv, hpe]
      rcases Site.square_cover hm hNorm.1 hI hJ hcard htie hs.turn
          (thin p v) (rich p v) (thin p w) (rich p w)
          (thin p e) (rich p e) (thin p c) (rich p c)
          ht hte hr with h | h | h | h
      · exact ⟨v, hv, h⟩
      · exact ⟨w, hw, h⟩
      · exact ⟨e, he, h⟩
      · exact ⟨c, hc, h⟩

/-! ## Passing from vertices to the illumination number -/

private lemma respects_of_agree {d : ℕ} {x q : Base d} {b : Corner d}
    (h : ∀ j, j ∉ freeSet x → q j = x j) (hb : respects q b) :
    respects x b := by
  intro j
  constructor
  · intro hj
    have hn : j ∉ freeSet x := by simp [freeSet, hj]
    exact (hb j).1 ((h j hn).trans hj)
  · intro hj
    have hn : j ∉ freeSet x := by simp [freeSet, hj]
    exact (hb j).2 ((h j hn).trans hj)

private lemma freeSet_subset_of_agree {d : ℕ} {x q : Base d}
    (h : ∀ j, j ∉ freeSet x → q j = x j) : freeSet q ⊆ freeSet x := by
  intro j hj
  by_contra hn
  apply hn
  have he := h j hn
  have hh := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← he]⟩

private lemma vertex_coverage {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (p : Option Bool) (x : Dir d) (hx : IsVertex (movingIntervalsBody L s) x) :
    ∃ b : Corner d, respects x.1 b ∧
      (atCorner L s b).fits (lowerSet L x) (upperSet L s x)
        (thin p b) (rich p b) := by
  have hxK : x ∈ movingIntervalsBody L s := hx.1
  obtain ⟨_, hf, hrank, hmove⟩ := lemma_Z_move (by decide) L s hNorm x hx
  let I := lowerSet L x
  let J := upperSet L s x
  have hf' : (freeSet x.1).card ≤ 3 := hf
  have hrank' : (freeSet x.1).card + 1 ≤ I.card + J.card := hrank
  by_cases hp : I = ∅ ∨ J = ∅
  · exact pure_coverage L s hNorm hStrict x.1 hxK.1 I J hp
      (lowerSet_zero L s x hxK) (upperSet_zero L s x hxK) hf' hrank' p
  have hI : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hp (Or.inl h))
  have hJ : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hp (Or.inr h))
  obtain ⟨q, hq, hagree, hqf, hqI, hqJ, hg⟩ := hmove hI hJ
  have hagree' : ∀ j, j ∉ freeSet x.1 → q j = x.1 j := hagree
  have hsub := Finset.card_le_card (freeSet_subset_of_agree hagree')
  have hqr : (freeSet q).card + 1 ≤ I.card + J.card := by omega
  have htie : (site L s q).tied I J := ⟨hqI, hqJ, hg⟩
  obtain ⟨b, hb, hfit⟩ := mixed_coverage L s hNorm hStrict q hq I J
    hI hJ htie hqf hqr p
  exact ⟨b, respects_of_agree hagree' hb, hfit⟩

private abbrev Constraint (d : ℕ) := (Fin d ⊕ Row) × Bool

private def slackAt {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (i : Constraint d) (p : Dir d) : ℝ :=
  match i.1 with
  | Sum.inl j => if i.2 then 1 - p.1 j else p.1 j
  | Sum.inr r => if i.2 then L r p.1 + s r - p.2 else p.2 - L r p.1

private lemma slackAt_continuous {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (i : Constraint d) : Continuous (slackAt L s i) := by
  rcases i with ⟨j | r, b⟩
  · cases b
    · change Continuous (fun p : Dir d => p.1 j)
      fun_prop
    · change Continuous (fun p : Dir d => 1 - p.1 j)
      fun_prop
  · have h : Continuous (fun p : Dir d => L r p.1) :=
      (L r).continuous_of_finiteDimensional.comp continuous_fst
    cases b
    · exact continuous_snd.sub h
    · exact (h.add continuous_const).sub continuous_snd

private lemma mem_iff_slackAt {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (p : Dir d) :
    p ∈ movingIntervalsBody L s ↔ ∀ i, 0 ≤ slackAt L s i p := by
  constructor
  · intro hp i
    rcases i with ⟨j | r, b⟩
    · cases b
      · exact (hp.1 j).1
      · exact sub_nonneg.mpr (hp.1 j).2
    · cases b
      · exact sub_nonneg.mpr (hp.2 r).1
      · exact sub_nonneg.mpr (hp.2 r).2
  · intro h
    constructor
    · intro j
      exact ⟨h (.inl j, false), sub_nonneg.mp (h (.inl j, true))⟩
    · intro r
      exact ⟨sub_nonneg.mp (h (.inr r, false)), sub_nonneg.mp (h (.inr r, true))⟩

private lemma slackAt_affine {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (i : Constraint d) (y z : Dir d) (a b : ℝ) (hab : a + b = 1) :
    slackAt L s i (a • y + b • z) =
      a * slackAt L s i y + b * slackAt L s i z := by
  rcases i with ⟨j | r, t⟩
  · cases t
    · rfl
    · change 1 - (a * y.1 j + b * z.1 j) = a * (1 - y.1 j) + b * (1 - z.1 j)
      linear_combination -hab
  · have he : a • y.1 + b • z.1 - z.1 = a • (y.1 - z.1) := by
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination z.1 j * hab
    have hL : L r (a • y.1 + b • z.1) = a * L r y.1 + b * L r z.1 := by
      have h := affine_difference (L r) (a • y.1 + b • z.1) z.1
      rw [he, map_smul, smul_eq_mul, ← affine_difference] at h
      linear_combination h - L r z.1 * hab
    cases t
    · change a * y.2 + b * z.2 - L r (a • y.1 + b • z.1) =
        a * (y.2 - L r y.1) + b * (z.2 - L r z.1)
      linear_combination -hL
    · change L r (a • y.1 + b • z.1) + s r - (a * y.2 + b * z.2) =
        a * (L r y.1 + s r - y.2) + b * (L r z.1 + s r - z.2)
      linear_combination hL - s r * hab

private lemma moving_closed {d : ℕ} (L : Rows d) (s : Row → ℝ) :
    IsClosed (movingIntervalsBody L s) := by
  have he : movingIntervalsBody L s = ⋂ i, {p | 0 ≤ slackAt L s i p} := by
    ext p
    simp only [mem_iff_slackAt, Set.mem_iInter, Set.mem_setOf_eq]
  rw [he]
  exact isClosed_iInter fun i => isClosed_le continuous_const (slackAt_continuous L s i)

private lemma moving_compact {d : ℕ} (L : Rows d) (s : Row → ℝ) :
    IsCompact (movingIntervalsBody L s) := by
  let F : Dir d → Dir d := fun p => (p.1, L 0 p.1 + p.2)
  have hF : Continuous F :=
    continuous_fst.prodMk
      (((L 0).continuous_of_finiteDimensional.comp continuous_fst).add continuous_snd)
  have hc : IsCompact (unitCube d ×ˢ Set.Icc (0 : ℝ) (s 0)) :=
    (isConvexBody_unitCube d).2.1.prod isCompact_Icc
  apply (hc.image hF).of_isClosed_subset (moving_closed L s)
  intro p hp
  refine ⟨(p.1, p.2 - L 0 p.1), ⟨hp.1, ?_⟩, ?_⟩
  · change p.2 - L 0 p.1 ∈ Set.Icc (0 : ℝ) (s 0)
    constructor <;> linarith [(hp.2 0).1, (hp.2 0).2]
  · apply Prod.ext
    · rfl
    · change L 0 p.1 + (p.2 - L 0 p.1) = p.2
      ring

private lemma vertex_of_tight_face {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (x : Dir d) (hx : x ∈ movingIntervalsBody L s) :
    ∃ v, IsVertex (movingIntervalsBody L s) v ∧
      ∀ i, slackAt L s i x = 0 → slackAt L s i v = 0 := by
  let A : Set (Dir d) := movingIntervalsBody L s ∩
    ⋂ i : Constraint d, {p | slackAt L s i x = 0 → slackAt L s i p = 0}
  have hclosed : IsClosed (⋂ i : Constraint d,
      {p | slackAt L s i x = 0 → slackAt L s i p = 0}) := by
    apply isClosed_iInter
    intro i
    by_cases hi : slackAt L s i x = 0
    · simp only [hi, true_implies]
      exact isClosed_eq (slackAt_continuous L s i) continuous_const
    · simp [hi]
  have hc : IsCompact A := (moving_compact L s).inter_right hclosed
  have hxA : x ∈ A :=
    ⟨hx, Set.mem_iInter.mpr fun _ h => h⟩
  obtain ⟨v, hv⟩ := hc.extremePoints_nonempty ⟨x, hxA⟩
  have hvA : v ∈ A := hv.1
  have htv : ∀ i, slackAt L s i x = 0 → slackAt L s i v = 0 :=
    fun i => Set.mem_iInter.mp hvA.2 i
  refine ⟨v, ⟨hvA.1, ?_⟩, htv⟩
  intro y hy z hz hseg
  have htight : ∀ i, slackAt L s i x = 0 →
      slackAt L s i y = 0 ∧ slackAt L s i z = 0 := by
    intro i hi
    obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
    have hh := htv i hi
    rw [← he, slackAt_affine L s i y z a b hab] at hh
    have hy' := (mem_iff_slackAt L s y).mp hy i
    have hz' := (mem_iff_slackAt L s z).mp hz i
    constructor
    · by_contra hn
      have hp := mul_pos ha (lt_of_le_of_ne hy' (Ne.symm hn))
      linarith [mul_nonneg hb.le hz']
    · by_contra hn
      have hp := mul_pos hb (lt_of_le_of_ne hz' (Ne.symm hn))
      linarith [mul_nonneg ha.le hy']
  have hyA : y ∈ A :=
    ⟨hy, Set.mem_iInter.mpr fun i hi => (htight i hi).1⟩
  have hzA : z ∈ A :=
    ⟨hz, Set.mem_iInter.mpr fun i hi => (htight i hi).2⟩
  exact hv.2 hyA hzA hseg

private lemma cover_from_vertex {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (x v : Dir d) (h : ∀ i, slackAt L s i x = 0 → slackAt L s i v = 0)
    (b : Corner d) (hb : respects v.1 b) :
    respects x.1 b ∧ lowerSet L x ⊆ lowerSet L v ∧
      upperSet L s x ⊆ upperSet L s v := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    constructor
    · intro hj
      exact (hb j).1 (h (.inl j, false) hj)
    · intro hj
      have h' : 1 - v.1 j = 0 :=
        h (.inl j, true) (show 1 - x.1 j = 0 by rw [hj, sub_self])
      exact (hb j).2 (sub_eq_zero.mp h').symm
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have h' : v.2 - L i v.1 = 0 :=
      h (.inr i, false) (sub_eq_zero.mpr hi')
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub_eq_zero.mp h'⟩
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    have h' : L i v.1 + s i - v.2 = 0 :=
      h (.inr i, true) (sub_eq_zero.mpr hi'.symm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sub_eq_zero.mp h').symm⟩

private def coverBudget {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (p : Option Bool) : ℕ :=
  ∑ b : Corner d, (atCorner L s b).cost (thin p b) (rich p b)

private lemma illumination_le_budget {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hStrict : ∀ j, intervalSpread L j < intervalMinLen s)
    (p : Option Bool) :
    illuminationNumber (movingIntervalsBody L s) ≤ coverBudget L s p := by
  choose W hcard hcover using
    fun b : Corner d => local_cover L s hNorm b (thin p b) (rich p b)
  let V : Finset (Dir d) := Finset.univ.biUnion W
  have hVcard : V.card ≤ coverBudget L s p := by
    calc
      V.card ≤ ∑ b : Corner d, (W b).card := Finset.card_biUnion_le
      _ ≤ coverBudget L s p := Finset.sum_le_sum fun b _ => hcard b
  have hVne : V.Nonempty := by
    let b : Corner d := fun _ => false
    obtain ⟨w, hw, _⟩ := hcover b ∅ ∅
      ((atCorner L s b).fits_empty (thin p b) (rich p b))
    exact ⟨w, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hw⟩⟩
  have hV : Illuminates (movingIntervalsBody L s) (V : Set (Dir d)) := by
    intro x hx
    rw [intrinsicFrontier_eq_sdiff (moving_closed L s)] at hx
    obtain ⟨v, hv, htight⟩ := vertex_of_tight_face L s x hx.1
    obtain ⟨b, hb, hfit⟩ := vertex_coverage L s hNorm hStrict p v hv
    obtain ⟨hb', hI, hJ⟩ := cover_from_vertex L s x v htight b hb
    obtain ⟨w, hw, hserve⟩ := hcover b _ _ hfit
    refine ⟨w, ?_, ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hw⟩
    · exact movingIntervals_illuminatesBy_of_reqs L s hNorm x hx.1 b hb' w
        (serves_mono hserve hI hJ)
  exact (illuminationNumber_le_of_illuminates_body hV hVne).trans hVcard

/-! ## Averaging the three covers -/

private lemma crossed_sum {d : ℕ} (L : Rows d) (s : Row → ℝ) :
    (∑ b : Corner d, if 0 ≤ (atCorner L s b).g then 1 else 0 : ℕ) =
      posCornerCount L s + flatCornerCount L s := by
  have hpoint (b : Corner d) :
      (if 0 ≤ (atCorner L s b).g then 1 else 0 : ℕ) =
        (if 0 < intervalGap L s (cornerVec b) then 1 else 0) +
        (if intervalGap L s (cornerVec b) = 0 then 1 else 0) := by
    change (if 0 ≤ intervalGap L s (cornerVec b) then 1 else 0 : ℕ) = _
    rcases lt_trichotomy (intervalGap L s (cornerVec b)) 0 with h | h | h
    · simp [h.not_ge, h.not_gt, h.ne]
    · simp [h]
    · simp [h, h.le, h.ne']
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib]
  unfold posCornerCount flatCornerCount
  simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

private lemma budget_sum {d : ℕ} (L : Rows d) (s : Row → ℝ) :
    coverBudget L s none + coverBudget L s (some false) +
      coverBudget L s (some true) + (posCornerCount L s + flatCornerCount L s) ≤
        3 * 2 ^ (d + 1) := by
  rw [← crossed_sum L s]
  unfold coverBudget
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _b : Corner d, (6 : ℕ) := by
      apply Finset.sum_le_sum
      intro b _
      exact (atCorner L s b).cost_sum (parity b)
    _ = 3 * 2 ^ (d + 1) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Corner, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [pow_succ]
      ring

private lemma all_open_bound {d : ℕ} (L : Rows d) (s : Row → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hopen : ∀ b : Corner d, intervalGap L s (cornerVec b) < 0) :
    illuminationNumber (movingIntervalsBody L s) +
      (posCornerCount L s + flatCornerCount L s + 2) / 3 ≤ 2 ^ (d + 1) := by
  have h := ((lemma_Z_open (by decide) L s hNorm).2 hopen).1
  have hc : posCornerCount L s + flatCornerCount L s = 0 := by
    rw [← crossed_sum L s]
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (not_le.mpr (hopen b))
  rw [hc]
  omega

/-- **Theorem 1.13(b) (`\label{four}`(b), App. D):** For `m = 4` normalized moving intervals with
strict spreads `c_j < min_i s_i`, `I(K) + ⌈(h + f_0) / 3⌉ ≤ 2^(d' + 1)`. -/
theorem theorem_1_13_part_b {d' : ℕ}
    (L : Fin 4 → (Fin d' → ℝ) →ᵃ[ℝ] ℝ) (s : Fin 4 → ℝ)
    (hNorm : IsNormalizedMovingIntervals L s)
    (hStrict : ∀ j : Fin d', intervalSpread L j < intervalMinLen s) :
    illuminationNumber (movingIntervalsBody L s) +
      (posCornerCount L s + flatCornerCount L s + 2) / 3 ≤ 2 ^ (d' + 1) := by
  by_cases hopen : ∀ b : Corner d', intervalGap L s (cornerVec b) < 0
  · exact all_open_bound L s hNorm hopen
  have h₀ := illumination_le_budget L s hNorm hStrict none
  have h₁ := illumination_le_budget L s hNorm hStrict (some false)
  have h₂ := illumination_le_budget L s hNorm hStrict (some true)
  have hsum := budget_sum L s
  omega

end SlabsIllumination
