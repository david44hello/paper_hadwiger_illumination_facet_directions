-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Cuts
public import Networks.Hall
public import Networks.Single
public import Mathlib.Data.Fintype.BigOperators

/-! # Half-integrality and complementary transversal roundings

Hall on two copies of the network gives a half-integral point in the same
face. Hall again, with one new free edge for each matched pair, gives a
transversal rounding. Reversing the free edges gives its complement.

In the centered section, reversing just the frozen edges preserves indegrees.
Summing the differences to all orientations with the same indegrees therefore
gives a common light for all respected vertices.
-/

@[expose] public section

noncomputable section

namespace Networks

open Finset SlabsIllumination

variable {V E F : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype F]

/-- The involution pairs the members of D and fixes the other vertices. -/
def PerfectMatching (D : Finset V) (σ : V ≃ V) : Prop :=
  Function.Involutive σ ∧ ∀ v, σ v ≠ v ↔ v ∈ D

/-- Exactly one end of each pair, with no other vertices. -/
def Transversal (D : Finset V) (σ : V ≃ V) (B : Finset V) : Prop :=
  B ⊆ D ∧ ∀ v ∈ D, (v ∈ B ↔ σ v ∉ B)

/-- With no terminals, the two complementary demands coincide. -/
theorem Transversal.rounded_eq_of_empty {b : V → ℝ} {σ : V ≃ V} {B : Finset V}
    (hB : Transversal (terminals b) σ B) (h : terminals b = ∅) :
    rounded b B = rounded b (terminals b \ B) := by
  have he : B = ∅ := by simpa [h] using hB.1
  simp [he, h]

namespace Net

variable {G : Net V E} {b : V → ℝ} {p : E → ℝ}

namespace HalfMatch

/-- Putting two lists of labelled edges on the same vertex set. -/
def join (G : Net V E) (H : Net V F) : Net V (E ⊕ F) :=
  ⟨Sum.elim G.left H.left, Sum.elim G.right H.right⟩

omit [Fintype V] in
lemma join_total (G : Net V E) (H : Net V F) (x : E ⊕ F → ℝ) (v : V) :
    (join G H).total x v =
      G.total (x ∘ Sum.inl) v + H.total (x ∘ Sum.inr) v := by
  rw [total, Fintype.sum_sum_type]
  rfl

/-- If the combined totals are integral we can choose heads in the allowed
sets of both networks simultaneously. -/
lemma join_orient (G : Net V E) (H : Net V F) {x : E → ℝ} {y : F → ℝ}
    (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ f, y f ∈ Set.Icc (0 : ℝ) 1)
    (c : V → ℕ) (hc : ∀ v, G.total x v + H.total y v = (c v : ℝ)) :
    ∃ o : E → Bool, ∃ r : F → Bool, Respects o x ∧ Respects r y ∧
      ∀ v, G.indeg o v + H.indeg r v = c v := by
  classical
  let J := join G H
  let z := Sum.elim x y
  have hz : z ∈ J.body (fun v => (c v : ℝ)) := by
    constructor
    · rintro (e | f)
      · exact hx e
      · exact hy f
    · funext v
      exact (join_total G H z v).trans (hc v)
  have hsum : ∑ v, c v = Fintype.card (E ⊕ F) := by
    have h := J.sum_total z
    rw [hz.2] at h
    dsimp only at h
    exact_mod_cast h
  obtain ⟨a, ha, hr⟩ := (J.hall c z hsum).2 (fun S => by
    have h := J.allowed_lower hz S
    exact_mod_cast h)
  refine ⟨a ∘ Sum.inl, a ∘ Sum.inr, fun e => hr (.inl e), fun f => hr (.inr f), ?_⟩
  intro v
  have h := join_total G H (Single.bits a) v
  change J.total (Single.bits a) v =
    G.total (Single.bits (a ∘ Sum.inl)) v + H.total (Single.bits (a ∘ Sum.inr)) v at h
  rw [Single.total_bits, Single.total_bits, Single.total_bits, ha] at h
  dsimp only at h
  exact_mod_cast h.symm

omit [Fintype V] in
lemma total_add (G : Net V E) {x y z w : E → ℝ}
    (h : ∀ e, x e + y e = z e + w e) (v : V) :
    G.total x v + G.total y v = G.total z v + G.total w v := by
  simp only [total, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold share
  split_ifs <;> linarith [h e]

/-- Double every edge, choose integral heads, then average the two choices. -/
lemma exists_half_point (hp : p ∈ G.body b)
    (hi : ∃ c : V → ℕ, ∀ v, b v + b v = (c v : ℝ)) :
    ∃ q ∈ G.body b, (∀ e, q e = 0 ∨ q e = 1 ∨ q e = 1 / 2) ∧
      ∀ e, p e = 0 ∨ p e = 1 → q e = p e := by
  obtain ⟨c, hc⟩ := hi
  obtain ⟨o, r, ho, hr, hor⟩ := join_orient G G hp.1 hp.1 c (by rw [hp.2]; exact hc)
  let q := Single.halfStep (Single.bits o) (Single.bits r)
  have hq (e : E) : q e = 0 ∨ q e = 1 ∨ q e = 1 / 2 := by
    cases h : o e <;> cases h' : r e <;>
      norm_num [q, Single.halfStep, Single.bits, h, h']
  refine ⟨q, ⟨?_, ?_⟩, hq, ?_⟩
  · intro e
    rcases hq e with h | h | h <;> norm_num [Set.mem_Icc, h]
  · funext v
    have h : G.total q v + G.total q v =
        G.total (Single.bits o) v + G.total (Single.bits r) v := by
      apply total_add
      intro e
      simp only [q, Single.halfStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    rw [Single.total_bits, Single.total_bits, ← Nat.cast_add, hor, ← hc] at h
    linarith
  · intro e he
    rcases he with h | h
    · simp [q, Single.halfStep, Single.bits, (ho e).1 h, (hr e).1 h, h]
    · simp [q, Single.halfStep, Single.bits, (ho e).2 h, (hr e).2 h, h]

lemma half_formula (hp : p ∈ G.body b)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2) (v : V) :
    b v = (floorVec b v : ℝ) + if v ∈ terminals b then 1 / 2 else 0 := by
  by_cases hv : v ∈ terminals b
  · rw [ite_eq_left hv]
    have h := hh v hv
    unfold frac at h
    linarith
  · have hv' : ¬ 0 < frac b v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hn : 0 ≤ b v := by
      rw [← hp.2, total]
      refine sum_nonneg fun e _ => ?_
      exact add_nonneg (ite_nonneg (hp.1 e).1 le_rfl)
        (ite_nonneg (sub_nonneg.mpr (hp.1 e).2) le_rfl)
    rw [ite_eq_right hv, add_zero]
    exact le_antisymm (sub_nonpos.mp (not_lt.mp hv')) (Nat.floor_le hn)

lemma double_integral (hp : p ∈ G.body b)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2) :
    ∃ c : V → ℕ, ∀ v, b v + b v = (c v : ℝ) := by
  refine ⟨fun v => floorVec b v + rounded b (terminals b) v, fun v => ?_⟩
  have h := half_formula hp hh v
  by_cases hv : v ∈ terminals b <;> simp [rounded, hv] at h ⊢ <;> linarith

open Filter Topology in
omit [Fintype V] in
/-- Fixing all the frozen coordinates of an extreme point determines it. -/
lemma frozen_unique (hp : IsVertex (G.body b) p) {q : E → ℝ} (hq : G.total q = b)
    (hf : ∀ e, p e = 0 ∨ p e = 1 → q e = p e) : q = p := by
  have hm : p ∈ G.body b := hp.1
  let d := q - p
  have hd : d ∈ Single.circulation G := (Single.total_eq_iff G q p).1 (hq.trans hm.2.symm)
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • d ∈ G.body b := by
    have hbox : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e, (p + t • d) e ∈ Set.Icc (0 : ℝ) 1 := by
      refine eventually_all.mpr fun e => ?_
      by_cases he : p e = 0 ∨ p e = 1
      · have he' : d e = 0 := sub_eq_zero.mpr (hf e he)
        exact Eventually.of_forall fun t => by simpa [he'] using hm.1 e
      · have hi : p e ∈ Set.Ioo (0 : ℝ) 1 := by
          obtain ⟨hl, hu⟩ := hm.1 e
          constructor <;> by_contra h <;> apply he
          · exact Or.inl (le_antisymm (not_lt.mp h) hl)
          · exact Or.inr (le_antisymm hu (not_lt.mp h))
        have hc : Continuous (fun t : ℝ => (p + t • d) e) := by fun_prop
        exact ((hc.tendsto 0).eventually (isOpen_Ioo.eventually_mem
          (by simpa using hi))).mono fun _ ht => Set.Ioo_subset_Icc_self ht
    filter_upwards [hbox] with t ht
    refine ⟨ht, Eq.trans ((Single.total_eq_iff G _ p).2 ?_) hm.2⟩
    rw [add_sub_cancel_left]
    exact (Single.circulation G).smul_mem _ hd
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hpos : p + (r / 2) • d ∈ G.body b := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have hneg : p + (-(r / 2)) • d ∈ G.body b := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have heq : p + (r / 2) • d = p := by
    apply hp.2 hpos hneg
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hz : (r / 2) • d = 0 := add_eq_left.mp heq
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by linarith))

variable {D : Finset V} {σ : V ≃ V}

/-- Choose just one edge label for each two-cycle. -/
def reps (σ : V ≃ V) : Finset V :=
  univ.filter fun v => Fintype.equivFin V v < Fintype.equivFin V (σ v)

def pairs (σ : V ≃ V) : Net V ↥(reps σ) := ⟨Subtype.val, fun i => σ i.val⟩

omit [Fintype V] [DecidableEq V] in
lemma mem_partner (hσ : PerfectMatching D σ) (v : V) : σ v ∈ D ↔ v ∈ D := by
  rw [← hσ.2, ← hσ.2, hσ.1 v, ne_comm]

omit [Fintype V] [DecidableEq V] in
lemma partner_eq (hσ : PerfectMatching D σ) (u v : V) : σ u = v ↔ u = σ v :=
  ⟨fun h => by rw [← h, hσ.1 u], fun h => by rw [h, hσ.1 v]⟩

lemma pairs_total (hσ : PerfectMatching D σ) (v : V) :
    (pairs σ).total (fun _ => 1 / 2) v = if v ∈ D then 1 / 2 else 0 := by
  let f : V → ℝ := fun u =>
    (if u = v then 1 / 2 else 0) + (if σ u = v then 1 - 1 / 2 else 0)
  change (∑ i : ↥(reps σ), f i.val) = _
  rw [sum_coe_sort (reps σ) f]
  simp only [f, partner_eq hσ _ v, sum_add_distrib, sum_ite_eq', reps, mem_filter,
    mem_univ, true_and, hσ.1 v, ← hσ.2 v]
  rcases lt_trichotomy (Fintype.equivFin V v) (Fintype.equivFin V (σ v)) with h | h | h
  · have hn : σ v ≠ v := fun he => h.ne (by rw [he])
    norm_num [h, h.not_gt, hn]
  · have he := (Fintype.equivFin V).injective h
    simp [← he]
  · have hn : σ v ≠ v := fun he => h.ne (by rw [he])
    norm_num [h, h.not_gt, hn]

omit [Fintype V] in
lemma indeg_opposite (G : Net V E) (o : E → Bool) (v : V) :
    (G.indeg o v : ℝ) + G.indeg (fun e => !(o e)) v =
      G.total (fun _ => 1 / 2) v + G.total (fun _ => 1 / 2) v := by
  have h : G.total (Single.bits o) v + G.total (Single.bits (fun e => !(o e))) v =
      G.total (fun _ => 1 / 2) v + G.total (fun _ => 1 / 2) v := by
    apply total_add
    intro e
    cases he : o e <;> norm_num [Single.bits, he]
  rw [Single.total_bits, Single.total_bits] at h
  exact h

lemma pairs_indeg (hσ : PerfectMatching D σ) (r : ↥(reps σ) → Bool) (v : V) :
    (pairs σ).indeg r v + (pairs σ).indeg r (σ v) = if v ∈ D then 1 else 0 := by
  have he : (pairs σ).indeg (fun e => !(r e)) v = (pairs σ).indeg r (σ v) := by
    unfold indeg
    congr 1
    apply filter_congr
    intro e _
    cases hr : r e <;> simp [head, pairs, hr, partner_eq hσ _ v]
  have h := indeg_opposite (pairs σ) r v
  rw [he, pairs_total hσ v, ← Nat.cast_add] at h
  by_cases hv : v ∈ D <;> simp only [hv, ↓reduceIte] <;> norm_num [hv] at h <;>
    exact_mod_cast h

/-- Orient the union with the matching. A terminal is rounded up precisely
when it does not receive a head from the matching. -/
lemma orient_with_matching (hp : p ∈ G.body b)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2)
    (hσ : PerfectMatching (terminals b) σ) :
    ∃ B, Transversal (terminals b) σ B ∧ G.Realizes (rounded b B) p := by
  have ht (v : V) : G.total p v + (pairs σ).total (fun _ => 1 / 2) v =
      (rounded b (terminals b) v : ℝ) := by
    rw [hp.2, half_formula hp hh v, pairs_total hσ v]
    by_cases hv : v ∈ terminals b <;> simp [rounded, hv]
    ring
  obtain ⟨o, r, ho, -, hor⟩ := join_orient G (pairs σ) hp.1
    (fun _ => by norm_num [Set.mem_Icc]) _ ht
  let B := (terminals b).filter fun v => (pairs σ).indeg r v = 0
  refine ⟨B, ⟨filter_subset _ _, ?_⟩, o, ?_, ho⟩
  · intro v hv
    have h := pairs_indeg hσ r v
    simp only [B, mem_filter, mem_partner hσ v, hv, true_and, ↓reduceIte] at h ⊢
    omega
  · funext v
    have h := pairs_indeg hσ r v
    have h' := hor v
    by_cases hv : v ∈ terminals b
    · simp [B, rounded, hv] at h h' ⊢
      split <;> omega
    · simp [B, rounded, hv] at h h' ⊢
      omega

omit [Fintype V] in
lemma reverse_free (hp : p ∈ G.body b) (hi : ∀ e, p e = 0 ∨ p e = 1 ∨ p e = 1 / 2)
    {o : E → Bool} (ho : Respects o p) :
    ∃ r, Respects r p ∧ (∀ e, p e = 1 / 2 → r e = !(o e)) ∧
      ∀ v, (G.indeg o v : ℝ) + G.indeg r v = b v + b v := by
  let r := fun e => if p e = 1 / 2 then !(o e) else o e
  refine ⟨r, ?_, fun e he => ite_eq_left he, ?_⟩
  · intro e
    constructor
    · intro h
      norm_num [r, h, (ho e).1 h]
    · intro h
      norm_num [r, h, (ho e).2 h]
  · intro v
    have h : G.total (Single.bits o) v + G.total (Single.bits r) v =
        G.total p v + G.total p v := by
      apply total_add
      intro e
      rcases hi e with he | he | he
      · norm_num [Single.bits, r, he, (ho e).1 he]
      · norm_num [Single.bits, r, he, (ho e).2 he]
      · cases h : o e <;> norm_num [Single.bits, r, h, he]
    rw [Single.total_bits, Single.total_bits, hp.2] at h
    exact h

lemma complement (hp : p ∈ G.body b) (hi : ∀ e, p e = 0 ∨ p e = 1 ∨ p e = 1 / 2)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2) {B : Finset V} (hB : B ⊆ terminals b)
    (h : G.Realizes (rounded b B) p) : G.Realizes (rounded b (terminals b \ B)) p := by
  obtain ⟨o, ho, hr⟩ := h
  obtain ⟨r, hr', -, hsum⟩ := reverse_free hp hi hr
  refine ⟨r, ?_, hr'⟩
  funext v
  have ht : (rounded b B v : ℝ) + rounded b (terminals b \ B) v = b v + b v := by
    rw [half_formula hp hh v]
    by_cases hv : v ∈ B
    · simp [rounded, hv, hB hv]
      ring
    · by_cases hd : v ∈ terminals b <;> simp [rounded, hv, hd]
      ring
  have h' := hsum v
  rw [ho, ← ht] at h'
  exact_mod_cast add_left_cancel h'

omit [Fintype V] in
lemma realizes_of_frozen {q : E → ℝ} {c : V → ℕ}
    (hf : ∀ e, p e = 0 ∨ p e = 1 → q e = p e) (h : G.Realizes c q) :
    G.Realizes c p := by
  obtain ⟨o, ho, hr⟩ := h
  exact ⟨o, ho, fun e => ⟨fun he => (hr e).1 ((hf e (.inl he)).trans he),
    fun he => (hr e).2 ((hf e (.inr he)).trans he)⟩⟩

end HalfMatch

open HalfMatch

/-- Half-integral totals force half-integral edge shares at every vertex. -/
theorem half_integral_vertex (hp : IsVertex (G.body b) p)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2) :
    ∀ e, p e = 0 ∨ p e = 1 ∨ p e = 1 / 2 := by
  have hm : p ∈ G.body b := hp.1
  obtain ⟨q, hq, hi, hf⟩ := exists_half_point hm (double_integral hm hh)
  rwa [← frozen_unique hp hq.2 hf]

/-- Lemma 5.2, first part, in fact for an arbitrary point of the body.
Both demands are realized with the frozen heads required by this point. -/
theorem half_match_of_mem (hp : p ∈ G.body b)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2)
    {σ : V ≃ V} (hσ : PerfectMatching (terminals b) σ) :
    ∃ B, Transversal (terminals b) σ B ∧ Transversal (terminals b) σ (terminals b \ B) ∧
      G.Realizes (rounded b B) p ∧ G.Realizes (rounded b (terminals b \ B)) p := by
  obtain ⟨q, hq, hi, hf⟩ := exists_half_point hp (double_integral hp hh)
  obtain ⟨B, hB, ho⟩ := orient_with_matching hq hh hσ
  refine ⟨B, hB, ⟨sdiff_subset, ?_⟩, realizes_of_frozen hf ho,
    realizes_of_frozen hf (complement hq hi hh hB.1 ho)⟩
  intro v hv
  simp only [mem_sdiff, mem_partner hσ v, hv, true_and, hB.2 v hv]

/-- Lemma 5.2 for a vertex and any prescribed perfect matching of the terminals. -/
theorem half_match (hp : IsVertex (G.body b) p)
    (hh : ∀ v ∈ terminals b, frac b v = 1 / 2)
    {σ : V ≃ V} (hσ : PerfectMatching (terminals b) σ) :
    ∃ B, Transversal (terminals b) σ B ∧ Transversal (terminals b) σ (terminals b \ B) ∧
      G.Realizes (rounded b B) p ∧ G.Realizes (rounded b (terminals b \ B)) p :=
  half_match_of_mem hp.1 hh hσ

/-! ### A common direction for the centered section -/

variable {o : E → Bool}

theorem centered_half_terminals (hc : G.total (fun _ => 1 / 2) = b) :
    ∀ v ∈ terminals b, frac b v = 1 / 2 := by
  intro v hv
  have hl : 0 < frac b v := (mem_filter.mp hv).2
  have hu : b v < (floorVec b v : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold frac at hl ⊢
  let k := G.indeg (fun _ => true) v + G.indeg (fun _ => false) v
  have hk : (k : ℝ) = b v + b v := by
    have h := indeg_opposite G (fun _ => true) v
    rw [hc] at h
    simp only [k, Nat.cast_add]
    exact h
  have hlo : 2 * floorVec b v < k := by
    exact_mod_cast (show 2 * (floorVec b v : ℝ) < k by linarith)
  have hhi : k < 2 * floorVec b v + 2 := by
    exact_mod_cast (show (k : ℝ) < 2 * (floorVec b v : ℝ) + 2 by linarith)
  have heq : (k : ℝ) = 2 * (floorVec b v : ℝ) + 1 := by
    exact_mod_cast (show k = 2 * floorVec b v + 1 by omega)
  linarith

/-- At a respected vertex of the centered section, reversing precisely the
frozen edges preserves the indegrees. -/
theorem centered_reverse_frozen (hc : G.total (fun _ => 1 / 2) = b)
    (hp : IsVertex (G.body b) p) (ho : Respects o p) :
    ∃ r, G.indeg r = G.indeg o ∧
      (∀ e, p e = 0 ∨ p e = 1 → r e ≠ o e) ∧ (∀ e, p e = 1 / 2 → r e = o e) := by
  have hi := half_integral_vertex hp (centered_half_terminals hc)
  obtain ⟨a, ha, hfree, hsum⟩ := reverse_free (G := G) (b := b) hp.1 hi ho
  refine ⟨fun e => !(a e), ?_, ?_, ?_⟩
  · funext v
    have h := indeg_opposite G a v
    rw [hc, ← hsum v, add_comm (G.indeg o v : ℝ)] at h
    exact_mod_cast add_left_cancel h
  · intro e he
    rcases he with h | h
    · simp [(ho e).1 h, (ha e).1 h]
    · simp [(ho e).2 h, (ha e).2 h]
  · intro e he
    simp [hfree e he]

open scoped Classical in
/-- Sum the displacements to all orientations with these indegrees. -/
def centeredDirection (G : Net V E) (o : E → Bool) : E → ℝ :=
  ∑ r ∈ Single.choices G (G.indeg o), (Single.bits r - Single.bits o)

theorem centeredDirection_mem (G : Net V E) (o : E → Bool) :
    G.centeredDirection o ∈ Single.circulation G := by
  classical
  unfold centeredDirection
  apply Submodule.sum_mem
  intro r hr
  apply (Single.total_eq_iff G _ _).1
  rw [Single.total_bits, Single.total_bits, (mem_filter.mp hr).2]

namespace HalfMatch

lemma direction_strict {r : E → Bool} (hr : G.indeg r = G.indeg o) {e : E}
    (he : r e ≠ o e) :
    (o e = false → 0 < G.centeredDirection o e) ∧
      (o e = true → G.centeredDirection o e < 0) := by
  classical
  have hm : r ∈ Single.choices G (G.indeg o) := mem_filter.mpr ⟨mem_univ _, hr⟩
  rw [centeredDirection, Finset.sum_apply]
  constructor
  · intro h
    have hre : r e = true := by simpa [h] using he
    refine sum_pos' (fun a _ => ?_) ⟨r, hm, ?_⟩
    · cases ha : a e <;> simp [Single.bits, ha, h]
    · simp [Single.bits, hre, h]
  · intro h
    have hre : r e = false := by simpa [h] using he
    refine sum_neg' (fun a _ => ?_) ⟨r, hm, ?_⟩
    · cases ha : a e <;> simp [Single.bits, ha, h]
    · simp [Single.bits, hre, h]

lemma inward (hc : G.total (fun _ => 1 / 2) = b)
    (hp : IsVertex (G.body b) p) (ho : Respects o p) (e : E) :
    (p e = 0 → 0 < G.centeredDirection o e) ∧ (p e = 1 → G.centeredDirection o e < 0) := by
  obtain ⟨r, hr, he, -⟩ := centered_reverse_frozen hc hp ho
  exact ⟨fun h => (direction_strict hr (he e (.inl h))).1 ((ho e).1 h),
    fun h => (direction_strict hr (he e (.inr h))).2 ((ho e).2 h)⟩

omit [Fintype V] in
lemma strict_interior {y : E → ℝ} (hy : ∀ e, y e ∈ Set.Ioo (0 : ℝ) 1)
    (ht : G.total y = b) : y ∈ intrinsicInterior ℝ (G.body b) := by
  have hm : y ∈ G.body b := ⟨fun e => Set.Ioo_subset_Icc_self (hy e), ht⟩
  have hs : vectorSpan ℝ (G.body b) ≤ Single.circulation G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, w, hw, rfl⟩
    exact (Single.total_eq_iff G x w).1 (hx.2.trans hw.2.symm)
  let U := Set.pi (Set.univ : Set E) (fun _ => Set.Ioo (0 : ℝ) 1)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  have hy' := subset_affineSpan ℝ _ hm
  refine mem_intrinsicInterior.mpr ⟨⟨y, hy'⟩, ?_, rfl⟩
  refine mem_interior.mpr ⟨Subtype.val ⁻¹' U, ?_, hU.preimage continuous_subtypeVal,
    fun e _ => hy e⟩
  intro z hz
  have hd := AffineSubspace.vsub_mem_direction z.property hy'
  rw [direction_affineSpan] at hd
  exact ⟨fun e => Set.Ioo_subset_Icc_self (hz e (Set.mem_univ _)),
    ((Single.total_eq_iff G z.val y).2 (hs hd)).trans ht⟩

end HalfMatch

open Filter Topology in
/-- A single positive step takes all the respected vertices to the relative interior. -/
theorem centeredDirection_step (hc : G.total (fun _ => 1 / 2) = b) (o : E → Bool) :
    ∃ t : ℝ, 0 < t ∧ ∀ p, IsVertex (G.body b) p → Respects o p →
      p + t • G.centeredDirection o ∈ intrinsicInterior ℝ (G.body b) := by
  let d := G.centeredDirection o
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e, t * d e ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) := by
    refine eventually_all.mpr fun e => ?_
    have h : Continuous (fun t : ℝ => t * d e) := by fun_prop
    exact (h.tendsto 0).eventually (isOpen_Ioo.eventually_mem (by norm_num [Set.mem_Ioo]))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htd⟩ := (hpos.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t, ht, ?_⟩
  intro x hx ho
  apply strict_interior
  · intro e
    change x e + t * d e ∈ Set.Ioo (0 : ℝ) 1
    obtain ⟨hl, hu⟩ := htd e
    rcases half_integral_vertex hx (centered_half_terminals hc) e with he | he | he
    · have h : 0 < t * d e := mul_pos ht ((inward hc hx ho e).1 he)
      constructor <;> linarith
    · have h : t * d e < 0 := mul_neg_of_pos_of_neg ht ((inward hc hx ho e).2 he)
      constructor <;> linarith
    · constructor <;> linarith
  · have hm : x ∈ G.body b := hx.1
    refine Eq.trans ((Single.total_eq_iff G _ x).2 ?_) hm.2
    rw [add_sub_cancel_left]
    exact (Single.circulation G).smul_mem _ (G.centeredDirection_mem o)

/-- The direction only depends on the orientation. No usability hypothesis is needed. -/
theorem centeredDirection_illuminatesBy (hc : G.total (fun _ => 1 / 2) = b)
    (hp : IsVertex (G.body b) p) (ho : Respects o p) :
    IlluminatesBy (G.body b) (G.centeredDirection o) p := by
  obtain ⟨t, ht, h⟩ := centeredDirection_step hc o
  exact ⟨t, ht, h p hp ho⟩

theorem centeredDirection_ne_zero (hc : G.total (fun _ => 1 / 2) = b)
    (hp : IsVertex (G.body b) p) (ho : Respects o p)
    (hf : ∃ e, p e = 0 ∨ p e = 1) : G.centeredDirection o ≠ 0 := by
  obtain ⟨e, he⟩ := hf
  intro h
  rcases he with he | he
  · exact ((inward hc hp ho e).1 he).ne' (congrFun h e)
  · exact ((inward hc hp ho e).2 he).ne (congrFun h e)

/-- A nonzero common light for every vertex respected by a fixed orientation,
provided one of these vertices has at least one frozen edge. -/
theorem centered_common_light (hc : G.total (fun _ => 1 / 2) = b)
    (hf : ∃ p, IsVertex (G.body b) p ∧ Respects o p ∧ ∃ e, p e = 0 ∨ p e = 1) :
    ∃ d : E → ℝ, d ≠ 0 ∧
      ∀ p, IsVertex (G.body b) p → Respects o p → IlluminatesBy (G.body b) d p := by
  obtain ⟨p, hp, ho, he⟩ := hf
  exact ⟨G.centeredDirection o, centeredDirection_ne_zero hc hp ho he,
    fun _ hx hr => centeredDirection_illuminatesBy hc hx hr⟩

/-- Under full range and validity the frozen-edge witness is automatic. -/
theorem Valid.centered_common_light (hv : G.Valid b) (hc : G.total (fun _ => 1 / 2) = b)
    (hp : IsVertex (G.body b) p) (ho : Respects o p) :
    ∃ d : E → ℝ, d ≠ 0 ∧
      ∀ x, IsVertex (G.body b) x → Respects o x → IlluminatesBy (G.body b) d x := by
  refine Net.centered_common_light hc ⟨p, hp, ho, ?_⟩
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hv.2.1
  obtain ⟨x, hx, hx0⟩ := (hv.2.2.2.2 e).1
  by_contra hn
  have he : x = p := frozen_unique hp hx.2 (fun i hi => (hn ⟨i, hi⟩).elim)
  exact hn ⟨e, Or.inl (he ▸ hx0)⟩

end Net
end Networks
