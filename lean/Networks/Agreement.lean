-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.SDiff

/-!
# The balanced demand maximizes the orientation count

The agreement subgraph argument is due to Csikvári–Imolay.

We record indegree minus outdegree as an integer vector. Reversing the
second orientation in a pair of equal imbalance turns their disagreement
subgraph into the agreement subgraph of the complementary pair.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Finset

namespace Networks
namespace Net

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Net V E)
variable {s t a b : Finset E}

/-- The unit vector at a vertex. -/
def endpointUnit (u v : V) : ℤ := if u = v then 1 else 0

/-- The contribution to indegree minus outdegree when the left end is chosen. -/
def edgeDelta (e : E) (v : V) : ℤ :=
  endpointUnit (G.left e) v - endpointUnit (G.right e) v

/-- The mask `s` specifies the edges, and membership in `a` chooses the left end. -/
def imbalance (s a : Finset E) (v : V) : ℤ :=
  ∑ e ∈ s, if e ∈ a then G.edgeDelta e v else -G.edgeDelta e v

lemma imbalance_empty : G.imbalance ∅ ∅ = 0 := by
  funext v
  simp [imbalance]

lemma imbalance_congr (h : ∀ e ∈ s, e ∈ a ↔ e ∈ b) :
    G.imbalance s a = G.imbalance s b := by
  funext v
  unfold imbalance
  refine Finset.sum_congr rfl ?_
  intro e he
  simp only [h e he]

lemma imbalance_reverse (s a : Finset E) :
    G.imbalance s (s \ a) = -G.imbalance s a := by
  funext v
  rw [Pi.neg_apply]
  unfold imbalance
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro e he
  by_cases ha : e ∈ a <;> simp [he, ha]

lemma imbalance_split (ht : t ⊆ s) (a : Finset E) (v : V) :
    G.imbalance (s \ t) a v + G.imbalance t a v = G.imbalance s a v := by
  unfold imbalance
  exact Finset.sum_sdiff ht

lemma imbalance_union (ht : t ⊆ s) (ha : a ⊆ t) (hb : b ⊆ s \ t) :
    G.imbalance s (a ∪ b) = G.imbalance (s \ t) b + G.imbalance t a := by
  have h₁ : G.imbalance t (a ∪ b) = G.imbalance t a := by
    apply G.imbalance_congr
    intro e he
    have hn : e ∉ b := fun h => (mem_sdiff.mp (hb h)).2 he
    simp [hn]
  have h₂ : G.imbalance (s \ t) (a ∪ b) = G.imbalance (s \ t) b := by
    apply G.imbalance_congr
    intro e he
    have hn : e ∉ a := fun h => (mem_sdiff.mp he).2 (ha h)
    simp [hn]
  funext v
  rw [Pi.add_apply, ← h₁, ← h₂]
  exact (G.imbalance_split ht (a ∪ b) v).symm

/-- Every orientation of the mask has even imbalance at every vertex. -/
def EvenMask (s : Finset E) : Prop :=
  ∀ a ⊆ s, ∀ v, ∃ k : ℤ, G.imbalance s a v = 2 * k

lemma evenMask_sdiff (hs : G.EvenMask s) (ht : t ⊆ s)
    (ha : a ⊆ t) (hz : G.imbalance t a = 0) :
    G.EvenMask (s \ t) := by
  intro b hb v
  have h := G.imbalance_union ht ha hb
  rw [hz, add_zero] at h
  rw [← h]
  exact hs (a ∪ b) (union_subset (ha.trans ht) (hb.trans sdiff_subset)) v

/-! ## Existence of a balanced orientation -/

/-- A partial orientation with at most two unmatched endpoints. -/
def AlmostBalanced (t : Finset E) : Prop :=
  ∃ a ⊆ t, ∃ u w : V, ∀ v,
    G.imbalance t a v = endpointUnit u v - endpointUnit w v

private lemma imbalance_insert_left {e : E} (he : e ∉ t) (v : V) :
    G.imbalance (insert e t) (insert e a) v =
      G.edgeDelta e v + G.imbalance t a v := by
  have h : G.imbalance t (insert e a) = G.imbalance t a := by
    apply G.imbalance_congr
    intro f hf
    have hne : f ≠ e := by
      rintro rfl
      exact he hf
    simp [hne]
  rw [← h]
  unfold imbalance
  rw [Finset.sum_insert he, ite_eq_left (mem_insert_self e a)]

private lemma imbalance_insert_right {e : E} (he : e ∉ t)
    (ha : a ⊆ t) (v : V) :
    G.imbalance (insert e t) a v =
      -G.edgeDelta e v + G.imbalance t a v := by
  have hn : e ∉ a := fun h => he (ha h)
  unfold imbalance
  rw [Finset.sum_insert he, ite_eq_right hn]

private lemma almostBalanced_insert {u w : V} {e : E} (ha : a ⊆ t)
    (hx : ∀ v, G.imbalance t a v = endpointUnit u v - endpointUnit w v)
    (he : e ∉ t) (hi : G.left e = w ∨ G.right e = w) :
    G.AlmostBalanced (insert e t) := by
  rcases hi with hl | hr
  · refine ⟨insert e a, insert_subset_insert e ha, u, G.right e, ?_⟩
    intro v
    rw [G.imbalance_insert_left he, hx v, edgeDelta, hl]
    omega
  · refine ⟨a, ha.trans (subset_insert e t), u, G.left e, ?_⟩
    intro v
    rw [G.imbalance_insert_right he ha, hx v, edgeDelta, hr]
    omega

private lemma maximal_almostBalanced (hne : s.Nonempty) :
    ∃ t ⊆ s, G.AlmostBalanced t ∧
      ∀ e ∈ s \ t, ¬G.AlmostBalanced (insert e t) := by
  classical
  obtain ⟨e, _⟩ := hne
  let A := s.powerset.filter G.AlmostBalanced
  have h₀ : (∅ : Finset E) ∈ A := by
    refine mem_filter.mpr ⟨empty_mem_powerset s, ∅, empty_subset _,
      G.left e, G.left e, ?_⟩
    intro v
    simp [imbalance]
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image A Finset.card ⟨∅, h₀⟩
  obtain ⟨htp, hpath⟩ := mem_filter.mp ht
  have hts := mem_powerset.mp htp
  refine ⟨t, hts, hpath, ?_⟩
  intro f hf hnew
  obtain ⟨hfs, hft⟩ := mem_sdiff.mp hf
  have hi : insert f t ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hfs hts), hnew⟩
  exact (not_le_of_gt (card_lt_card (ssubset_insert hft))) (hmax _ hi)

private lemma maximal_endpoints_eq {u w : V}
    (hs : G.EvenMask s) (ht : t ⊆ s) (ha : a ⊆ t)
    (hx : ∀ v, G.imbalance t a v = endpointUnit u v - endpointUnit w v)
    (hm : ∀ e ∈ s \ t, ¬G.AlmostBalanced (insert e t)) :
    u = w := by
  by_contra hne
  have hz : G.imbalance (s \ t) a w = 0 := by
    unfold imbalance
    refine Finset.sum_eq_zero ?_
    intro e he
    have hi : ¬(G.left e = w ∨ G.right e = w) := fun h =>
      hm e he (G.almostBalanced_insert ha hx (mem_sdiff.mp he).2 h)
    obtain ⟨hl, hr⟩ := not_or.mp hi
    simp [edgeDelta, endpointUnit, hl, hr]
  have hw : G.imbalance t a w = -1 := by
    rw [hx w]
    simp [endpointUnit, hne]
  obtain ⟨k, hk⟩ := hs a (ha.trans ht) w
  have hsum := G.imbalance_split ht a w
  rw [hz, hw, hk] at hsum
  omega

/-- An even mask admits a balanced orientation, including when it is empty. -/
theorem exists_balanced_mask (hs : G.EvenMask s) :
    ∃ a ⊆ s, G.imbalance s a = 0 := by
  by_cases he : s = ∅
  · subst s
    exact ⟨∅, empty_subset _, G.imbalance_empty⟩
  obtain ⟨t, ht, hp, hm⟩ :=
    G.maximal_almostBalanced (Finset.ne_empty_iff_nonempty.mp he)
  obtain ⟨a, ha, u, w, hx⟩ := hp
  have huw := G.maximal_endpoints_eq hs ht ha hx hm
  have hz : G.imbalance t a = 0 := by
    funext v
    simp only [hx v, huw, sub_self, Pi.zero_apply]
  have hst : s ⊆ t := by
    intro f hf
    by_contra hft
    apply hm f (mem_sdiff.mpr ⟨hf, hft⟩)
    refine G.almostBalanced_insert (u := G.left f) (w := G.left f)
      ha ?_ hft (Or.inl rfl)
    intro v
    simp [hz]
  have hts := Finset.Subset.antisymm ht hst
  refine ⟨a, ha.trans ht, ?_⟩
  rw [← hts]
  exact hz

/-! ## Masked counts and the agreement recurrence -/

variable [Fintype V]

/-- Orientations of a mask with prescribed indegree minus outdegree. -/
def maskedOrientations (s : Finset E) (z : V → ℤ) : Finset (Finset E) :=
  s.powerset.filter fun a => G.imbalance s a = z

def maskedCount (s : Finset E) (z : V → ℤ) : ℕ :=
  (G.maskedOrientations s z).card

lemma mem_maskedOrientations {z : V → ℤ} :
    a ∈ G.maskedOrientations s z ↔ a ⊆ s ∧ G.imbalance s a = z := by
  rw [maskedOrientations, mem_filter, mem_powerset]

lemma maskedCount_empty : G.maskedCount ∅ 0 = 1 := by
  unfold maskedCount maskedOrientations
  rw [powerset_empty, filter_singleton, ite_eq_left G.imbalance_empty, card_singleton]

lemma maskedCount_zero_pos (hs : G.EvenMask s) :
    0 < G.maskedCount s 0 := by
  obtain ⟨a, ha, hz⟩ := G.exists_balanced_mask hs
  exact card_pos.mpr ⟨a, G.mem_maskedOrientations.mpr ⟨ha, hz⟩⟩

/-- The agreement edges after reversing the second orientation. -/
def differingEdges (p : Finset E × Finset E) : Finset E :=
  (p.1 \ p.2) ∪ (p.2 \ p.1)

/-- The fiber of the agreement mask among pairs of equal imbalance. -/
def agreementPairs (s t : Finset E) (z : V → ℤ) :
    Finset (Finset E × Finset E) :=
  (G.maskedOrientations s z ×ˢ G.maskedOrientations s z).filter
    fun p => differingEdges p = t

private lemma differingEdges_join (ha : a ⊆ t) (hb : b ⊆ s \ t) :
    differingEdges (a ∪ b, (t \ a) ∪ b) = t := by
  apply Finset.ext
  intro e
  by_cases he : e ∈ t
  · have hn : e ∉ b := fun h => (mem_sdiff.mp (hb h)).2 he
    by_cases h : e ∈ a <;> simp [differingEdges, he, hn, h]
  · have hn : e ∉ a := fun h => he (ha h)
    by_cases h : e ∈ b <;> simp [differingEdges, he, hn, h]

private lemma split_join (ha : a ⊆ t) (hb : b ⊆ s \ t) :
    ((a ∪ b) ∩ t, (a ∪ b) \ t) = (a, b) := by
  have hd : Disjoint b t := (Finset.subset_sdiff.mp hb).2
  rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr ha,
    Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.union_empty,
    Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr ha,
    Finset.sdiff_eq_self_of_disjoint hd, Finset.empty_union]

private lemma join_split {x y : Finset E} (hf : differingEdges (x, y) = t) :
    ((x ∩ t) ∪ (x \ t), (t \ (x ∩ t)) ∪ (x \ t)) = (x, y) := by
  have h : (t \ (x ∩ t)) ∪ (x \ t) = y := by
    rw [← hf]
    apply Finset.ext
    intro e
    by_cases hx : e ∈ x <;> by_cases hy : e ∈ y <;>
      simp [differingEdges, hx, hy]
  rw [h, Finset.union_comm, Finset.sdiff_union_inter]

omit [Fintype V] in
/-- The two imbalances coincide precisely when the reversed part is balanced. -/
private lemma imbalance_pair_iff (ht : t ⊆ s) (ha : a ⊆ t)
    (hb : b ⊆ s \ t) (z : V → ℤ) :
    G.imbalance s (a ∪ b) = z ∧ G.imbalance s ((t \ a) ∪ b) = z ↔
      G.imbalance t a = 0 ∧ G.imbalance (s \ t) b = z := by
  rw [G.imbalance_union ht ha hb,
    G.imbalance_union ht (show t \ a ⊆ t from sdiff_subset) hb,
    G.imbalance_reverse]
  constructor
  · rintro ⟨hx, hy⟩
    have hz : G.imbalance t a = 0 := by
      funext v
      have h₁ : G.imbalance (s \ t) b v + G.imbalance t a v = z v :=
        congrFun hx v
      have h₂ : G.imbalance (s \ t) b v + -(G.imbalance t a v) = z v :=
        congrFun hy v
      change G.imbalance t a v = 0
      omega
    exact ⟨hz, by simpa only [hz, add_zero] using hx⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma join_mem_iff (ht : t ⊆ s) (ha : a ⊆ t)
    (hb : b ⊆ s \ t) (z : V → ℤ) :
    (a ∪ b, (t \ a) ∪ b) ∈ G.agreementPairs s t z ↔
      (a, b) ∈ G.maskedOrientations t 0 ×ˢ G.maskedOrientations (s \ t) z := by
  have hbs : b ⊆ s := hb.trans sdiff_subset
  have hx : a ∪ b ⊆ s := union_subset (ha.trans ht) hbs
  have hy : (t \ a) ∪ b ⊆ s :=
    union_subset (Finset.Subset.trans sdiff_subset ht) hbs
  simp only [agreementPairs, mem_filter, mem_product, G.mem_maskedOrientations,
    hx, hy, ha, hb, differingEdges_join ha hb, true_and, and_true]
  exact G.imbalance_pair_iff ht ha hb z

private lemma split_mem {x y : Finset E} {z : V → ℤ} (ht : t ⊆ s)
    (hp : (x, y) ∈ G.agreementPairs s t z) :
    (x ∩ t, x \ t) ∈
      G.maskedOrientations t 0 ×ˢ G.maskedOrientations (s \ t) z := by
  unfold agreementPairs at hp
  have hf := (mem_filter.mp hp).2
  have hxy := (mem_filter.mp hp).1
  have hx : x ⊆ s :=
    (G.mem_maskedOrientations.mp (mem_product.mp hxy).1).1
  have ha : x ∩ t ⊆ t := inter_subset_right
  have hb : x \ t ⊆ s \ t := Finset.sdiff_subset_sdiff_left t hx
  apply (G.join_mem_iff ht ha hb z).mp
  rw [join_split hf]
  exact hp

/-- For fixed agreement edges, the two remaining choices are independent. -/
theorem card_agreementPairs (ht : t ⊆ s) (z : V → ℤ) :
    (G.agreementPairs s t z).card =
      G.maskedCount t 0 * G.maskedCount (s \ t) z := by
  unfold maskedCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij'
    (fun p _ => (p.1 ∪ p.2, (t \ p.1) ∪ p.2))
    (fun p _ => (p.1 ∩ t, p.1 \ t)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact (G.join_mem_iff ht (G.mem_maskedOrientations.mp ha).1
      (G.mem_maskedOrientations.mp hb).1 z).mpr hp
  · rintro ⟨x, y⟩ hp
    exact G.split_mem ht hp
  · rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact split_join (G.mem_maskedOrientations.mp ha).1
      (G.mem_maskedOrientations.mp hb).1
  · rintro ⟨x, y⟩ hp
    unfold agreementPairs at hp
    exact join_split (mem_filter.mp hp).2

/-- The Csikvári–Imolay agreement identity in imbalance coordinates.
Masks with no balanced orientation contribute zero. -/
theorem maskedCount_square (s : Finset E) (z : V → ℤ) :
    G.maskedCount s z * G.maskedCount s z =
      ∑ t ∈ s.powerset, G.maskedCount t 0 * G.maskedCount (s \ t) z := by
  let A := G.maskedOrientations s z
  have h : ∀ p ∈ A ×ˢ A, differingEdges p ∈ s.powerset := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have hxs : p.1 ⊆ s := (G.mem_maskedOrientations.mp hx).1
    have hys : p.2 ⊆ s := (G.mem_maskedOrientations.mp hy).1
    apply mem_powerset.mpr
    unfold differingEdges
    exact union_subset (Finset.Subset.trans sdiff_subset hxs)
      (Finset.Subset.trans sdiff_subset hys)
  calc
    G.maskedCount s z * G.maskedCount s z = (A ×ˢ A).card :=
      (Finset.card_product A A).symm
    _ = ∑ t ∈ s.powerset, ((A ×ˢ A).filter fun p => differingEdges p = t).card :=
      Finset.card_eq_sum_card_fiberwise (f := differingEdges) h
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      exact G.card_agreementPairs (mem_powerset.mp ht) z

/-- Separate the empty agreement mask before applying induction. -/
theorem maskedCount_recurrence (s : Finset E) (z : V → ℤ) :
    G.maskedCount s z * G.maskedCount s z =
      G.maskedCount s z +
        ∑ t ∈ s.powerset.erase ∅,
          G.maskedCount t 0 * G.maskedCount (s \ t) z := by
  rw [G.maskedCount_square,
    ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s),
    G.maskedCount_empty, Finset.sdiff_empty, one_mul]

/-! ## Induction over the edge mask -/

private lemma count_le_of_squares {x y m n : ℕ} (hy : 0 < y)
    (hx : x * x = x + m) (hy' : y * y = y + n) (hmn : m ≤ n) :
    x ≤ y := by
  by_contra h
  have hlt : y < x := by omega
  have h₁ := Nat.mul_le_mul_left x (show y + 1 ≤ x by omega)
  rw [Nat.mul_add, Nat.mul_one] at h₁
  have h₂ : y * y < x * y := Nat.mul_lt_mul_of_pos_right hlt hy
  omega

private lemma evenMask_sdiff_of_count (hs : G.EvenMask s) (ht : t ⊆ s)
    (h : G.maskedCount t 0 ≠ 0) :
    G.EvenMask (s \ t) := by
  have hp : 0 < (G.maskedOrientations t 0).card := Nat.pos_of_ne_zero h
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
  obtain ⟨hat, hz⟩ := G.mem_maskedOrientations.mp ha
  exact G.evenMask_sdiff hs ht hat hz

/-- On every even mask the zero imbalance has maximum count. -/
theorem maskedCount_le_balanced (z : V → ℤ) (hs : G.EvenMask s) :
    G.maskedCount s z ≤ G.maskedCount s 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    refine count_le_of_squares (G.maskedCount_zero_pos hs)
      (G.maskedCount_recurrence s z) (G.maskedCount_recurrence s 0) ?_
    refine Finset.sum_le_sum ?_
    intro t ht
    obtain ⟨hne, hp⟩ := Finset.mem_erase.mp ht
    have hts := Finset.mem_powerset.mp hp
    by_cases hz : G.maskedCount t 0 = 0
    · simp [hz]
    have he := G.evenMask_sdiff_of_count hs hts hz
    have hlt : s \ t ⊂ s :=
      Finset.sdiff_ssubset hts (Finset.ne_empty_iff_nonempty.mp hne)
    exact Nat.mul_le_mul_left _ (ih (s \ t) hlt he)

/-! ## Conversion to the orientation count of the full network -/

variable [Fintype E]

/-- The bit orientation associated to a set of left choices. -/
def orientationOfMask (a : Finset E) (e : E) : Bool :=
  decide (e ∈ a)

/-- The set of left choices of a bit orientation. -/
def leftMask (o : E → Bool) : Finset E :=
  univ.filter fun e => o e = true

lemma orientationOfMask_leftMask (o : E → Bool) :
    orientationOfMask (leftMask o) = o := by
  funext e
  cases h : o e <;> simp [orientationOfMask, leftMask, h]

lemma leftMask_orientationOfMask (a : Finset E) :
    leftMask (orientationOfMask a) = a := by
  apply Finset.ext
  intro e
  simp [leftMask, orientationOfMask]

/-- Twice the demand minus the degree, with loops counted twice in the degree. -/
def centeredDemand (c : V → ℕ) (v : V) : ℤ :=
  2 * (c v : ℤ) -
    (((univ.filter fun e => G.left e = v).card : ℤ) +
      ((univ.filter fun e => G.right e = v).card : ℤ))

omit [DecidableEq E] [Fintype V] in
lemma centeredDemand_injective : Function.Injective G.centeredDemand := by
  intro c d h
  funext v
  have hv := congrFun h v
  unfold centeredDemand at hv
  omega

omit [Fintype V] [Fintype E] in
private lemma edgeDelta_centered (a : Finset E) (e : E) (v : V) :
    (if e ∈ a then G.edgeDelta e v else -G.edgeDelta e v) =
      2 * endpointUnit (G.head (orientationOfMask a) e) v -
        (endpointUnit (G.left e) v + endpointUnit (G.right e) v) := by
  by_cases he : e ∈ a
  · have hh : G.head (orientationOfMask a) e = G.left e := by
      simp [Net.head, orientationOfMask, he]
    rw [ite_eq_left he, hh, edgeDelta]
    omega
  · have hh : G.head (orientationOfMask a) e = G.right e := by
      simp [Net.head, orientationOfMask, he]
    rw [ite_eq_right he, hh, edgeDelta]
    omega

lemma imbalance_univ (a : Finset E) :
    G.imbalance univ a = G.centeredDemand (G.indeg (orientationOfMask a)) := by
  funext v
  unfold imbalance centeredDemand indeg
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter,
    Finset.natCast_card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro e _
  exact G.edgeDelta_centered a e v

/-- The two descriptions of the orientation count agree for every demand. -/
theorem count_eq_maskedCount (c : V → ℕ) :
    G.count c = G.maskedCount univ (G.centeredDemand c) := by
  unfold count maskedCount
  refine Finset.card_bij'
    (fun o _ => leftMask o) (fun a _ => orientationOfMask a) ?_ ?_ ?_ ?_
  · intro o ho
    refine G.mem_maskedOrientations.mpr ⟨subset_univ _, ?_⟩
    rw [G.imbalance_univ, orientationOfMask_leftMask]
    exact congrArg G.centeredDemand (mem_filter.mp ho).2
  · intro a ha
    have h := (G.mem_maskedOrientations.mp ha).2
    rw [G.imbalance_univ] at h
    exact mem_filter.mpr ⟨mem_univ _, G.centeredDemand_injective h⟩
  · intro o _
    exact orientationOfMask_leftMask o
  · intro a _
    exact leftMask_orientationOfMask a

omit [DecidableEq E] [Fintype V] in
lemma centeredDemand_eq_zero (d : V → ℕ)
    (hd : ∀ v, 2 * d v =
      (univ.filter fun e => G.left e = v).card +
      (univ.filter fun e => G.right e = v).card) :
    G.centeredDemand d = 0 := by
  funext v
  have hv := hd v
  change G.centeredDemand d v = 0
  unfold centeredDemand
  omega

lemma evenMask_univ_of_balanced (d : V → ℕ)
    (hd : ∀ v, 2 * d v =
      (univ.filter fun e => G.left e = v).card +
      (univ.filter fun e => G.right e = v).card) :
    G.EvenMask univ := by
  intro a _ v
  refine ⟨(G.indeg (orientationOfMask a) v : ℤ) - d v, ?_⟩
  rw [G.imbalance_univ]
  have hv := hd v
  unfold centeredDemand
  omega

/-- The balanced demand maximizes the number of orientations of any
finite multigraph of even degrees. Parallel edges and loops are allowed. -/
theorem count_le_balanced (c d : V → ℕ)
    (hd : ∀ v, 2 * d v =
      (univ.filter fun e => G.left e = v).card +
      (univ.filter fun e => G.right e = v).card) :
    G.count c ≤ G.count d := by
  rw [G.count_eq_maskedCount c, G.count_eq_maskedCount d,
    G.centeredDemand_eq_zero d hd]
  exact G.maskedCount_le_balanced (G.centeredDemand c)
    (G.evenMask_univ_of_balanced d hd)

end Net
end Networks
