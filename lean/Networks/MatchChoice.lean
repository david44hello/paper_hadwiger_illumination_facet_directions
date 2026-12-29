-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

namespace Net

variable {V E : Type}

section InternalEdges

variable [DecidableEq V] {G : Net V E}

private theorem crosses_insert {U : Finset V} {e : E} (he : G.Crosses U e) :
    ∃ v : V, v ∉ U ∧ G.left e ∈ insert v U ∧ G.right e ∈ insert v U := by
  by_cases hl : G.left e ∈ U
  · have hr : G.right e ∉ U := fun hr => he (iff_of_true hl hr)
    exact ⟨G.right e, hr, mem_insert_of_mem hl, mem_insert_self _ _⟩
  · have hr : G.right e ∈ U := by
      by_contra hr
      exact he (iff_of_false hl hr)
    exact ⟨G.left e, hl, mem_insert_self _ _, mem_insert_of_mem hr⟩

/-- A nonempty set of vertices contains strictly fewer tree edges than vertices.
Adding the outside endpoint of a crossing edge increases the internal edge count. -/
theorem Tree.card_internal_lt [Fintype V] {T : Finset E}
    (hT : G.Tree T) {S : Finset V} (hS : S.Nonempty) :
    (T.filter fun e => G.left e ∈ S ∧ G.right e ∈ S).card < S.card := by
  revert hS
  refine S.strongDownwardInductionOn ?_ S.card_le_univ
  intro U ih _ hU
  by_cases hu : U = univ
  · refine lt_of_le_of_lt (card_le_card (filter_subset _ _)) ?_
    rw [hu, card_univ]
    exact hT.2.le
  obtain ⟨e, he, hc⟩ := hT.1 U ⟨hU, hu⟩
  obtain ⟨v, hv, hl, hr⟩ := crosses_insert hc
  have hi := ih (card_le_univ (insert v U)) (ssubset_insert hv) (insert_nonempty _ _)
  rw [card_insert_of_notMem hv] at hi
  refine lt_of_lt_of_le (card_lt_card ?_) (Nat.le_of_lt_succ hi)
  constructor
  · intro f hf
    obtain ⟨hf, hfl, hfr⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hf, mem_insert_of_mem hfl, mem_insert_of_mem hfr⟩
  · intro h
    have hm := (mem_filter.mp (h (mem_filter.mpr ⟨he, hl, hr⟩))).2
    exact hc (iff_of_true hm.1 hm.2)

end InternalEdges

private abbrev Labeling (k : ℕ) (S : Finset V) :=
  (Fin k × Bool) ≃ ↥S

variable {k : ℕ} {S : Finset V}

private def fromLabeling (q : Labeling k S) : Net V (Fin k) :=
  ⟨fun i => (q (i, true)).val, fun i => (q (i, false)).val⟩

private theorem ports_fromLabeling (q : Labeling k S) (a : Fin k × Bool) :
    (fromLabeling q).ports a = (q a).val := by
  rcases a with ⟨i, b⟩
  cases b <;> rfl

private theorem matching_fromLabeling [DecidableEq V] (q : Labeling k S) :
    (fromLabeling q).Matching S := by
  constructor
  · intro a b h
    simp only [ports_fromLabeling] at h
    exact q.injective (Subtype.ext h)
  · ext v
    constructor
    · intro hv
      obtain ⟨a, _, rfl⟩ := mem_image.mp hv
      rw [ports_fromLabeling]
      exact (q a).property
    · intro hv
      refine mem_image.mpr ⟨q.symm ⟨v, hv⟩, mem_univ _, ?_⟩
      rw [ports_fromLabeling, q.apply_symm_apply]

private def partner (q : Labeling k S) (x : ↥S) : ↥S :=
  q ((q.symm x).1, Bool.not (q.symm x).2)

private theorem partner_ne (q : Labeling k S) (x : ↥S) :
    partner q x ≠ x := by
  obtain ⟨⟨i, b⟩, rfl⟩ := q.surjective x
  unfold partner
  rw [q.symm_apply_apply]
  intro h
  have hb := congrArg Prod.snd (q.injective h)
  cases b <;> simp at hb

private theorem paired_iff_partner (q : Labeling k S) (x y : ↥S) :
    (fromLabeling q).Paired x.val y.val ↔ partner q x = y := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · have hx : q (i, true) = x := Subtype.ext hi.1
      rw [partner, ← hx, q.symm_apply_apply]
      exact Subtype.ext hi.2
    · have hx : q (i, false) = x := Subtype.ext hi.2
      rw [partner, ← hx, q.symm_apply_apply]
      exact Subtype.ext hi.1
  · intro h
    subst y
    obtain ⟨⟨i, b⟩, rfl⟩ := q.surjective x
    rw [partner, q.symm_apply_apply]
    cases b
    · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩

private def pairWeight (q : Labeling k S) (u v : V) : ℝ := by
  classical
  exact if (fromLabeling q).Paired u v then 1 else 0

private theorem pairWeight_mem {q : Labeling k S} {u v : V}
    (h : pairWeight q u v ≠ 0) : u ∈ S ∧ v ∈ S := by
  have hp : (fromLabeling q).Paired u v := by
    by_contra hn
    exact h (by rw [pairWeight, ite_eq_right hn])
  obtain ⟨i, hi | hi⟩ := hp
  · rw [← hi.1, ← hi.2]
    exact ⟨(q (i, true)).property, (q (i, false)).property⟩
  · rw [← hi.1, ← hi.2]
    exact ⟨(q (i, false)).property, (q (i, true)).property⟩

section PairCounting

variable [DecidableEq V]

private theorem pairWeight_eq (q : Labeling k S) (x y : ↥S) :
    pairWeight q x.val y.val = if partner q x = y then 1 else 0 := by
  classical
  unfold pairWeight
  exact if_congr (paired_iff_partner q x y) rfl rfl

private theorem sum_pairWeight_erase (q : Labeling k S) (x : ↥S) :
    (∑ y ∈ univ.erase x, pairWeight q x.val y.val) = 1 := by
  have hm : partner q x ∈ univ.erase x :=
    mem_erase.mpr ⟨partner_ne q x, mem_univ _⟩
  calc
    _ = ∑ y ∈ univ.erase x, if partner q x = y then (1 : ℝ) else 0 :=
      sum_congr rfl fun y _ => pairWeight_eq q x y
    _ = 1 := sum_ite_eq_of_mem _ _ (fun _ => (1 : ℝ)) hm

/-- Swapping two possible partners fixes the first terminal and exchanges
the corresponding families of labelings. -/
private theorem sum_pairWeight_swap (k : ℕ) (x y z : ↥S)
    (hxy : x ≠ y) (hxz : x ≠ z) :
    (∑ q : Labeling k S, pairWeight q x.val y.val) =
      ∑ q : Labeling k S, pairWeight q x.val z.val := by
  refine Fintype.sum_equiv
    ((Equiv.refl (Fin k × Bool)).equivCongr (Equiv.swap y z)) _ _ ?_
  intro q
  change pairWeight q x.val y.val =
    pairWeight (q.trans (Equiv.swap y z)) x.val z.val
  rw [pairWeight_eq, pairWeight_eq]
  refine if_congr ?_ rfl rfl
  unfold partner
  rw [Equiv.symm_trans_apply, Equiv.symm_swap,
    Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.trans_apply,
    Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

/-- Each distinct pair occurs in a fraction `1 / (S.card - 1)` of the labelings. -/
private theorem sum_pairWeight (k : ℕ) (x y : ↥S) (hxy : x ≠ y) :
    ((S.card - 1 : ℕ) : ℝ) * (∑ q : Labeling k S, pairWeight q x.val y.val) =
      (Fintype.card (Labeling k S) : ℝ) := by
  calc
    _ = ∑ _z ∈ univ.erase x, ∑ q : Labeling k S, pairWeight q x.val y.val := by
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ x),
        card_univ, Fintype.card_coe]
    _ = ∑ z ∈ univ.erase x, ∑ q : Labeling k S, pairWeight q x.val z.val := by
      refine sum_congr rfl fun z hz => ?_
      exact sum_pairWeight_swap k x y z hxy (mem_erase.mp hz).1.symm
    _ = ∑ _q : Labeling k S, (1 : ℝ) := by
      rw [Finset.sum_comm]
      exact sum_congr rfl fun q _ => sum_pairWeight_erase q x
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, mul_one]

private theorem loopCount_eq_pairWeight (G : Net V E) (T : Finset E)
    (q : Labeling k S) :
    (G.loopCount (fromLabeling q) T : ℝ) =
      ∑ e ∈ T.filter (fun e => G.left e ∈ S ∧ G.right e ∈ S),
        pairWeight q (G.left e) (G.right e) := by
  classical
  calc
    _ = ∑ e ∈ T, pairWeight q (G.left e) (G.right e) := by
      unfold loopCount pairWeight
      rw [Finset.natCast_card_filter]
    _ = _ := by
      symm
      apply Finset.sum_filter_of_ne
      intro e _ he
      exact pairWeight_mem he

/-- The average loop count of each tree is at most one. -/
private theorem sum_loopCount_le [Fintype V] (G : Net V E) (hG : G.Loopless)
    (S : Finset V) (k : ℕ) (hS : 1 < S.card) (T : Finset E) (hT : G.Tree T) :
    (∑ q : Labeling k S, (G.loopCount (fromLabeling q) T : ℝ)) ≤
      (Fintype.card (Labeling k S) : ℝ) := by
  let A := T.filter fun e => G.left e ∈ S ∧ G.right e ∈ S
  have hne : S.Nonempty := card_pos.mp (lt_trans Nat.zero_lt_one hS)
  have hA : A.card ≤ S.card - 1 :=
    Nat.le_sub_one_of_lt (Tree.card_internal_lt hT hne)
  have hd : 0 < ((S.card - 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hS)
  refine le_of_mul_le_mul_left ?_ hd
  simp only [loopCount_eq_pairWeight]
  rw [Finset.sum_comm, Finset.mul_sum]
  calc
    _ = ∑ _e ∈ A, (Fintype.card (Labeling k S) : ℝ) := by
      refine sum_congr rfl fun e he => ?_
      have hi : G.left e ∈ S ∧ G.right e ∈ S := (mem_filter.mp he).2
      exact sum_pairWeight (S := S) k ⟨G.left e, hi.1⟩ ⟨G.right e, hi.2⟩
        (fun h => hG e (congrArg Subtype.val h))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) (Nat.cast_nonneg _)

end PairCounting

private theorem exists_weighted_le {A B : Type} [Fintype A] [Fintype B]
    (a₀ : A) (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (f : A → B → ℝ)
    (hf : ∀ b, w b ≠ 0 → (∑ a, f a b) ≤ (Fintype.card A : ℝ)) :
    ∃ a, (∑ b, w b * f a b) ≤ ∑ b, w b := by
  have h : (∑ a : A, ∑ b, w b * f a b) ≤ ∑ _a : A, ∑ b, w b := by
    calc
      _ = ∑ b, ∑ a, w b * f a b := Finset.sum_comm
      _ ≤ ∑ b, w b * (Fintype.card A : ℝ) := by
        refine sum_le_sum fun b _ => ?_
        rw [← Finset.mul_sum]
        by_cases hb : w b = 0
        · rw [hb, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hf b hb) (hw b)
      _ = _ := by
        rw [← Finset.sum_mul, sum_const, nsmul_eq_mul, card_univ, mul_comm]
  have ha : (univ : Finset A).Nonempty := ⟨a₀, mem_univ _⟩
  obtain ⟨a, _, hab⟩ := Finset.exists_le_of_sum_le ha h
  exact ⟨a, hab⟩

/-- A matching of the terminals with weighted tree loop count at most four. -/
theorem exists_matching_loopCount_le [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : Net V E) (hG : G.Loopless)
    (S : Finset V) (k : ℕ) (hk : 1 ≤ k) (hS : S.card = 2 * k)
    (w : Finset E → ℝ) (hw : ∀ T, 0 ≤ w T)
    (ht : ∀ T, w T ≠ 0 → G.Tree T) (h4 : (∑ T, w T) = 4) :
    ∃ M : Net V (Fin k), M.Matching S ∧
      (∑ T, w T * (G.loopCount M T : ℝ)) ≤ 4 := by
  have hs : 1 < S.card := by omega
  have hc : Fintype.card (Fin k × Bool) = Fintype.card ↥S := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe, hS, Nat.mul_comm]
  let q₀ : Labeling k S := Fintype.equivOfCardEq hc
  obtain ⟨q, hq⟩ := exists_weighted_le q₀ w hw
    (fun q T => (G.loopCount (fromLabeling q) T : ℝ))
    (fun T h => sum_loopCount_le G hG S k hs T (ht T h))
  rw [h4] at hq
  exact ⟨fromLabeling q, matching_fromLabeling q, hq⟩

end Net
end Networks
