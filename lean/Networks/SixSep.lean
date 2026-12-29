-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Extensions
public import Networks.Common
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def Net.SmallComponents (G : Net V E) (b : V → ℝ) (A : Finset V) : Prop :=
  ∀ T : Finset V, T ⊆ univ \ A → T.Nonempty →
    (∀ X : Finset V, X ⊆ T → X.Nonempty → X ≠ T →
      ∃ e, G.Crosses X e ∧ G.left e ∈ T ∧ G.right e ∈ T) →
    (∑ v ∈ T, frac b v) < 1

namespace Separator

open Extensions

variable {G : Net V E} {b : V → ℝ} {A B S T I J : Finset V}
variable {F : Finset V → ℕ} {r : ℕ} {P : (V → ℕ) → Prop} {x y : V}

structure Criterion (G : Net V E) (b : V → ℝ) (F : Finset V → ℕ)
    (r : ℕ) (P : (V → ℕ) → Prop) : Prop where
  cut : Cut G b F r
  test : ∀ B : Finset V, B.card = 2 →
    (P (rounded b B) ↔ ∀ S : Finset V, Proper S →
      (∑ v ∈ S, rounded b B v) + r ≤ F S)

def Witness (b : V → ℝ) (F : Finset V → ℕ) (r : ℕ) (S : Finset V) : Prop :=
  Proper S ∧ F S = (∑ v ∈ S, floorVec b v) + r + 1

theorem floor_total (hv : G.Valid b) (hk : (∑ v, frac b v) = 2) :
    (∑ v, floorVec b v) + 2 = Fintype.card E := by
  have h : (∑ v, (floorVec b v : ℝ)) + 2 = (Fintype.card E : ℝ) := by
    simp only [frac, sum_sub_distrib, G.sum_demands hv] at hk
    linarith only [hk]
  exact_mod_cast h

theorem frac_sum_pos (hv : G.Valid b) (hx : x ∈ terminals b) (hxs : x ∈ S) :
    0 < ∑ v ∈ S, frac b v :=
  sum_pos' (fun v _ => G.frac_nonneg hv v) ⟨x, hxs, (mem_filter.mp hx).2⟩

omit [DecidableEq E] in
theorem floor_bound (H : Cut G b F r) (hs : Proper S) (n : ℕ)
    (hn : (n : ℝ) < (∑ v ∈ S, frac b v) + 1) :
    (∑ v ∈ S, floorVec b v) + r + n ≤ F S := by
  apply H.integral (g := floorVec b) hs n
  have he : err b (floorVec b) = fun v => -frac b v := by
    funext v
    simp [err, frac]
  rw [he, sum_neg_distrib]
  linarith only [hn]

theorem terminal_bound (hv : G.Valid b) (H : Cut G b F r)
    (hs : Proper S) (hx : x ∈ terminals b) (hxs : x ∈ S) :
    (∑ v ∈ S, floorVec b v) + r + 1 ≤ F S := by
  apply floor_bound H hs 1
  rw [Nat.cast_one]
  linarith only [frac_sum_pos hv hx hxs]

omit [DecidableEq E] in
theorem witness_mass (H : Cut G b F r) (hs : Witness b F r S) :
    (∑ v ∈ S, frac b v) ≤ 1 := by
  have h := H.lower S hs.1
  simp only [hs.2, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at h
  simp only [frac, sum_sub_distrib]
  linarith only [h]

theorem failed_iff (hv : G.Valid b) (H : Criterion G b F r P)
    (hb : B ⊆ terminals b) (hc : B.card = 2) :
    (¬ P (rounded b B)) ↔ ∃ S, Witness b F r S ∧ B ⊆ S := by
  rw [H.test B hc]
  constructor
  · intro hn
    obtain ⟨S, hS⟩ := not_forall.mp hn
    obtain ⟨hs, hbad⟩ := not_imp.mp hS
    rw [Net.rounded_sum] at hbad
    rcases (S ∩ B).eq_empty_or_nonempty with he | ⟨z, hz⟩
    · have hzero := floor_bound H.cut hs 0 (by
        rw [Nat.cast_zero]
        have hnn := sum_nonneg (s := S) (fun v _ => G.frac_nonneg hv v)
        linarith only [hnn])
      rw [he, card_empty] at hbad
      omega
    obtain ⟨hzS, hzB⟩ := mem_inter.mp hz
    have hl := terminal_bound hv H.cut hs (hb hzB) hzS
    have hsub : S ∩ B ⊆ B := inter_subset_right
    have hle := card_le_card hsub
    have he : S ∩ B = B := eq_of_subset_of_card_le hsub (by omega)
    exact ⟨S, ⟨hs, by omega⟩, inter_eq_right.mp he⟩
  · rintro ⟨S, ⟨hs, he⟩, hsub⟩ hp
    have h := hp S hs
    rw [Net.rounded_sum, inter_eq_right.mpr hsub, hc] at h
    omega

theorem failed_pair_iff (hv : G.Valid b) (H : Criterion G b F r P)
    (hx : x ∈ terminals b) (hy : y ∈ terminals b) (hxy : x ≠ y) :
    (¬ P (rounded b {x, y})) ↔
      ∃ S, Witness b F r S ∧ x ∈ S ∧ y ∈ S := by
  have hb : ({x, y} : Finset V) ⊆ terminals b :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  simpa only [insert_subset_iff, singleton_subset_iff] using
    failed_iff hv H hb (card_pair hxy)

theorem union_witness (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (H : Cut G b F r) (hs : Witness b F r S) (ht : Witness b F r T)
    (hx : x ∈ terminals b) (hxs : x ∈ S) (hxt : x ∈ T) :
    Witness b F r (S ∪ T) := by
  have hxi : x ∈ S ∩ T := mem_inter.mpr ⟨hxs, hxt⟩
  have hxu : x ∈ S ∪ T := mem_union_left _ hxs
  have hu : Proper (S ∪ T) := by
    refine ⟨⟨x, hxu⟩, fun he => ?_⟩
    have ha := sum_union_inter (s₁ := S) (s₂ := T) (f := frac b)
    rw [he, hk] at ha
    linarith only [ha, witness_mass H hs, witness_mass H ht,
      frac_sum_pos hv hx hxi]
  have hi : Proper (S ∩ T) := by
    refine ⟨⟨x, hxi⟩, fun he => hs.1.2 ?_⟩
    exact eq_univ_of_forall fun v =>
      (mem_inter.mp (show v ∈ S ∩ T by rw [he]; simp)).1
  refine ⟨hu, ?_⟩
  have hm := H.submod S T
  rw [hs.2, ht.2] at hm
  have h₁ := terminal_bound hv H hu hx hxu
  have h₂ := terminal_bound hv H hi hx hxi
  have ha := sum_union_inter (s₁ := S) (s₂ := T) (f := floorVec b)
  omega

omit [Fintype E] [DecidableEq E] in
theorem split_of_large (hsmall : G.SmallComponents b A)
    (ht : T ⊆ univ \ A) (hne : T.Nonempty)
    (hm : ¬ (∑ v ∈ T, frac b v) < 1) :
    ∃ I J : Finset V, I ⊂ T ∧ J ⊂ T ∧ I.Nonempty ∧ J.Nonempty ∧
      Disjoint I J ∧ Separated G I J ∧ I ∪ J = T := by
  obtain ⟨I, hi⟩ := not_forall.mp (mt (hsmall T ht hne) hm)
  obtain ⟨hsub, hi⟩ := not_imp.mp hi
  obtain ⟨hin, hi⟩ := not_imp.mp hi
  obtain ⟨hne', hno⟩ := not_imp.mp hi
  have hs : I ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩
  refine ⟨I, T \ I, hs, sdiff_ssubset hsub hin, hin,
    sdiff_nonempty.mpr hs.2, ?_, ?_, union_sdiff_of_subset hsub⟩
  · exact disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁
  · intro e
    constructor
    · intro hl hr
      obtain ⟨hrt, hri⟩ := mem_sdiff.mp hr
      exact hno ⟨e, fun h => hri (h.mp hl), hsub hl, hrt⟩
    · intro hl hr
      obtain ⟨hlt, hli⟩ := mem_sdiff.mp hl
      exact hno ⟨e, fun h => hli (h.mpr hr), hlt, hsub hr⟩

omit [DecidableEq E] in
theorem add_opposite_bounds (H : Cut G b F r)
    (ht : (∑ v, floorVec b v) + 2 = Fintype.card E)
    (hd : Disjoint I J) (hsep : Separated G I J)
    (hi : (∑ v ∈ Iᶜ, floorVec b v) + r + 2 ≤ F Iᶜ)
    (hj : (∑ v ∈ Jᶜ, floorVec b v) + r + 2 ≤ F Jᶜ) :
    (∑ v ∈ (I ∪ J)ᶜ, floorVec b v) + r + 2 ≤ F (I ∪ J)ᶜ := by
  have he := H.add_opposite hd hsep
  have hf := sum_union_inter (s₁ := Iᶜ) (s₂ := Jᶜ) (f := floorVec b)
  rw [← compl_inter, ← compl_union, disjoint_iff_inter_eq_empty.mp hd,
    compl_empty] at hf
  omega

omit [DecidableEq E] in
theorem opposite_of_small (hk : (∑ v, frac b v) = 2) (H : Cut G b F r)
    (hne : T.Nonempty) (hm : (∑ v ∈ T, frac b v) < 1) :
    (∑ v ∈ Tᶜ, floorVec b v) + r + 2 ≤ F Tᶜ := by
  have hbig : 1 < ∑ v ∈ Tᶜ, frac b v := by
    linarith only [hm, hk, sum_add_sum_compl T (frac b)]
  have hp : Proper Tᶜ := by
    refine ⟨ne_empty_iff_nonempty.mp ?_, (compl_ne_univ_iff_nonempty T).mpr hne⟩
    intro he
    rw [he, sum_empty] at hbig
    linarith only [hbig]
  apply floor_bound H hp 2
  norm_num
  linarith only [hbig]

theorem opposite_bound (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (H : Cut G b F r) (hsmall : G.SmallComponents b A) (T : Finset V) :
    T ⊆ univ \ A → T.Nonempty →
      (∑ v ∈ Tᶜ, floorVec b v) + r + 2 ≤ F Tᶜ := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht hne
    by_cases hm : (∑ v ∈ T, frac b v) < 1
    · exact opposite_of_small hk H hne hm
    obtain ⟨I, J, hi, hj, hin, hjn, hd, hsep, hu⟩ :=
      split_of_large hsmall ht hne hm
    have hi' := ih I hi (fun _ hv' => ht (hi.1 hv')) hin
    have hj' := ih J hj (fun _ hv' => ht (hj.1 hv')) hjn
    rw [← hu]
    exact add_opposite_bounds H (floor_total hv hk) hd hsep hi' hj'

theorem no_witness_contains (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (H : Cut G b F r) (hsmall : G.SmallComponents b A)
    (hs : Witness b F r S) : ¬ A ⊆ S := by
  intro ha
  have ht : Sᶜ ⊆ univ \ A := by
    intro v hv'
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_compl.mp hv') (ha h)⟩
  have hn : (Sᶜ).Nonempty :=
    ne_empty_iff_nonempty.mp (mt (compl_eq_empty_iff S).mp hs.1.2)
  have ho := opposite_bound hv hk H hsmall Sᶜ ht hn
  rw [compl_compl, hs.2] at ho
  omega

theorem failed_equivalence (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (H : Criterion G b F r P) (ha : A ⊆ terminals b) :
    Equivalence (fun x y : ↥A => x = y ∨ ¬ P (rounded b {x.val, y.val})) := by
  have hw {u v : ↥A} (huv : u ≠ v) :
      (¬ P (rounded b {u.val, v.val})) ↔
        ∃ S, Witness b F r S ∧ u.val ∈ S ∧ v.val ∈ S :=
    failed_pair_iff hv H (ha u.property) (ha v.property)
      (fun h => huv (Subtype.ext h))
  constructor
  · intro x
    exact Or.inl rfl
  · intro x y h
    rcases h with he | hn
    · exact Or.inl he.symm
    · right
      rw [Finset.pair_comm]
      exact hn
  · intro x y z hxy hyz
    by_cases exy : x = y
    · subst y
      exact hyz
    by_cases eyz : y = z
    · subst z
      exact hxy
    by_cases exz : x = z
    · exact Or.inl exz
    obtain ⟨S, hs, hxs, hys⟩ := (hw exy).mp (Or.resolve_left hxy exy)
    obtain ⟨T, ht, hyt, hzt⟩ := (hw eyz).mp (Or.resolve_left hyz eyz)
    have hu := union_witness hv hk H.cut hs ht (ha y.property) hys hyt
    exact Or.inr ((hw exz).mpr
      ⟨S ∪ T, hu, mem_union_left _ hxs, mem_union_right _ hzt⟩)

theorem exists_pair (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (H : Criterion G b F r P) (ha : A ⊆ terminals b) (hcard : 2 ≤ A.card)
    (hsmall : G.SmallComponents b A) :
    ∃ x y : ↥A, x ≠ y ∧ P (rounded b {x.val, y.val}) := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hcard
  by_contra hn
  have hbad (z : V) (hz : z ∈ A) (hxz : x ≠ z) :
      ∃ S, Witness b F r S ∧ x ∈ S ∧ z ∈ S := by
    apply (failed_pair_iff hv H (ha hx) (ha hz) hxz).mp
    intro hp
    exact hn ⟨⟨x, hx⟩, ⟨z, hz⟩, fun h => hxz (congrArg Subtype.val h), hp⟩
  obtain ⟨S₀, hs₀, hx₀, _⟩ := hbad y hy hxy
  let C := (univ : Finset (Finset V)).filter fun S =>
    Witness b F r S ∧ x ∈ S
  have hc : C.Nonempty :=
    ⟨S₀, mem_filter.mpr ⟨mem_univ _, hs₀, hx₀⟩⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image C card hc
  obtain ⟨hs, hxs⟩ := (mem_filter.mp hS).2
  apply no_witness_contains hv hk H.cut hsmall hs
  intro z hz
  by_cases he : x = z
  · rwa [← he]
  obtain ⟨T, ht, hxt, hzt⟩ := hbad z hz he
  have hu : S ∪ T ∈ C := mem_filter.mpr
    ⟨mem_univ _, union_witness hv hk H.cut hs ht (ha hx) hxs hxt,
      mem_union_left _ hxs⟩
  have heq : S = S ∪ T :=
    eq_of_subset_of_card_le subset_union_left (hmax _ hu)
  rw [heq]
  exact mem_union_right _ hzt

theorem usable_criterion (hv : G.Valid b) :
    Criterion G b G.capacity 1 G.Usable := by
  refine ⟨capacity_cut G (G.cut_lower hv), ?_⟩
  intro B _
  constructor
  · intro h S hs
    exact h S hs
  · intro h S hs
    exact h S hs

theorem realizes_criterion (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    {p : E → ℝ} (hp : p ∈ G.body b) :
    Criterion G b (G.allowed p) 0 (fun c => G.Realizes c p) := by
  have H := allowed_cut G p (G.allowed_lower hp)
  refine ⟨H, ?_⟩
  intro B hB
  have ht := G.rounded_total (B := B) hv (by simpa [hB] using hk)
  rw [G.hall (rounded b B) p ht]
  constructor
  · intro h S _
    simpa only [Nat.add_zero] using h S
  · intro h S
    by_cases he : S = ∅
    · simp [he]
    by_cases hu : S = univ
    · simp [hu, ht, H.full]
    simpa only [Nat.add_zero] using h S ⟨ne_empty_iff_nonempty.mp he, hu⟩

end Separator

namespace Net

open Separator

variable {G : Net V E} {b : V → ℝ} {A : Finset V}

theorem separator (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (ha : A ⊆ terminals b) (hcard : 2 ≤ A.card)
    (hsmall : G.SmallComponents b A) :
    (Equivalence (fun x y : ↥A =>
        x = y ∨ ¬ G.Usable (rounded b {x.val, y.val})) ∧
      ∃ x y : ↥A, x ≠ y ∧ G.Usable (rounded b {x.val, y.val})) ∧
    ∀ p ∈ G.body b,
      Equivalence (fun x y : ↥A =>
        x = y ∨ ¬ G.Realizes (rounded b {x.val, y.val}) p) ∧
      ∃ x y : ↥A, x ≠ y ∧ G.Realizes (rounded b {x.val, y.val}) p := by
  constructor
  · have H := usable_criterion hv
    exact ⟨failed_equivalence hv hk H ha, exists_pair hv hk H ha hcard hsmall⟩
  · intro p hp
    have H := realizes_criterion hv hk hp
    exact ⟨failed_equivalence hv hk H ha, exists_pair hv hk H ha hcard hsmall⟩

theorem separator_connected (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (ha : A ⊆ terminals b) (hcard : 2 ≤ A.card)
    (hsmall : G.SmallComponents b A)
    (U : Finset ↥A) (hu : Proper U) :
    ∃ x y : ↥A, x ∈ U ∧ y ∉ U ∧ G.Usable (rounded b {x.val, y.val}) := by
  obtain ⟨he, x, y, hxy, hgood⟩ := (separator hv hk ha hcard hsmall).1
  obtain ⟨u, hu'⟩ := hu.1
  have hne : (Uᶜ).Nonempty :=
    ne_empty_iff_nonempty.mp (mt (compl_eq_empty_iff U).mp hu.2)
  obtain ⟨w, hw⟩ := hne
  have hw' := mem_compl.mp hw
  by_contra hn
  have hcut (v z : ↥A) (hv' : v ∈ U) (hz : z ∉ U) :
      v = z ∨ ¬ G.Usable (rounded b {v.val, z.val}) :=
    Or.inr fun hp => hn ⟨v, z, hv', hz, hp⟩
  have hall (v : ↥A) :
      u = v ∨ ¬ G.Usable (rounded b {u.val, v.val}) := by
    by_cases hv' : v ∈ U
    · exact he.trans (hcut u w hu' hw') (he.symm (hcut v w hv' hw'))
    · exact hcut u v hu' hv'
  have hr := he.trans (he.symm (hall x)) (hall y)
  exact (Or.resolve_left hr hxy) hgood

theorem separator_cover {D : Type}
    (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (ha : A ⊆ terminals b) (hcard : 2 ≤ A.card)
    (hsmall : G.SmallComponents b A)
    (K : Net (↥A) D) {L : Finset D} (hc : K.Connects L)
    {p : E → ℝ} (hp : p ∈ G.body b) :
    ∃ e ∈ L, G.Realizes (rounded b {(K.left e).val, (K.right e).val}) p := by
  classical
  obtain ⟨he, x, y, hxy, hgood⟩ := (separator hv hk ha hcard hsmall).2 p hp
  let R (u v : ↥A) : Prop :=
    u = v ∨ ¬ G.Realizes (rounded b {u.val, v.val}) p
  have hR : Equivalence R := he
  let U := univ.filter (R x)
  have hm (v : ↥A) : v ∈ U ↔ R x v := by
    simp only [U, mem_filter, mem_univ, true_and]
  have hy : y ∉ U := by
    intro h
    have h' : x = y ∨ ¬ G.Realizes (rounded b {x.val, y.val}) p := (hm y).mp h
    exact (Or.resolve_left h' hxy) hgood
  have hu : Proper U :=
    ⟨⟨x, (hm x).mpr (hR.refl x)⟩, fun h => hy (h.symm ▸ mem_univ y)⟩
  obtain ⟨e, heL, hcross⟩ := hc U hu
  refine ⟨e, heL, ?_⟩
  by_contra hn
  have hr : R (K.left e) (K.right e) := Or.inr hn
  exact hcross ⟨fun hl => (hm _).mpr (hR.trans ((hm _).mp hl) hr),
    fun hr' => (hm _).mpr (hR.trans ((hm _).mp hr') (hR.symm hr))⟩

theorem separator_tree {D : Type}
    (hv : G.Valid b) (hk : (∑ v, frac b v) = 2)
    (ha : A ⊆ terminals b) (hcard : 2 ≤ A.card)
    (hsmall : G.SmallComponents b A)
    (K : Net (↥A) D) {L : Finset D} (ht : K.Tree L) :
    ∀ p ∈ G.body b,
      ∃ e ∈ L, G.Realizes (rounded b {(K.left e).val, (K.right e).val}) p := by
  intro p hp
  exact separator_cover hv hk ha hcard hsmall K ht.1 hp

end Net
end Networks
