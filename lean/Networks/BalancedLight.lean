-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.MatchDefs
public import Networks.HalfMatch
public import Networks.Vertex
public import Networks.Hall
public import Networks.Common
public import SlabsIllumination.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Analysis.Convex.KreinMilman

@[expose] public section

noncomputable section
open Finset
namespace Networks

set_option autoImplicit false

open SlabsIllumination

namespace Net

variable {V E I : Type} [DecidableEq V] [Fintype E] [Fintype I]
variable {G : Net V E} {M : Net V I} {b : V → ℝ}

namespace Balanced

variable {D B : Finset V} {σ : V ≃ V}

lemma mem_matching_iff (hm : M.Matching D) (v : V) :
    v ∈ D ↔ ∃ u : I × Bool, M.ports u = v := by
  rw [← hm.2]
  simp only [mem_image, mem_univ, true_and]

lemma left_mem (hm : M.Matching D) (i : I) : M.left i ∈ D :=
  (mem_matching_iff hm _).2 ⟨(i, true), rfl⟩

/-- Exchange the two ports of each edge and fix every unmatched vertex. -/
lemma exists_partner (hm : M.Matching D) :
    ∃ σ : V ≃ V, PerfectMatching D σ ∧ ∀ i, σ (M.left i) = M.right i := by
  let rev : I × Bool → I × Bool := fun u => (u.1, !(u.2))
  let f : V → V := Function.extend M.ports (M.ports ∘ rev) id
  have hf (u : I × Bool) : f (M.ports u) = M.ports (rev u) :=
    hm.1.extend_apply (M.ports ∘ rev) id u
  have hout (v : V) (hv : v ∉ D) : f v = v :=
    Function.extend_apply' (f := M.ports) (M.ports ∘ rev) id v
      (fun h => hv ((mem_matching_iff hm v).2 h))
  have hinv : Function.Involutive f := by
    intro v
    by_cases hv : v ∈ D
    · obtain ⟨⟨i, t⟩, rfl⟩ := (mem_matching_iff hm v).1 hv
      rw [hf, hf]
      cases t <;> rfl
    · simp only [hout v hv]
  refine ⟨⟨f, f, hinv, hinv⟩, ⟨hinv, ?_⟩, fun i => hf (i, true)⟩
  intro v
  change f v ≠ v ↔ v ∈ D
  constructor
  · intro h
    by_contra hn
    exact h (hout v hn)
  · intro hv
    obtain ⟨⟨i, t⟩, rfl⟩ := (mem_matching_iff hm v).1 hv
    rw [hf]
    intro he
    have h := hm.1 he
    cases t <;> simp [rev] at h

/-- A port receives a head precisely when its own edge selects it. -/
lemma indeg_port (hm : M.Matching D) (r : I → Bool) (i : I) (t : Bool) :
    M.indeg r (M.ports (i, t)) = if r i = t then 1 else 0 := by
  classical
  change (univ.filter fun j : I => M.ports (j, r j) = M.ports (i, t)).card = _
  rw [Finset.card_filter, Fintype.sum_eq_single i]
  · by_cases ht : r i = t
    · simp [ht]
    · have hn : M.ports (i, r i) ≠ M.ports (i, t) :=
        fun h => ht (congrArg Prod.snd (hm.1 h))
      simp [hn, ht]
  · intro j hji
    exact if_neg fun he => hji (congrArg Prod.fst (hm.1 he))

lemma indeg_injective (hm : M.Matching D) : Function.Injective M.indeg := by
  intro r s h
  funext i
  have he := congrFun h (M.ports (i, s i))
  by_contra hn
  simp [indeg_port hm, hn] at he

/-- Supply the missing unit at the end outside the transversal. -/
def supply (M : Net V I) (B : Finset V) (i : I) : Bool :=
  decide (M.left i ∉ B)

lemma supply_port (hm : M.Matching D)
    (hs : ∀ i, σ (M.left i) = M.right i) (hB : Transversal D σ B)
    (i : I) (t : Bool) :
    supply M B i = t ↔ M.ports (i, t) ∉ B := by
  cases t
  · simpa [supply, ports, hs i] using hB.2 (M.left i) (left_mem hm i)
  · simp [supply, ports]

lemma supply_indeg (hm : M.Matching D)
    (hs : ∀ i, σ (M.left i) = M.right i) (hB : Transversal D σ B)
    (v : V) :
    M.indeg (supply M B) v = if v ∈ D \ B then 1 else 0 := by
  by_cases hv : v ∈ D
  · obtain ⟨⟨i, t⟩, rfl⟩ := (mem_matching_iff hm v).1 hv
    rw [indeg_port hm]
    simp only [supply_port hm hs hB, mem_sdiff, hv, true_and]
  · have hn (i : I) : M.head (supply M B) i ≠ v := by
      intro he
      exact hv ((mem_matching_iff hm v).2 ⟨(i, supply M B i), he⟩)
    simp [indeg, hn, hv]

lemma join_indeg (G : Net V E) (M : Net V I) (o : E → Bool) (r : I → Bool)
    (v : V) :
    (HalfMatch.join G M).indeg (Sum.elim o r) v = G.indeg o v + M.indeg r v := by
  simp only [indeg, Finset.card_filter, Fintype.sum_sum_type] <;> rfl

lemma convex_body (G : Net V E) (b : V → ℝ) : Convex ℝ (G.body b) := by
  intro x hx y hy a c ha hc hac
  constructor
  · intro e
    exact (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1) (hx.1 e) (hy.1 e) ha hc hac
  · refine Eq.trans ((Single.total_eq_iff G _ y).2 ?_) hy.2
    have he : a • x + c • y - y = a • (x - y) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_assoc, ← add_smul,
        add_comm c a, hac, one_smul]
    rw [he]
    exact (Single.circulation G).smul_mem _
      ((Single.total_eq_iff G x y).1 (hx.2.trans hy.2.symm))

variable [Fintype V]

lemma supply_total (hm : M.Matching (terminals b))
    (hs : ∀ i, σ (M.left i) = M.right i)
    (hB : Transversal (terminals b) σ B)
    {o : E → Bool} (ho : G.indeg o = rounded b B) :
    (HalfMatch.join G M).indeg (Sum.elim o (supply M B)) =
      rounded b (terminals b) := by
  funext v
  rw [join_indeg, ho, supply_indeg hm hs hB]
  by_cases hv : v ∈ B
  · simp [rounded, hv, hB.1 hv]
  · simp [rounded, hv]

/-- Every transversal orientation has exactly one extension to the ceiling demand. -/
lemma extension_iff (hm : M.Matching (terminals b))
    (hs : ∀ i, σ (M.left i) = M.right i)
    (hB : Transversal (terminals b) σ B)
    {o : E → Bool} (ho : G.indeg o = rounded b B) (r : I → Bool) :
    (HalfMatch.join G M).indeg (Sum.elim o r) = rounded b (terminals b) ↔
      r = supply M B := by
  rw [← supply_total hm hs hB ho]
  constructor
  · intro h
    apply indeg_injective hm
    funext v
    have he := congrFun h v
    rw [join_indeg, join_indeg] at he
    exact Nat.add_left_cancel he
  · rintro rfl
    rfl

lemma exists_unique_extension (hm : M.Matching (terminals b))
    (hs : ∀ i, σ (M.left i) = M.right i)
    (hB : Transversal (terminals b) σ B)
    {o : E → Bool} (ho : G.indeg o = rounded b B) :
    ∃! r : I → Bool,
      (HalfMatch.join G M).indeg (Sum.elim o r) = rounded b (terminals b) := by
  exact ⟨supply M B, supply_total hm hs hB ho,
    fun r hr => (extension_iff hm hs hB ho r).1 hr⟩

/-- Either prescribed direction of a distinguished matching edge is compatible
with a respecting extension at every vertex. -/
lemma vertex_extension (hc : G.total (fun _ => 1 / 2) = b)
    (hm : M.Matching (terminals b)) (i : I) (t : Bool)
    {p : E → ℝ} (hp : IsVertex (G.body b) p) :
    ∃ a : E ⊕ I → Bool, (HalfMatch.join G M).indeg a = rounded b (terminals b) ∧
      a (Sum.inr i) = t ∧ Respects (a ∘ Sum.inl) p := by
  obtain ⟨σ, hσ, hs⟩ := exists_partner hm
  obtain ⟨B, hB, hC, ⟨o, ho, hr⟩, ⟨o', ho', hr'⟩⟩ :=
    half_match hp (centered_half_terminals hc) hσ
  by_cases ht : supply M B i = t
  · exact ⟨Sum.elim o (supply M B), supply_total hm hs hB ho, ht, hr⟩
  · have hi := left_mem hm i
    have ht' : supply M (terminals b \ B) i = t := by
      cases t <;> by_cases h : M.left i ∈ B <;>
        simp [supply, hi, h] at ht ⊢
    exact ⟨Sum.elim o' (supply M (terminals b \ B)),
      supply_total hm hs hC ho', ht', hr'⟩

/-- Half-integrality gives a finite set of extreme points. -/
lemma finite_vertices (hc : G.total (fun _ => 1 / 2) = b) :
    (Set.extremePoints ℝ (G.body b)).Finite := by
  have hvals : ({0, 1, 1 / 2} : Set ℝ).Finite :=
    ((Set.finite_singleton (1 / 2 : ℝ)).insert 1).insert 0
  have hbox :
      (Set.pi (Set.univ : Set E) (fun _ => ({0, 1, 1 / 2} : Set ℝ))).Finite :=
    Set.Finite.pi (fun _ => hvals)
  apply hbox.subset
  intro p hp e _
  exact half_integral_vertex (G := G) (b := b) hp (centered_half_terminals hc) e

lemma centered_hull (hc : G.total (fun _ => 1 / 2) = b) :
    G.body b = convexHull ℝ (Set.extremePoints ℝ (G.body b)) := by
  have hclosed := ((finite_vertices hc).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hkm := closure_convexHull_extremePoints (G.isCompact_body b) (convex_body G b)
  rw [hclosed.closure_eq] at hkm
  exact hkm.symm

/-- Discard indices respecting no vertex and choose one common light for each
remaining index. The convex hull of the vertices is illuminated by these lights. -/
lemma illumination_le_cover {A : Type} (hv : G.Valid b)
    (hc : G.total (fun _ => 1 / 2) = b) (L : Finset A) (f : A → E → Bool)
    (hL : ∀ p, IsVertex (G.body b) p → ∃ a ∈ L, Respects (f a) p) :
    illuminationNumber (G.body b) ≤ L.card := by
  classical
  let U := L.filter fun a => ∃ p, IsVertex (G.body b) p ∧ Respects (f a) p
  have cover (p : E → ℝ) (hp : IsVertex (G.body b) p) :
      ∃ a ∈ U, Respects (f a) p := by
    obtain ⟨a, ha, hr⟩ := hL p hp
    exact ⟨a, mem_filter.mpr ⟨ha, p, hp, hr⟩, hr⟩
  have light (a : A) (ha : a ∈ U) :
      ∃ d : E → ℝ, d ≠ 0 ∧
        ∀ p, IsVertex (G.body b) p → Respects (f a) p →
          IlluminatesBy (G.body b) d p := by
    obtain ⟨p, hp, hr⟩ := (mem_filter.mp ha).2
    exact hv.centered_common_light hc hp hr
  choose! d hd using light
  obtain ⟨p, hp⟩ :=
    (G.isCompact_body b).extremePoints_nonempty (G.valid_nonempty hv)
  obtain ⟨a, ha, -⟩ := cover p hp
  have hne : U.Nonempty := ⟨a, ha⟩
  have hcard : U.card ≤ L.card := card_le_card (filter_subset _ _)
  refine (illuminationNumber_le_of_illuminates_body
    (K := G.body b) (V := U.image d) ?_ (hne.image d)).trans
      (card_image_le.trans hcard)
  apply illuminates_of_convexHull (G.isCompact_body b).isClosed (centered_hull hc)
  intro q hq
  obtain ⟨j, hj, hr⟩ := cover q hq
  exact ⟨d j, mem_image_of_mem d hj, (hd j hj).2 q hq hr⟩

variable [DecidableEq E] [DecidableEq I]

/-- Each of the two classes obtained by fixing one matching bit covers all vertices. -/
lemma illumination_le_slice (hv : G.Valid b)
    (hc : G.total (fun _ => 1 / 2) = b)
    (hm : M.Matching (terminals b)) (i : I) (t : Bool) :
    illuminationNumber (G.body b) ≤
      ((Single.choices (HalfMatch.join G M) (rounded b (terminals b))).filter
        fun a => a (Sum.inr i) = t).card := by
  refine illumination_le_cover hv hc _
    (fun a : E ⊕ I → Bool => a ∘ Sum.inl) ?_
  intro p hp
  obtain ⟨a, ha, ht, hr⟩ := vertex_extension hc hm i t hp
  refine ⟨a, ?_, hr⟩
  simp only [Single.choices, mem_filter, mem_univ, true_and]
  exact ⟨ha, ht⟩

end Balanced

variable [Fintype V] [DecidableEq E] [DecidableEq I] [Nonempty I]

/-- Inequality (3) with the explicit ceiling demand on the joined network.
The two directions of one matching edge partition the counted orientations,
and each part supplies an illuminating family. -/
theorem Valid.twice_illumination_le_join_count (hv : G.Valid b)
    (hc : G.total (fun _ => 1 / 2) = b)
    (M : Net V I) (hm : M.Matching (terminals b)) :
    2 * illuminationNumber (G.body b) ≤
      (HalfMatch.join G M).count (rounded b (terminals b)) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let L := Single.choices (HalfMatch.join G M) (rounded b (terminals b))
  have hsplit := Finset.card_filter_add_card_filter_not (s := L)
    (fun a => a (Sum.inr i) = true)
  have heq : (L.filter fun a => ¬ a (Sum.inr i) = true) =
      L.filter (fun a => a (Sum.inr i) = false) := by
    apply filter_congr
    intro a _
    cases a (Sum.inr i) <;> simp
  rw [heq] at hsplit
  change 2 * illuminationNumber (G.body b) ≤ L.card
  rw [two_mul]
  exact (Nat.add_le_add (Balanced.illumination_le_slice hv hc hm i true)
    (Balanced.illumination_le_slice hv hc hm i false)).trans hsplit.le

theorem Valid.centered_matching_bound (hv : G.Valid b)
    (hc : G.total (fun _ => 1 / 2) = b)
    (M : Net V I) (hm : M.Matching (terminals b)) :
    ∃ c : V → ℕ, 2 * SlabsIllumination.illuminationNumber (G.body b) ≤
      (Net.HalfMatch.join G M).count c :=
  ⟨rounded b (terminals b), hv.twice_illumination_le_join_count hc M hm⟩

end Net
end Networks
