-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Convex.Combination

/-! # The dimension and single-demand count for network sections

Restricting edge coordinates to the incidence kernel gives a spanning family in its dual.
Choose a basis from this family. On each fibre of the vertex totals, the chosen coordinates
then determine every edge share. At equality in the count, every Boolean corner extends.
Convexity bounds the variation of each share on the whole cube, and full range fixes the
translation for the prescribed real totals.
-/

@[expose] public section

noncomputable section
namespace Networks

open Finset SlabsIllumination Module

namespace Net

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : Net V E} {b : V → ℝ}

namespace Single

/-- The linear part of the vertex totals. -/
def incidence (G : Net V E) : Matrix V E ℝ :=
  Matrix.of fun v e =>
    (if G.left e = v then 1 else 0) - (if G.right e = v then 1 else 0)

def circulation (G : Net V E) : Submodule ℝ (E → ℝ) :=
  LinearMap.ker (incidence G).mulVecLin

omit [Fintype V] in
lemma total_eq_iff (G : Net V E) (x y : E → ℝ) :
    G.total x = G.total y ↔ x - y ∈ circulation G := by
  have h : (incidence G).mulVecLin (x - y) = G.total x - G.total y := by
    funext v
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, incidence, Matrix.of_apply,
      Pi.sub_apply, total, share, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [circulation, LinearMap.mem_ker, h, sub_eq_zero]

lemma transpose_ker (h : G.Connected) [Nonempty V] :
    LinearMap.ker (incidence G).transpose.mulVecLin = Submodule.span ℝ {(1 : V → ℝ)} := by
  classical
  have he (p : V → ℝ) (e : E) :
      (incidence G).transpose.mulVecLin p e = p (G.left e) - p (G.right e) := by
    simp [Matrix.mulVec, dotProduct, incidence, sub_mul, ite_mul, sum_sub_distrib]
  ext p
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hp
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨p v, ?_⟩
    funext w
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    by_contra hne
    let S := univ.filter fun u => p v = p u
    have hS : Proper S := by
      refine ⟨⟨v, by simp [S]⟩, fun hfull => ?_⟩
      have hw : w ∈ S := hfull.symm ▸ mem_univ w
      exact hne (mem_filter.mp hw).2
    obtain ⟨e, _, hc⟩ := h S hS
    have heq := congrFun hp e
    rw [he, Pi.zero_apply, sub_eq_zero] at heq
    exact hc (by simp [S, heq])
  · rintro ⟨a, rfl⟩
    funext e
    rw [he]
    simp

lemma finrank_circulation (h : G.Connected) [Nonempty V] :
    finrank ℝ (circulation G) = G.dim := by
  have ht := (incidence G).transpose.mulVecLin.finrank_range_add_finrank_ker
  have hm := (incidence G).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, transpose_ker h,
    finrank_span_singleton (one_ne_zero : (1 : V → ℝ) ≠ 0), finrank_pi] at ht
  rw [Matrix.finrank_range_mulVecLin, finrank_pi] at hm
  unfold circulation dim
  omega

/-- A subspace of edge vectors has a coordinate system consisting of actual edges. -/
lemma coordinates (W : Submodule ℝ (E → ℝ)) {d : ℕ} (hd : finrank ℝ W = d) :
    ∃ (a : Fin d → E) (f : W ≃ₗ[ℝ] (Fin d → ℝ)), ∀ x i, f x i = x.val (a i) := by
  classical
  let L : E → Dual ℝ W := fun e => (LinearMap.proj e).comp W.subtype
  have hL : Submodule.span ℝ (Set.range L) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    obtain ⟨e, he⟩ := Function.ne_iff.mp (show z.val ≠ 0 from fun hh => hz (Subtype.ext hh))
    exact ⟨L e, ⟨e, rfl⟩, he⟩
  obtain ⟨ι, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ L
  let _ : Fintype ι := Fintype.ofInjective a ha
  let B := Basis.mk hli (hsp.trans hL).ge
  let f : W ≃ₗ[ℝ] (ι → ℝ) := (evalEquiv ℝ W).trans (B.constr ℝ).symm
  have hc : Fintype.card ι = d := by rw [← finrank_pi ℝ, ← f.finrank_eq, hd]
  let σ := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ σ, f.trans (LinearEquiv.funCongrLeft ℝ ℝ σ), ?_⟩
  intro x i
  change (B.constr ℝ).symm (evalEquiv ℝ W x) (σ i) = x.val (a (σ i))
  rw [Basis.constr_symm_apply, show B (σ i) = L (a (σ i)) from Basis.mk_apply _ _ _]
  rfl

def halfStep (x y : E → ℝ) : E → ℝ :=
  x + (1 / 2 : ℝ) • (y - x)

omit [Fintype V] in
lemma halfStep_mem {x y : E → ℝ} (hx : x ∈ G.body b) (hy : y ∈ G.body b) :
    halfStep x y ∈ G.body b := by
  constructor
  · intro e
    simp only [halfStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Set.mem_Icc]
    constructor <;> linarith [(hx.1 e).1, (hx.1 e).2, (hy.1 e).1, (hy.1 e).2]
  · refine Eq.trans ((total_eq_iff G _ x).2 ?_) hx.2
    rw [halfStep, add_sub_cancel_left]
    exact (circulation G).smul_mem _ ((total_eq_iff G y x).1 (hy.2.trans hx.2.symm))

lemma strict_point (h : G.Valid b) :
    ∃ x ∈ G.body b, ∀ e, x e ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have hf := h.2.2.2.2
  suffices H : ∀ s : Finset E, ∃ x ∈ G.body b, ∀ e ∈ s, x e ∈ Set.Ioo (0 : ℝ) 1 by
    obtain ⟨x, hx, hs⟩ := H univ
    exact ⟨x, hx, fun e => hs e (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨e⟩ := Fintype.card_pos_iff.mp h.2.1
    obtain ⟨x, hx, _⟩ := (hf e).1
    exact ⟨x, hx, by simp⟩
  | @insert e s _ ih =>
    obtain ⟨x, hx, hs⟩ := ih
    obtain ⟨⟨y, hy, hy0⟩, ⟨z, hz, hz1⟩⟩ := hf e
    have hw := halfStep_mem hy hz
    refine ⟨_, halfStep_mem hx hw, ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp only [halfStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Set.mem_Ioo,
        hy0, hz1]
      constructor <;> linarith [(hx.1 i).1, (hx.1 i).2]
    · have hwi := hw.1 i
      change x i + (1 / 2 : ℝ) * (halfStep y z i - x i) ∈ Set.Ioo (0 : ℝ) 1
      constructor <;> linarith [(hs i hi).1, (hs i hi).2, hwi.1, hwi.2]

open Filter Topology in
lemma span_body (h : G.Valid b) :
    vectorSpan ℝ (G.body b) = circulation G := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (total_eq_iff G x y).1 (hx.2.trans hy.2.symm)
  intro v hv
  obtain ⟨x, hx, hi⟩ := strict_point h
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e, (x + t • v) e ∈ Set.Ioo (0 : ℝ) 1 := by
    refine eventually_all.mpr fun e => ?_
    have hc : Continuous (fun t : ℝ => (x + t • v) e) := by fun_prop
    exact (hc.tendsto 0).eventually (isOpen_Ioo.eventually_mem (by simpa using hi e))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hmem⟩ := (hpos.and (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  have hy : x + t • v ∈ G.body b := by
    refine ⟨fun e => Set.Ioo_subset_Icc_self (hmem e), ?_⟩
    refine Eq.trans ((total_eq_iff G _ x).2 ?_) hx.2
    rw [add_sub_cancel_left]
    exact (circulation G).smul_mem _ hv
  have hdiff : (x + t • v) - x ∈ vectorSpan ℝ (G.body b) := vsub_mem_vectorSpan ℝ hy hx
  rwa [add_sub_cancel_left, Submodule.smul_mem_iff _ ht.ne'] at hdiff

lemma valid_finrank (h : G.Valid b) : finrank ℝ (circulation G) = G.dim := by
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) h.1)
  exact finrank_circulation h.2.2.2.1

end Single

open Single

/-- Full range ensures that the cube constraints do not lower the dimension. -/
theorem Valid.affineDim_body (h : G.Valid b) : affineDim (G.body b) = G.dim := by
  rw [affineDim, span_body h, valid_finrank h]

theorem Valid.one_le_dim (h : G.Valid b) : 1 ≤ G.dim := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp h.2.1
  obtain ⟨⟨x, hx, hx0⟩, ⟨y, hy, hy1⟩⟩ := h.2.2.2.2 e
  let z : circulation G := ⟨x - y, (total_eq_iff G x y).1 (hx.2.trans hy.2.symm)⟩
  have hz : z ≠ 0 := by
    intro he
    have hz' : x e - y e = 0 := congrArg (fun w : circulation G => w.val e) he
    linarith
  have : Nontrivial (circulation G) := ⟨z, 0, hz⟩
  rw [← valid_finrank h]
  exact finrank_pos

namespace Single

variable {d : ℕ} {a : Fin d → E} {f : circulation G ≃ₗ[ℝ] (Fin d → ℝ)}

/-- Solve the affine equations with the same totals as the base point x. -/
def solve (a : Fin d → E) (f : circulation G ≃ₗ[ℝ] (Fin d → ℝ)) (x : E → ℝ) :
    (Fin d → ℝ) →ᵃ[ℝ] (E → ℝ) where
  toFun u := (f.symm (u - x ∘ a)).val + x
  linear := (circulation G).subtype.comp f.symm.toLinearMap
  map_vadd' u v := by
    change (f.symm (v + u - x ∘ a)).val + x =
      (f.symm v).val + ((f.symm (u - x ∘ a)).val + x)
    rw [add_sub_assoc, map_add, Submodule.coe_add, add_assoc]

omit [Fintype V] in
lemma solve_injective (a : Fin d → E) (f : circulation G ≃ₗ[ℝ] (Fin d → ℝ)) (x : E → ℝ) :
    Function.Injective (solve a f x) := by
  intro u v he
  change (f.symm (u - x ∘ a)).val + x = (f.symm (v - x ∘ a)).val + x at he
  exact sub_left_inj.mp (f.symm.injective (Subtype.ext (add_right_cancel he)))

omit [Fintype V] in
lemma solve_total (a : Fin d → E) (f : circulation G ≃ₗ[ℝ] (Fin d → ℝ)) (x : E → ℝ)
    (u : Fin d → ℝ) : G.total (solve a f x u) = G.total x := by
  rw [total_eq_iff]
  change (f.symm (u - x ∘ a)).val + x - x ∈ circulation G
  rw [add_sub_cancel_right]
  exact (f.symm _).property

omit [Fintype V] in
lemma solve_comp (hf : ∀ x i, f x i = x.val (a i)) {x y : E → ℝ}
    (he : G.total y = G.total x) : solve a f x (y ∘ a) = y := by
  let z : circulation G := ⟨y - x, (total_eq_iff G y x).1 he⟩
  have hz : f z = y ∘ a - x ∘ a := funext fun i => hf z i
  change (f.symm (y ∘ a - x ∘ a)).val + x = y
  rw [← hz, f.symm_apply_apply]
  exact sub_add_cancel y x

def bits (o : E → Bool) : E → ℝ := fun e => if o e then 1 else 0

omit [Fintype V] in
lemma total_bits (G : Net V E) (o : E → Bool) :
    G.total (bits o) = fun v => (G.indeg o v : ℝ) := by
  funext v
  rw [indeg, ← sum_boole]
  apply sum_congr rfl
  intro e _
  cases ho : o e <;> simp [bits, share, head, ho]

omit [Fintype E] in
lemma bits_injective : Function.Injective (@bits E) := by
  intro o p he
  funext e
  have := congrFun he e
  cases ho : o e <;> cases hp : p e <;> simp_all [bits]

variable [DecidableEq E]

def choices (G : Net V E) (c : V → ℕ) : Finset (E → Bool) :=
  univ.filter fun o => G.indeg o = c

lemma choices_total {c : V → ℕ} (o p : ↥(choices G c)) :
    G.total (bits o.val) = G.total (bits p.val) := by
  rw [total_bits, total_bits, (mem_filter.mp o.property).2, (mem_filter.mp p.property).2]

lemma choices_injective (hf : ∀ x i, f x i = x.val (a i)) (c : V → ℕ) :
    Function.Injective (fun o : ↥(choices G c) => o.val ∘ a) := by
  intro o p he
  apply Subtype.ext
  apply bits_injective
  have hr : bits o.val ∘ a = bits p.val ∘ a := congrArg bits he
  rw [← solve_comp hf (choices_total o p), hr, solve_comp hf rfl]

end Single

/-- The single-demand bound, including impossible lists. -/
theorem Valid.count_le [DecidableEq E] (h : G.Valid b) (c : V → ℕ) :
    G.count c ≤ 2 ^ G.dim := by
  obtain ⟨a, f, hf⟩ := coordinates _ (valid_finrank h)
  have hc := Fintype.card_le_of_injective (fun o : ↥(choices G c) => o.val ∘ a)
    (choices_injective hf c)
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  exact hc

namespace Single

variable {d : ℕ} {a : Fin d → E} {f : circulation G ≃ₗ[ℝ] (Fin d → ℝ)}

omit [Fintype E] in
/-- A box constraint on an affine map can be checked at the Boolean corners. -/
lemma box_of_corners (F : (Fin d → ℝ) →ᵃ[ℝ] (E → ℝ))
    (hF : ∀ w : Fin d → Bool, F (bits w) ∈ Set.Icc (0 : E → ℝ) 1) :
    ∀ u ∈ unitCube d, F u ∈ Set.Icc (0 : E → ℝ) 1 := by
  classical
  let C := Set.pi Set.univ (fun _ : Fin d => ({0, 1} : Set ℝ))
  have hC : C ⊆ F ⁻¹' Set.Icc (0 : E → ℝ) 1 := by
    intro x hx
    let w : Fin d → Bool := fun i => decide (x i = 1)
    have hw : bits w = x := by
      funext i
      have hi : x i = 0 ∨ x i = 1 := hx i (Set.mem_univ _)
      rcases hi with h0 | h1
      · simp [bits, w, h0]
      · simp [bits, w, h1]
    rw [← hw]
    exact hF w
  intro u hu
  have hu' : u ∈ convexHull ℝ C := by
    apply mem_convexHull_pi
    intro i _
    rw [convexHull_pair, segment_eq_Icc zero_le_one]
    exact hu i
  exact convexHull_min hC ((convex_Icc _ _).affine_preimage F) hu'

/-- At equality, one choice of base point sends the entire cube to the edge box. -/
lemma box_of_count_eq [DecidableEq E] (hf : ∀ x i, f x i = x.val (a i))
    {c : V → ℕ} (hc : G.count c = 2 ^ d) :
    ∃ p : E → ℝ, ∀ u ∈ unitCube d, solve a f p u ∈ Set.Icc (0 : E → ℝ) 1 := by
  let r : ↥(choices G c) → Fin d → Bool := fun o => o.val ∘ a
  have hr : Function.Bijective r := by
    refine (Fintype.bijective_iff_injective_and_card r).2 ⟨choices_injective hf c, ?_⟩
    rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact hc
  obtain ⟨p, _⟩ := hr.2 (fun _ => false)
  refine ⟨bits p.val, box_of_corners _ ?_⟩
  intro w
  obtain ⟨o, rfl⟩ := hr.2 w
  change solve a f (bits p.val) (bits o.val ∘ a) ∈ Set.Icc (0 : E → ℝ) 1
  rw [solve_comp hf (choices_total o p)]
  constructor <;> intro e <;> simp [bits] <;> split <;> simp

omit [Fintype V] in
/-- Changing the totals through the base point only translates the image. -/
lemma solve_diff (a : Fin d → E) (f : circulation G ≃ₗ[ℝ] (Fin d → ℝ))
    (x p : E → ℝ) (u v : Fin d → ℝ) :
    solve a f x u - solve a f x v = solve a f p u - solve a f p v := by
  exact ((solve a f x).linear_apply_vsub u v).symm.trans ((solve a f p).linear_apply_vsub u v)

omit [Fintype V] in
/-- The endpoint witnesses at the real totals force the translated box bounds. -/
lemma cube_image (hf : ∀ x i, f x i = x.val (a i)) (hfull : FullRange (G.body b))
    {x p : E → ℝ} (hx : x ∈ G.body b)
    (hp : ∀ u ∈ unitCube d, solve a f p u ∈ Set.Icc (0 : E → ℝ) 1) :
    solve a f x '' unitCube d = G.body b := by
  have recover {y : E → ℝ} (hy : y ∈ G.body b) :
      y ∘ a ∈ unitCube d ∧ solve a f x (y ∘ a) = y :=
    ⟨fun i => hy.1 (a i), solve_comp hf (hy.2.trans hx.2.symm)⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨fun e => ?_, (solve_total a f x u).trans hx.2⟩
    have osc (v w : Fin d → ℝ) (hv : v ∈ unitCube d) (hw : w ∈ unitCube d) :
        solve a f x v e - solve a f x w e ≤ 1 := by
      have he := congrFun (solve_diff a f x p v w) e
      rw [Pi.sub_apply, Pi.sub_apply] at he
      have hv' : solve a f p v e ≤ 1 := (hp v hv).2 e
      have hw' : 0 ≤ solve a f p w e := (hp w hw).1 e
      linarith
    obtain ⟨⟨y, hy, hy0⟩, ⟨z, hz, hz1⟩⟩ := hfull e
    have lo := osc (z ∘ a) u (recover hz).1 hu
    have hi := osc u (y ∘ a) hu (recover hy).1
    rw [(recover hz).2, hz1] at lo
    rw [(recover hy).2, hy0] at hi
    constructor <;> linarith
  · intro y hy
    exact ⟨y ∘ a, recover hy⟩

end Single

/-- Equality in the single-demand count forces the real section to be an affine cube. -/
theorem Valid.isParallelotope_of_count_eq [DecidableEq E] (h : G.Valid b)
    (c : V → ℕ) (hc : G.count c = 2 ^ G.dim) : IsParallelotope (G.body b) := by
  obtain ⟨a, f, hf⟩ := coordinates _ (valid_finrank h)
  obtain ⟨p, hp⟩ := box_of_count_eq hf hc
  obtain ⟨x, hx, _⟩ := strict_point h
  unfold IsParallelotope
  rw [h.affineDim_body]
  exact ⟨solve a f x, solve_injective a f x, cube_image hf h.2.2.2.2 hx hp⟩

end Net
end Networks
