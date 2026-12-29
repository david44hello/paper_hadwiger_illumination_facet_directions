-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import SlabsIllumination.Basic

/-! # Common illuminating directions from usable orientations

For each edge, apply Hall's criterion with just that edge frozen in reverse.
The sum of the changes of the resulting orientations gives a direction that
preserves totals and points strictly inward at every frozen coordinate.
-/

@[expose] public section

noncomputable section

namespace Networks
namespace Net

open Finset SlabsIllumination

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {G : Net V E} {b : V → ℝ} {o : E → Bool}

private theorem light_sum_indeg (G : Net V E) (o : E → Bool) :
    (∑ v, G.indeg o v) = Fintype.card E := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f := G.head o) (t := univ)
    (fun _ _ => mem_univ _)).symm

private theorem light_allowed_univ (G : Net V E) (x : E → ℝ) :
    G.allowed x univ = Fintype.card E := by
  unfold allowed
  rw [filter_true_of_mem, card_univ]
  intro e _
  by_cases h : x e = 0
  · exact Or.inr ⟨mem_univ _, by simp [h]⟩
  · exact Or.inl ⟨mem_univ _, h⟩

omit [Fintype V] in
private theorem light_capacity_le (G : Net V E) (e : E) (x : E → ℝ)
    (hx : ∀ f, f ≠ e → x f ≠ 0 ∧ x f ≠ 1) (S : Finset V) :
    G.capacity S ≤ G.allowed x S + 1 := by
  classical
  unfold capacity allowed
  refine le_trans (card_le_card ?_) (card_insert_le e _)
  intro f hf
  by_cases he : f = e
  · exact mem_insert.mpr (.inl he)
  refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  exact ((mem_filter.mp hf).2).imp (fun h => ⟨h, (hx f he).1⟩)
    (fun h => ⟨h, (hx f he).2⟩)

variable (hall : ∀ (c : V → ℕ) (x : E → ℝ), (∑ v, c v) = Fintype.card E →
  (G.Realizes c x ↔ ∀ S : Finset V, (∑ v ∈ S, c v) ≤ G.allowed x S))

include hall in
private theorem light_reverse_edge (hu : G.Usable (G.indeg o)) (e : E) :
    ∃ p : E → Bool, G.indeg p = G.indeg o ∧ p e ≠ o e := by
  classical
  -- The midpoint leaves every other edge free. This test vector need not have totals b.
  let x : E → ℝ := fun f => if f = e then (if o e then 0 else 1) else 1 / 2
  have hx : ∀ f, f ≠ e → x f ≠ 0 ∧ x f ≠ 1 := by
    intro f h
    norm_num [x, h]
  have hr : G.Realizes (G.indeg o) x := by
    apply (hall _ _ (light_sum_indeg G o)).2
    intro S
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    by_cases htop : S = univ
    · rw [htop, light_sum_indeg, light_allowed_univ]
    have hs := hu S ⟨h, htop⟩
    have hc := light_capacity_le G e x hx S
    omega
  obtain ⟨p, hp, hpx⟩ := hr
  refine ⟨p, hp, ?_⟩
  cases h : o e with
  | false => simp [(hpx e).2 (by simp [x, h])]
  | true => simp [(hpx e).1 (by simp [x, h])]

/-- The affine map of vertex totals, with signed incidence as its linear part. -/
private def lightTotals (G : Net V E) : (E → ℝ) →ᵃ[ℝ] (V → ℝ) where
  toFun := G.total
  linear :=
    { toFun := fun x v => ∑ e, ((if G.left e = v then x e else 0) -
          (if G.right e = v then x e else 0))
      map_add' := by
        intro x y
        funext v
        simp only [Pi.add_apply, ← sum_add_distrib]
        apply sum_congr rfl
        intro e _
        split_ifs <;> ring
      map_smul' := by
        intro r x
        funext v
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
        apply sum_congr rfl
        intro e _
        split_ifs <;> ring }
  map_vadd' := by
    intro x y
    funext v
    simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, total, share,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring

private def lightCorner (o : E → Bool) : E → ℝ := fun e => if o e then 1 else 0

omit [Fintype V] in
private theorem lightTotals_corner (G : Net V E) (o : E → Bool) :
    G.lightTotals (lightCorner o) = fun v => (G.indeg o v : ℝ) := by
  funext v
  change G.total (lightCorner o) v = (G.indeg o v : ℝ)
  rw [total, indeg, natCast_card_filter]
  apply sum_congr rfl
  intro e _
  cases h : o e <;> simp [share, lightCorner, head, h]

include hall in
private theorem light_direction (hu : G.Usable (G.indeg o)) :
    ∃ d : E → ℝ, G.lightTotals.linear d = 0 ∧
      ∀ e, (o e = false → 0 < d e) ∧ (o e = true → d e < 0) := by
  choose p hp hflip using light_reverse_edge hall hu
  refine ⟨∑ e, (lightCorner (p e) - lightCorner o), ?_, ?_⟩
  · rw [map_sum]
    apply sum_eq_zero
    intro e _
    change G.lightTotals.linear (lightCorner (p e) -ᵥ lightCorner o) = 0
    rw [AffineMap.linear_apply_vsub, lightTotals_corner, lightTotals_corner, hp e, vsub_self]
  · intro e
    rw [Finset.sum_apply]
    constructor
    · intro he
      have hpe : p e e = true := by simpa [he] using hflip e
      refine sum_pos' (fun f _ => ?_) ⟨e, mem_univ _, ?_⟩
      · cases h : p f e <;> simp [lightCorner, h, he]
      · simp [lightCorner, hpe, he]
    · intro he
      have hpe : p e e = false := by simpa [he] using hflip e
      refine sum_neg' (fun f _ => ?_) ⟨e, mem_univ _, ?_⟩
      · cases h : p f e <;> simp [lightCorner, h, he]
      · simp [lightCorner, hpe, he]

omit [Fintype V] in
private theorem light_strict_interior {y : E → ℝ}
    (hy : ∀ e, y e ∈ Set.Ioo (0 : ℝ) 1) (ht : G.total y = b) :
    y ∈ intrinsicInterior ℝ (G.body b) := by
  have hmem : y ∈ G.body b := ⟨fun e => Set.Ioo_subset_Icc_self (hy e), ht⟩
  have hconst : (G.body b).EqOn G.lightTotals (AffineMap.const ℝ (E → ℝ) b) :=
    fun _ hx => hx.2
  let U := Set.pi (Set.univ : Set E) (fun _ => Set.Ioo (0 : ℝ) 1)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)
  refine mem_intrinsicInterior.mpr ⟨⟨y, subset_affineSpan ℝ _ hmem⟩, ?_, rfl⟩
  refine mem_interior.mpr ⟨Subtype.val ⁻¹' U, ?_, hU.preimage continuous_subtypeVal,
    fun e _ => hy e⟩
  intro z hz
  exact ⟨fun e => Set.Ioo_subset_Icc_self (hz e (Set.mem_univ _)),
    AffineMap.eqOn_affineSpan hconst z.property⟩

private theorem light_closed (G : Net V E) (b : V → ℝ) : IsClosed (G.body b) := by
  have hc := G.lightTotals.continuous_of_finiteDimensional
  rw [body, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun e => isClosed_Icc.preimage (continuous_apply e)).inter
    (isClosed_eq hc continuous_const)

open Filter Topology

private theorem light_step {x d : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : x = 0 → 0 < d) (h1 : x = 1 → d < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x + t * d ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hcont : Continuous (fun t : ℝ => x + t * d) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have ht : Tendsto (fun t : ℝ => x + t * d) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply Eventually.and
  · rcases hx.1.eq_or_lt with h | h
    · exact hpos.mono fun t h' => add_pos_of_nonneg_of_pos hx.1 (mul_pos h' (h0 h.symm))
    · exact ht.eventually_const_lt h
  · rcases hx.2.eq_or_lt with h | h
    · exact hpos.mono fun t h' =>
        (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg h' (h1 h))).trans_le hx.2
    · exact ht.eventually_lt_const h

include hall in
/-- A usable orientation gives a nonzero direction common to all the points it respects. -/
theorem exists_nonzero_illuminatesBy_of_usable (hG : G.Valid b) (hu : G.Usable (G.indeg o)) :
    ∃ v : E → ℝ, v ≠ 0 ∧ ∀ x ∈ G.body b, Respects o x → IlluminatesBy (G.body b) v x := by
  obtain ⟨d, hd, hsign⟩ := light_direction hall hu
  refine ⟨d, ?_, ?_⟩
  · obtain ⟨e⟩ := Fintype.card_pos_iff.mp hG.2.1
    intro he
    cases h : o e with
    | false => exact (hsign e).1 h |>.ne' (congrFun he e)
    | true => exact (hsign e).2 h |>.ne (congrFun he e)
  intro x hx hr
  have hsteps : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e, (x + t • d) e ∈ Set.Ioo (0 : ℝ) 1 :=
    eventually_all.mpr fun e => light_step (hx.1 e)
      (fun h => (hsign e).1 ((hr e).1 h)) (fun h => (hsign e).2 ((hr e).2 h))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htd⟩ := (hpos.and hsteps).exists
  refine ⟨t, ht, light_strict_interior htd ?_⟩
  rw [add_comm]
  change G.lightTotals (t • d +ᵥ x) = b
  rw [AffineMap.map_vadd, map_smul, hd, smul_zero, zero_vadd]
  exact hx.2

include hall in
/-- Lemma 2.1, second half. A single direction works for every respected point. -/
theorem exists_illuminatesBy_of_usable (hG : G.Valid b) (hu : G.Usable (G.indeg o)) :
    ∃ v : E → ℝ, ∀ x ∈ G.body b, Respects o x → IlluminatesBy (G.body b) v x := by
  obtain ⟨v, _, hv⟩ := exists_nonzero_illuminatesBy_of_usable hall hG hu
  exact ⟨v, hv⟩

include hall in
/-- A nonempty cover by usable orientations bounds the illumination number. -/
theorem illuminationNumber_le_of_usable_cover (hG : G.Valid b) {L : Finset (E → Bool)}
    (hne : L.Nonempty) (hu : ∀ o ∈ L, G.Usable (G.indeg o))
    (hcover : ∀ x ∈ G.body b, ∃ o ∈ L, Respects o x) :
    illuminationNumber (G.body b) ≤ L.card := by
  classical
  choose! d hd using fun o ho => exists_illuminatesBy_of_usable hall hG (hu o ho)
  refine (illuminationNumber_le_of_illuminates_body (V := L.image d) ?_
    (hne.image d)).trans card_image_le
  intro x hx
  have hx' := intrinsicFrontier_subset (light_closed G b) hx
  obtain ⟨o, ho, hr⟩ := hcover x hx'
  exact ⟨d o, mem_image_of_mem d ho, hd o ho x hx' hr⟩

end Net
end Networks
