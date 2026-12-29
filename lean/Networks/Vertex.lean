-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.Topology.Piecewise

/-! # Extreme points preserving frozen edges -/

@[expose] public section

noncomputable section
open Finset

set_option autoImplicit false

namespace Networks
namespace Net

variable {V E : Type} [DecidableEq V] [Fintype E]
variable (G : Net V E) (b : V → ℝ)

theorem continuous_total : Continuous G.total := by
  refine continuous_pi fun v => ?_
  unfold total
  refine continuous_finsetSum (univ : Finset E) fun e _ => ?_
  unfold share
  refine Continuous.add ?_ ?_
  · exact Continuous.if_const (G.left e = v) (continuous_apply e) continuous_const
  · exact Continuous.if_const (G.right e = v)
      (continuous_const.sub (continuous_apply e)) continuous_const

theorem isCompact_body : IsCompact (G.body b) := by
  have hbox : IsCompact {x : E → ℝ | ∀ e, x e ∈ Set.Icc (0 : ℝ) 1} :=
    isCompact_pi_infinite (X := fun _ : E => ℝ)
      (s := fun _ => Set.Icc 0 1) fun _ => isCompact_Icc
  have htotal : IsClosed {x : E → ℝ | G.total x = b} :=
    isClosed_eq G.continuous_total continuous_const
  exact hbox.inter_right htotal

/-- The face obtained by fixing every coordinate frozen at `p`. -/
def frozenFace (p : E → ℝ) : Set (E → ℝ) :=
  G.body b ∩ {x | ∀ e, (p e = 0 ∨ p e = 1) → x e = p e}

theorem isCompact_frozenFace (p : E → ℝ) :
    IsCompact (G.frozenFace b p) := by
  unfold frozenFace
  refine (G.isCompact_body b).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun e => isClosed_iInter fun _ =>
    isClosed_eq (continuous_apply e) continuous_const

theorem isExtreme_frozenFace (p : E → ℝ) :
    IsExtreme ℝ (G.body b) (G.frozenFace b p) := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  rintro x hx y hy z hz ⟨a, c, ha, hc, hac, h⟩
  refine ⟨hx, fun e he => ?_⟩
  have hext : p e ∈ Set.extremePoints ℝ (Set.Icc (0 : ℝ) 1) := by
    rw [Set.extremePoints_Icc zero_le_one]
    exact he
  exact hext.2 (hx.1 e) (hy.1 e)
    ⟨a, c, ha, hc, hac, (congrFun h e).trans (hz.2 e he)⟩

/-- Every feasible allocation has an extreme point preserving its frozen edges. -/
theorem exists_extremePoint_preserving_frozen {p : E → ℝ} (hp : p ∈ G.body b) :
    ∃ q ∈ Set.extremePoints ℝ (G.body b),
      ∀ e, (p e = 0 → q e = 0) ∧ (p e = 1 → q e = 1) := by
  have hp' : p ∈ G.frozenFace b p := ⟨hp, fun _ _ => rfl⟩
  obtain ⟨q, hq⟩ :=
    (G.isCompact_frozenFace b p).extremePoints_nonempty ⟨p, hp'⟩
  have hfix : q ∈ G.frozenFace b p := extremePoints_subset hq
  refine ⟨q, (G.isExtreme_frozenFace b p).extremePoints_subset_extremePoints hq, ?_⟩
  intro e
  exact ⟨fun h => (hfix.2 e (Or.inl h)).trans h,
    fun h => (hfix.2 e (Or.inr h)).trans h⟩

/-- A list of orientations respecting every extreme point respects the whole body. -/
theorem exists_respects_of_extremePoints (L : Finset (E → Bool))
    (hL : ∀ q ∈ Set.extremePoints ℝ (G.body b), ∃ o ∈ L, Respects o q) :
    ∀ p ∈ G.body b, ∃ o ∈ L, Respects o p := by
  intro p hp
  obtain ⟨q, hq, hf⟩ := G.exists_extremePoint_preserving_frozen b hp
  obtain ⟨o, ho, hr⟩ := hL q hq
  refine ⟨o, ho, fun e => ?_⟩
  exact ⟨fun h => (hr e).1 ((hf e).1 h),
    fun h => (hr e).2 ((hf e).2 h)⟩

end Net
end Networks
