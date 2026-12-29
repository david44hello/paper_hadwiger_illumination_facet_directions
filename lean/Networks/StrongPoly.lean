-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.StrongMotion

/-! # The rounding polytope and its tight sets -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Strong

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Net V E)
    (b : V → ℝ) (p : E → ℝ)

/-- Freeze the binary entries of the given point and allow each total to
vary in its rounding interval, with one unit of slack on every proper cut. -/
def poly : Set (E → ℝ) :=
  {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ e, e ∉ fractional p → x e = p e) ∧
    (∀ v, mass G x {v} ∈ Set.Icc (floorVec b v : ℝ) (⌈b v⌉₊ : ℝ)) ∧
    (∀ S, Proper S → mass G x S + 1 ≤ (G.capacity S : ℝ))}

theorem mem_poly (hp : p ∈ G.body b)
    (hcut : ∀ S, Proper S → (∑ v ∈ S, b v) + 1 ≤ (G.capacity S : ℝ)) :
    p ∈ poly G b p := by
  refine ⟨hp.1, fun _ _ => rfl, fun v => ?_, ?_⟩
  · have hb : 0 ≤ b v := by
      rw [← hp.2]
      refine sum_nonneg fun e _ => ?_
      unfold Net.share
      split_ifs <;> linarith [(hp.1 e).1, (hp.1 e).2]
    rw [mass_singleton, hp.2]
    exact ⟨Nat.floor_le hb, Nat.le_ceil _⟩
  · simpa only [mass, hp.2] using hcut

theorem compact_poly : IsCompact (poly G b p) := by
  refine (isCompact_Icc (a := (0 : E → ℝ)) (b := 1)).of_isClosed_subset ?_
    (fun x hx => ⟨fun e => (hx.1 e).1, fun e => (hx.1 e).2⟩)
  simp only [poly, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun e => ?_) (IsClosed.inter
    (isClosed_iInter fun e => isClosed_iInter fun _ => ?_) (IsClosed.inter
    (isClosed_iInter fun v => ?_) (isClosed_iInter fun S => isClosed_iInter fun _ => ?_)))
  · exact isClosed_Icc.preimage (continuous_apply e)
  · exact isClosed_eq (continuous_apply e) continuous_const
  · exact isClosed_Icc.preimage (continuous_mass G {v})
  · exact isClosed_le ((continuous_mass G S).add continuous_const) continuous_const

theorem convex_poly : Convex ℝ (poly G b p) := by
  intro x hx y hy a c ha hc hac
  refine ⟨fun e => ?_, fun e he => ?_, fun v => ?_, fun S hS => ?_⟩
  · exact convex_Icc (𝕜 := ℝ) _ _ (hx.1 e) (hy.1 e) ha hc hac
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.1 e he, hy.2.1 e he,
      ← add_mul, hac, one_mul]
  · rw [mass_mix G x y _ a c hac]
    exact convex_Icc (𝕜 := ℝ) _ _ (hx.2.2.1 v) (hy.2.2.1 v) ha hc hac
  · rw [mass_mix G x y S a c hac]
    have hu := mul_le_mul_of_nonneg_left (hx.2.2.2 S hS) ha
    have hv := mul_le_mul_of_nonneg_left (hy.2.2.2 S hS) hc
    linarith [congrArg (fun z : ℝ => z * G.capacity S) hac]

/-- Integral singleton rows cover both lower and upper bounds. The empty
set is included to accommodate intersections of disjoint cuts. -/
def Tight (x : E → ℝ) (S : Finset V) : Prop :=
  S = ∅ ∨ (∃ v, S = {v} ∧ Whole (G.total x v)) ∨
    (Proper S ∧ mass G x S + 1 = (G.capacity S : ℝ))

theorem tight_whole (x : E → ℝ) (S : Finset V) (h : Tight G x S) :
    Whole (mass G x S) := by
  rcases h with rfl | ⟨v, rfl, h⟩ | ⟨_, h⟩
  · simpa [mass] using Whole.zero
  · simpa using h
  · rw [show mass G x S = (G.capacity S : ℝ) - 1 by linarith]
    exact (Whole.nat _).sub Whole.one

theorem tight_inter (x : E → ℝ) (hx : x ∈ poly G b p)
    (hsub : ∀ S T, G.capacity (S ∪ T) + G.capacity (S ∩ T) ≤ G.capacity S + G.capacity T)
    (S T : Finset V) (hs : Tight G x S) (ht : Tight G x T) :
    S ∪ T = univ ∨ Tight G x (S ∩ T) := by
  by_cases hu : S ∪ T = univ
  · exact Or.inl hu
  right
  by_cases hi : S ∩ T = ∅
  · exact Or.inl hi
  have hn := ne_empty_iff_nonempty.mp hi
  rcases hs with h | ⟨v, h, hv⟩ | ⟨hps, hts⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl ⟨v, hn.subset_singleton_iff.mp (h ▸ inter_subset_left), hv⟩)
  rcases ht with h | ⟨v, h, hv⟩ | ⟨hpt, htt⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl ⟨v, hn.subset_singleton_iff.mp (h ▸ inter_subset_right), hv⟩)
  have hpu : Proper (S ∪ T) := ⟨hps.1.mono subset_union_left, hu⟩
  have hpi : Proper (S ∩ T) := by
    refine ⟨hn, fun he => hps.2 ?_⟩
    exact eq_univ_of_forall fun v => (mem_inter.mp (show v ∈ S ∩ T by rw [he]; simp)).1
  refine Or.inr (Or.inr ⟨hpi, le_antisymm (hx.2.2.2 _ hpi) ?_⟩)
  have hmod : mass G x (S ∪ T) + mass G x (S ∩ T) = mass G x S + mass G x T :=
    sum_union_inter
  have hsub' : (G.capacity (S ∪ T) : ℝ) + G.capacity (S ∩ T) ≤
      (G.capacity S : ℝ) + G.capacity T := by exact_mod_cast hsub S T
  linarith [hx.2.2.2 _ hpu]

theorem tight_motion (x : E → ℝ) (hx : x ∈ poly G b p)
    (hsub : ∀ S T, G.capacity (S ∪ T) + G.capacity (S ∩ T) ≤ G.capacity S + G.capacity T)
    (hf : (fractional x).Nonempty) :
    ∃ d : E → ℝ, d ≠ 0 ∧ (∀ e, e ∉ fractional x → d e = 0) ∧
      ∀ S, Tight G x S → flow G d S = 0 := by
  classical
  let F := univ.filter (Tight G x)
  have hF : ∀ S, S ∈ F ↔ Tight G x S := by simp [F]
  have hw : ∀ a, Whole (mass G x (fiber (color F) a)) := by
    apply whole_fiber (G.total x) F
    · change Whole (mass G x univ)
      rw [mass_univ]
      exact Whole.nat _
    · exact fun S hs => tight_whole G x S ((hF S).mp hs)
    · intro S hs T ht
      rw [hF]
      exact tight_inter G b p x hx hsub S T ((hF S).mp hs) ((hF T).mp ht)
  obtain ⟨d, hd, ho, hz⟩ := motion G x hx.1 hf (color F) hw
  exact ⟨d, hd, ho, fun S hs => flow_color G d F hz S ((hF S).mpr hs)⟩

end Strong
end Networks
