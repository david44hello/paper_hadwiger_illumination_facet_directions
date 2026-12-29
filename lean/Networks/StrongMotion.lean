-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.StrongFlow
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A circulation on fractional edges between atoms -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Strong

private theorem kernel_of_zero_sum {I J : Type} [Fintype I] [Fintype J]
    (L : (I → ℝ) →ₗ[ℝ] (J → ℝ)) (hpos : 0 < Fintype.card I)
    (hcard : Fintype.card J ≤ Fintype.card I) (hz : ∀ x, ∑ j, L x j = 0) :
    ∃ x, L x = 0 ∧ x ≠ 0 := by
  by_contra! h
  have hi : Function.Injective L := by
    intro x y he
    exact sub_eq_zero.mp (h (x - y) (by rw [map_sub, he, sub_self]))
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi, Module.finrank_pi] at hle
  have heq : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (J → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi]
    exact le_antisymm hle hcard
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi
  obtain ⟨x, hx⟩ := hsur (fun _ => 1)
  have hz' := hz x
  rw [hx] at hz'
  have : Fintype.card J = 0 := by simpa using hz'
  omega

variable {V E A : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype A] [DecidableEq A] (G : Net V E)

open scoped Classical in
def active (x : E → ℝ) (c : V → A) : Finset A :=
  univ.filter fun a => (incident G x (fiber c a)).Nonempty

omit [DecidableEq V] in
@[simp] theorem mem_active (x : E → ℝ) (c : V → A) (a : A) :
    a ∈ active G x c ↔ (incident G x (fiber c a)).Nonempty := by simp [active]

/-- Only the colors of the two ends can count a given fractional edge. -/
theorem count_active (x : E → ℝ) (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1)
    (c : V → A) (hw : ∀ a, Whole (mass G x (fiber c a))) :
    (active G x c).card ≤ (fractional x).card := by
  classical
  have h : (active G x c).card * 2 ≤ (fractional x).card * 2 := by
    calc
      _ = ∑ _a ∈ active G x c, 2 := by simp
      _ ≤ ∑ a ∈ active G x c, (incident G x (fiber c a)).card := by
          apply sum_le_sum
          exact fun a ha => degree G x hx _ (hw a) ((mem_active ..).mp ha)
      _ ≤ ∑ _e ∈ fractional x, 2 := by
          simp only [incident, card_filter]
          rw [sum_comm]
          refine sum_le_sum fun e _ => ?_
          rw [← card_filter]
          refine le_trans (card_le_card ?_) (card_le_two (a := c (G.left e)) (b := c (G.right e)))
          intro a ha
          have hcross := (mem_filter.mp ha).2
          simp only [Net.Crosses, mem_fiber] at hcross
          simp only [mem_insert, mem_singleton]
          grind
      _ = _ := by simp
  omega

open scoped Classical in
def extend (x : E → ℝ) (d : fractional x → ℝ) (e : E) : ℝ :=
  if he : e ∈ fractional x then d ⟨e, he⟩ else 0

theorem extend_off (x : E → ℝ) (d : fractional x → ℝ) (e : E) (he : e ∉ fractional x) :
    extend x d e = 0 := dite_eq_right he

theorem extend_ne (x : E → ℝ) (d : fractional x → ℝ) (hd : d ≠ 0) : extend x d ≠ 0 := by
  intro h
  apply hd
  funext e
  have he := congrFun h e.val
  simpa only [extend, dite_eq_left e.property, Pi.zero_apply, Subtype.coe_eta] using he

/-- The rows are the changes of the totals of the active atoms. -/
def rows (x : E → ℝ) (c : V → A) :
    (fractional x → ℝ) →ₗ[ℝ] (active G x c → ℝ) where
  toFun d a := flow G (extend x d) (fiber c a.val)
  map_add' d d' := by
    funext a
    simp only [Pi.add_apply, flow, ← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    unfold extend
    split_ifs <;> simp
    ring
  map_smul' t d := by
    funext a
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, flow, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    unfold extend
    split_ifs <;> simp

theorem inactive_zero (x : E → ℝ) (c : V → A) (d : fractional x → ℝ)
    (a : A) (ha : a ∉ active G x c) : flow G (extend x d) (fiber c a) = 0 := by
  refine sum_eq_zero fun e _ => ?_
  by_cases he : e ∈ fractional x
  · have hn : G.left e ∈ fiber c a ↔ G.right e ∈ fiber c a := by
      by_contra hc
      exact ha ((mem_active ..).mpr ⟨e, (mem_incident ..).mpr ⟨he, hc⟩⟩)
    simp only [hn, sub_self]
  · simp [extend_off x d e he]

theorem sum_rows (x : E → ℝ) (c : V → A) (d : fractional x → ℝ) :
    ∑ a, rows G x c d a = 0 := by
  change (∑ a : active G x c, flow G (extend x d) (fiber c a.val)) = 0
  rw [sum_coe_sort (active G x c) (fun a => flow G (extend x d) (fiber c a))]
  refine Eq.trans (sum_subset (subset_univ _) ?_) (flow_all G (extend x d) c)
  exact fun a _ ha => inactive_zero G x c d a ha

/-- There is a nontrivial direction on the fractional edges which preserves
all the prescribed totals, even if some edges are internal to a single atom. -/
theorem motion (x : E → ℝ) (hx : ∀ e, x e ∈ Set.Icc (0 : ℝ) 1)
    (hf : (fractional x).Nonempty) (c : V → A)
    (hw : ∀ a, Whole (mass G x (fiber c a))) :
    ∃ d : E → ℝ, d ≠ 0 ∧ (∀ e, e ∉ fractional x → d e = 0) ∧
      ∀ a, flow G d (fiber c a) = 0 := by
  obtain ⟨d, hd, hn⟩ := kernel_of_zero_sum (rows G x c)
    (by simpa only [Fintype.card_coe] using card_pos.mpr hf)
    (by simpa only [Fintype.card_coe] using count_active G x hx c hw) (sum_rows G x c)
  refine ⟨extend x d, extend_ne x d hn, extend_off x d, fun a => ?_⟩
  by_cases ha : a ∈ active G x c
  · exact congrFun hd ⟨a, ha⟩
  · exact inactive_zero G x c d a ha

end Strong
end Networks
