-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

namespace Net

variable {V E : Type} [DecidableEq V]

private def flowTerm (G : Net V E) (e : E) (z : ℤ) (v : V) : ℤ :=
  (if G.left e = v then z else 0) - (if G.right e = v then z else 0)

private def flowSum (G : Net V E) (A : Finset E) (w : E → ℤ) (v : V) : ℤ :=
  ∑ e ∈ A, flowTerm G e (w e) v

private def InternalEdges (G : Net V E) (S : Finset V) (A : Finset E) : Prop :=
  ∀ e ∈ A, G.left e ∈ S ∧ G.right e ∈ S

private def FlowSolvable (G : Net V E) (S : Finset V) (A : Finset E) : Prop :=
  ∀ b : V → ℤ, (∑ v ∈ S, b v) = 0 →
    ∃ w : E → ℤ, (∀ v ∈ S, flowSum G A w v = b v) ∧
      ∀ u : E → ℤ, (∀ v ∈ S, flowSum G A u v = b v) →
        ∀ e ∈ A, u e = w e

private def Grown (G : Net V E) (S : Finset V) : Prop :=
  S.Nonempty ∧ ∃ A : Finset E, A.card + 1 = S.card ∧
    InternalEdges G S A ∧ FlowSolvable G S A

variable {G : Net V E} {S : Finset V} {A : Finset E} {x : V} {e : E}

private theorem flowSum_congr {w u : E → ℤ} (h : ∀ f ∈ A, w f = u f) (v : V) :
    flowSum G A w v = flowSum G A u v := by
  unfold flowSum
  refine sum_congr rfl ?_
  intro f hf
  rw [h f hf]

private theorem flowSum_outside (hA : InternalEdges G S A) (hx : x ∉ S)
    (w : E → ℤ) : flowSum G A w x = 0 := by
  unfold flowSum
  refine sum_eq_zero ?_
  intro f hf
  obtain ⟨hl, hr⟩ := hA f hf
  have h₁ : G.left f ≠ x := fun h => hx (h ▸ hl)
  have h₂ : G.right f ≠ x := fun h => hx (h ▸ hr)
  simp [flowTerm, h₁, h₂]

private theorem crossing_vertex (h : G.Crosses S e) :
    ∃ x : V, x ∉ S ∧ G.left e ∈ insert x S ∧ G.right e ∈ insert x S ∧
      Function.Involutive (fun z : ℤ => flowTerm G e z x) := by
  by_cases hl : G.left e ∈ S
  · have hr : G.right e ∉ S := fun hr => h (iff_of_true hl hr)
    have hne : G.left e ≠ G.right e := fun he => hr (he ▸ hl)
    refine ⟨G.right e, hr, mem_insert_of_mem hl, mem_insert_self _ _, ?_⟩
    intro z
    simp [flowTerm, hne]
  · have hr : G.right e ∈ S := by
      by_contra hn
      exact h (iff_of_false hl hn)
    have hne : G.right e ≠ G.left e := fun he => hl (he ▸ hr)
    refine ⟨G.left e, hl, mem_insert_self _ _, mem_insert_of_mem hr, ?_⟩
    intro z
    simp [flowTerm, hne]

private theorem residual_sum {b : V → ℤ} {z : ℤ} (hx : x ∉ S)
    (hl : G.left e ∈ insert x S) (hr : G.right e ∈ insert x S)
    (hz : flowTerm G e z x = b x) (hb : (∑ v ∈ insert x S, b v) = 0) :
    (∑ v ∈ S, (b v - flowTerm G e z v)) = 0 := by
  have ht : (∑ v ∈ insert x S, flowTerm G e z v) = 0 := by
    unfold flowTerm
    rw [sum_sub_distrib, sum_ite_eq_of_mem _ _ (fun _ => z) hl,
      sum_ite_eq_of_mem _ _ (fun _ => z) hr, sub_self]
  have h : (∑ v ∈ insert x S, (b v - flowTerm G e z v)) = 0 := by
    rw [sum_sub_distrib, hb, ht, sub_self]
  rwa [sum_insert hx, hz, sub_self, zero_add] at h

private theorem grown_singleton (r : V) : Grown G {r} := by
  refine ⟨singleton_nonempty r, ∅, by simp, ?_, ?_⟩
  · intro f hf
    exact (notMem_empty f hf).elim
  · intro b hb
    have hr : b r = 0 := by simpa using hb
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro v hv
      rw [mem_singleton.mp hv]
      simp [flowSum, hr]
    · intro u _ f hf
      exact (notMem_empty f hf).elim

variable [DecidableEq E]

private theorem flowSum_insert (he : e ∉ A) (w : E → ℤ) (v : V) :
    flowSum G (insert e A) w v = flowTerm G e (w e) v + flowSum G A w v := by
  unfold flowSum
  rw [sum_insert he]

private theorem equations_insert {b : V → ℤ} {z : ℤ}
    (hA : InternalEdges G S A) (he : e ∉ A) (hx : x ∉ S)
    (hi : Function.Involutive (fun t : ℤ => flowTerm G e t x))
    (hz : flowTerm G e z x = b x) (w : E → ℤ) :
    (∀ v ∈ insert x S, flowSum G (insert e A) w v = b v) ↔
      w e = z ∧ ∀ v ∈ S, flowSum G A w v = b v - flowTerm G e z v := by
  have hnew : flowSum G (insert e A) w x = flowTerm G e (w e) x := by
    rw [flowSum_insert (G := G) he, flowSum_outside hA hx, add_zero]
  constructor
  · intro hw
    have hxe := hw x (mem_insert_self _ _)
    rw [hnew] at hxe
    have hwe : w e = z := hi.injective (hxe.trans hz.symm)
    refine ⟨hwe, ?_⟩
    intro v hv
    have h := hw v (mem_insert_of_mem hv)
    rw [flowSum_insert (G := G) he, hwe] at h
    exact eq_sub_iff_add_eq'.mpr h
  · rintro ⟨hwe, hw⟩ v hv
    rcases mem_insert.mp hv with h | h
    · rw [h, hnew, hwe, hz]
    · rw [flowSum_insert (G := G) he, hwe]
      exact eq_sub_iff_add_eq'.mp (hw v h)

private theorem flowSolvable_insert (hA : InternalEdges G S A)
    (hs : FlowSolvable G S A) (he : e ∉ A) (hx : x ∉ S)
    (hl : G.left e ∈ insert x S) (hr : G.right e ∈ insert x S)
    (hi : Function.Involutive (fun t : ℤ => flowTerm G e t x)) :
    FlowSolvable G (insert x S) (insert e A) := by
  intro b hb
  obtain ⟨z, hz⟩ := hi.surjective (b x)
  have hsum := residual_sum (b := b) (z := z) hx hl hr hz hb
  obtain ⟨w, hw, huniq⟩ := hs (fun v => b v - flowTerm G e z v) hsum
  let W : E → ℤ := fun f => if f = e then z else w f
  have hWe : W e = z := by simp [W]
  have hWA : ∀ f ∈ A, W f = w f := by
    intro f hf
    have hne : f ≠ e := fun h => he (h ▸ hf)
    exact if_neg hne
  have hstep := equations_insert (b := b) (z := z) hA he hx hi hz
  refine ⟨W, (hstep W).mpr ⟨hWe, ?_⟩, ?_⟩
  · intro v hv
    exact (flowSum_congr (G := G) hWA v).trans (hw v hv)
  · intro u hu f hf
    obtain ⟨hue, huA⟩ := (hstep u).mp hu
    rcases mem_insert.mp hf with h | h
    · rw [h, hue, hWe]
    · exact (huniq u huA f h).trans (hWA f h).symm

private theorem grown_insert (hS : Grown G S) (hc : G.Crosses S e) :
    ∃ x : V, x ∉ S ∧ Grown G (insert x S) := by
  obtain ⟨_, A, hcard, hA, hs⟩ := hS
  have he : e ∉ A := fun h => hc (iff_of_true (hA e h).1 (hA e h).2)
  obtain ⟨x, hx, hl, hr, hi⟩ := crossing_vertex hc
  refine ⟨x, hx, insert_nonempty _ _, insert e A, ?_, ?_,
    flowSolvable_insert hA hs he hx hl hr hi⟩
  · rw [card_insert_of_notMem he, card_insert_of_notMem hx, hcard]
  · intro f hf
    rcases mem_insert.mp hf with h | h
    · rw [h]
      exact ⟨hl, hr⟩
    · exact ⟨mem_insert_of_mem (hA f h).1, mem_insert_of_mem (hA f h).2⟩

variable [Fintype V] [Fintype E]

private theorem grow_to_univ (hc : G.Connected) (start : Finset V) :
    Grown G start → Grown G univ := by
  refine Finset.strongDownwardInduction
    (p := fun U : Finset V => Grown G U → Grown G univ)
    (n := Fintype.card V) ?_ start (card_le_univ start)
  intro U ih _ hU
  by_cases h : U = univ
  · rwa [← h]
  obtain ⟨f, _, hf⟩ := hc U ⟨hU.1, h⟩
  obtain ⟨y, hy, hyU⟩ := grown_insert hU hf
  exact ih (card_le_univ (insert y U)) (ssubset_insert hy) hyU

private theorem connected_intFlow [Nonempty V] (hc : G.Connected)
    (hsize : Fintype.card E + 1 = Fintype.card V)
    (b : V → ℤ) (hb : (∑ v, b v) = 0) :
    ∃! w : E → ℤ, ∀ v, flowSum G univ w v = b v := by
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  obtain ⟨_, A, hcard, _, hs⟩ :=
    grow_to_univ hc {r} (grown_singleton (G := G) r)
  rw [card_univ] at hcard
  have hA : A = univ :=
    eq_univ_of_card A (Nat.add_right_cancel (hcard.trans hsize.symm))
  rw [hA] at hs
  obtain ⟨w, hw, huniq⟩ := hs b hb
  refine ⟨w, fun v => hw v (mem_univ v), ?_⟩
  intro u hu
  funext f
  exact huniq u (fun v _ => hu v) f (mem_univ f)

theorem Tree.existsUnique_intFlow [Nonempty V] {T : Finset E}
    (ht : G.Tree T) (b : V → ℤ) (hb : (∑ v, b v) = 0) :
    ∃! w : (↥T → ℤ), ∀ v,
      (∑ e : ↥T, ((if G.left e.val = v then w e else 0) -
        (if G.right e.val = v then w e else 0))) = b v := by
  let H : Net V ↥T := ⟨fun e => G.left e.val, fun e => G.right e.val⟩
  have hc : H.Connected := by
    intro S hS
    obtain ⟨f, hf, hcross⟩ := ht.1 S hS
    exact ⟨⟨f, hf⟩, mem_univ _, hcross⟩
  have hsize : Fintype.card ↥T + 1 = Fintype.card V := by
    rw [Fintype.card_coe]
    exact ht.2
  exact connected_intFlow hc hsize b hb

end Net
end Networks
