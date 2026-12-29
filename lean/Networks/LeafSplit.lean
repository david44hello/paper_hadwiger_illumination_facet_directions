-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Circular
public import Networks.LoopsProduct
public import Networks.Loops

/-! # Splitting off a vertex with a single neighbor

The two networks share one vertex. Prescribe their totals using the restrictions of
one feasible allocation. In each network the equation at the shared vertex follows
from all the others, so the two sets of edge coordinates vary independently.
-/

@[expose] public section

noncomputable section
namespace Networks
namespace Net

open Finset

set_option autoImplicit false

namespace LeafSplit

variable {V E : Type} [DecidableEq V] {G : Net V E} {v : V} {S : Finset V} {a : E → Prop}

/-- A part meeting the rest of the network only at `v`. -/
structure Part (G : Net V E) (v : V) (S : Finset V) (a : E → Prop) : Prop where
  joint : v ∈ S
  inside : ∀ e, a e → G.left e ∈ S ∧ G.right e ∈ S
  outside : ∀ e, ¬a e → ∀ w ∈ S, w ≠ v → G.left e ≠ w ∧ G.right e ≠ w

def restrict (a : E → Prop) (x : E → ℝ) : Subtype a → ℝ := fun e => x e.val

/-- Every edge contributes one unit in total, so one vertex equation is redundant. -/
theorem total_eq_of_off [Fintype V] [Fintype E] {x y : E → ℝ} (v : V)
    (heq : ∀ w, w ≠ v → G.total x w = G.total y w) :
    G.total x = G.total y := by
  classical
  funext w
  by_cases hw : w = v
  · subst w
    have hsum := (G.sum_total x).trans (G.sum_total y).symm
    have herase : ∑ w ∈ univ.erase v, G.total x w = ∑ w ∈ univ.erase v, G.total y w :=
      sum_congr rfl fun z hz => heq z (mem_erase.mp hz).1
    rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ (G.total y) (mem_univ v),
      herase] at hsum
    exact add_right_cancel hsum
  · exact heq w hw

namespace Part

variable (P : Part G v S a)

def net : Net ↥S (Subtype a) :=
  ⟨fun e => ⟨G.left e.val, (P.inside e.val e.property).1⟩,
   fun e => ⟨G.right e.val, (P.inside e.val e.property).2⟩⟩

omit [DecidableEq V] in
theorem loopless (h : G.Loopless) : P.net.Loopless :=
  fun e he => h e.val (congrArg Subtype.val he)

/-- Collapse all vertices outside the part to the joint. -/
def retract (w : V) : ↥S := if hw : w ∈ S then ⟨w, hw⟩ else ⟨v, P.joint⟩

theorem retract_mem (w : V) (hw : w ∈ S) : P.retract w = ⟨w, hw⟩ := by
  simp [retract, hw]

theorem retract_joint {w : V} (hw : w ∈ S → w = v) : P.retract w = ⟨v, P.joint⟩ := by
  by_cases h : w ∈ S
  · rw [P.retract_mem w h]
    exact Subtype.ext (hw h)
  · simp [retract, h]

theorem connected [Fintype V] [Fintype E] [DecidablePred a] (h : G.Connected) :
    P.net.Connected := by
  intro T hT
  let U := univ.filter fun w => P.retract w ∈ T
  have mem (w : V) : w ∈ U ↔ P.retract w ∈ T := by simp [U]
  have proper : Proper U := by
    obtain ⟨w, hw⟩ := hT.1
    refine ⟨⟨w.val, (mem _).mpr ?_⟩, fun heq => hT.2 ?_⟩
    · rwa [P.retract_mem w.val w.property]
    · apply eq_univ_of_forall
      intro z
      have hz := (mem z.val).mp (by rw [heq]; exact mem_univ _)
      rwa [P.retract_mem z.val z.property] at hz
  obtain ⟨e, _, he⟩ := h U proper
  unfold Crosses at he
  rw [mem, mem] at he
  have ha : a e := by
    by_contra hn
    apply he
    have hl : G.left e ∈ S → G.left e = v :=
      fun hw => Classical.byContradiction fun hne => (P.outside e hn _ hw hne).1 rfl
    have hr : G.right e ∈ S → G.right e = v :=
      fun hw => Classical.byContradiction fun hne => (P.outside e hn _ hw hne).2 rfl
    rw [P.retract_joint hl, P.retract_joint hr]
  rw [P.retract_mem _ (P.inside e ha).1, P.retract_mem _ (P.inside e ha).2] at he
  exact ⟨⟨e, ha⟩, mem_univ _, he⟩

variable [Fintype E] [DecidablePred a]

/-- At every private vertex the omitted edges contribute zero. -/
theorem total_off (x : E → ℝ) (w : ↥S) (hw : w.val ≠ v) :
    P.net.total (restrict a x) w = G.total x w.val := by
  have hz : ∑ e : {e // ¬a e}, G.share x e.val w.val = 0 := by
    apply sum_eq_zero
    intro e _
    obtain ⟨hl, hr⟩ := P.outside e.val e.property w.val w.property hw
    simp [share, hl, hr]
  unfold total
  rw [← Fintype.sum_subtype_add_sum_subtype a (fun e => G.share x e w.val), hz, add_zero]
  apply sum_congr rfl
  intro e _
  simp only [share, net, Subtype.ext_iff, restrict]

theorem project {x y : E → ℝ} (hx : x ∈ G.body (G.total y)) :
    restrict a x ∈ P.net.body (P.net.total (restrict a y)) := by
  refine ⟨fun e => hx.1 e.val, total_eq_of_off ⟨v, P.joint⟩ ?_⟩
  intro w hw
  have hne : w.val ≠ v := fun e => hw (Subtype.ext e)
  rw [P.total_off x w hne, P.total_off y w hne, hx.2]

theorem agree {x y : E → ℝ} (hx : restrict a x ∈ P.net.body (P.net.total (restrict a y)))
    {w : V} (hw : w ∈ S) (hne : w ≠ v) : G.total x w = G.total y w := by
  rw [← P.total_off x ⟨w, hw⟩ hne, ← P.total_off y ⟨w, hw⟩ hne, hx.2]

theorem valid [Fintype V] {y : E → ℝ} (h : G.Valid (G.total y))
    (hn : 2 ≤ Fintype.card ↥S) : P.net.Valid (P.net.total (restrict a y)) := by
  have hc := P.connected h.2.2.2.1
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (P.net.withoutLoops_card_pos hn hc)
  refine ⟨hn, Fintype.card_pos_iff.mpr ⟨e.val⟩, P.loopless h.2.2.1, hc, ?_⟩
  intro i
  obtain ⟨⟨x, hx, hx0⟩, ⟨z, hz, hz1⟩⟩ := h.2.2.2.2 i.val
  exact ⟨⟨_, P.project hx, hx0⟩, ⟨_, P.project hz, hz1⟩⟩

end Part

/-- The two factors share no equation once the redundant joint equations are removed. -/
theorem split_mem_iff [Fintype V] [Fintype E] [DecidablePred a] {T : Finset V}
    (P : Part G v S a) (Q : Part G v T (fun e => ¬a e))
    (cover : ∀ w, w ∈ S ∨ w ∈ T) (y x : E → ℝ) :
    x ∈ G.body (G.total y) ↔
      restrict a x ∈ P.net.body (P.net.total (restrict a y)) ∧
      restrict (fun e => ¬a e) x ∈ Q.net.body (Q.net.total (restrict (fun e => ¬a e) y)) := by
  refine ⟨fun h => ⟨P.project h, Q.project h⟩, ?_⟩
  rintro ⟨hp, hq⟩
  refine ⟨fun e => ?_, total_eq_of_off v ?_⟩
  · by_cases he : a e
    · exact hp.1 ⟨e, he⟩
    · exact hq.1 ⟨e, he⟩
  · intro w hw
    exact (cover w).elim (fun hs => P.agree hp hs hw) (fun ht => Q.agree hq ht hw)

/-- The part at the leaf includes all parallel copies, in either order. -/
theorem leafPart {u : V} (hleaf : ∀ w, G.Adj u w → w = v) :
    Part G v {u, v} (fun e => G.left e = u ∨ G.right e = u) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro e he
    rcases he with hl | hr
    · have hr := hleaf (G.right e) ⟨e, Or.inl ⟨hl, rfl⟩⟩
      simp [hl, hr]
    · have hl := hleaf (G.left e) ⟨e, Or.inr ⟨rfl, hr⟩⟩
      simp [hl, hr]
  · intro e he w hw hne
    have hw' : w = u := (mem_insert.mp hw).resolve_right (by simpa using hne)
    subst w
    exact not_or.mp he

theorem restPart [Fintype V] {u : V} (huv : u ≠ v) (hleaf : ∀ w, G.Adj u w → w = v) :
    Part G v (univ.erase u) (fun e => ¬(G.left e = u ∨ G.right e = u)) := by
  refine ⟨mem_erase.mpr ⟨huv.symm, mem_univ _⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨hl, hr⟩ := not_or.mp he
    exact ⟨mem_erase.mpr ⟨hl, mem_univ _⟩, mem_erase.mpr ⟨hr, mem_univ _⟩⟩
  · intro e he w hw hne
    have hwu := (mem_erase.mp hw).1
    have hw' : w ∉ ({u, v} : Finset V) := by simp [hwu, hne]
    obtain ⟨hl, hr⟩ := (leafPart hleaf).inside e (not_not.mp he)
    exact ⟨fun h => hw' (h ▸ hl), fun h => hw' (h ▸ hr)⟩

end LeafSplit

open LeafSplit

private theorem dim_leaf_add (m n k : ℕ) (hk : 2 < k)
    (hm : 1 ≤ m + 1 - 2) (hn : 1 ≤ n + 1 - (k - 1)) :
    m + n + 1 - k = (m + 1 - 2) + (n + 1 - (k - 1)) := by
  omega

/-- Section 5, product case. Splitting off the edges at a leaf reduces to a two-vertex
network and a network with one fewer vertex, both valid. -/
theorem hadwiger_of_leaf {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : Net V E} {b : V → ℝ} (h : G.Valid b) (hn : 2 < Fintype.card V)
    (u v : V) (huv : u ≠ v) (hleaf : ∀ w, G.Adj u w → w = v)
    (ih : ∀ {V' E' : Type} [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : Net V' E') (b' : V' → ℝ), G'.Valid b' → Fintype.card V' < Fintype.card V →
      Hadwiger (G'.body b') G'.dim) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨y, _, rfl⟩ := G.valid_nonempty h
  let a := fun e => G.left e = u ∨ G.right e = u
  let S : Finset V := {u, v}
  let T : Finset V := univ.erase u
  have P : Part G v S a := leafPart hleaf
  have Q : Part G v T (fun e => ¬a e) := restPart huv hleaf
  have cover (w : V) : w ∈ S ∨ w ∈ T := by
    by_cases hw : w = u
    · exact Or.inl (mem_insert.mpr (Or.inl hw))
    · exact Or.inr (mem_erase.mpr ⟨hw, mem_univ _⟩)
  have hs : Fintype.card ↥S = 2 := by
    rw [Fintype.card_coe]
    simp [S, huv]
  have ht : Fintype.card ↥T = Fintype.card V - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ u), card_univ]
  have hp := P.valid h (by omega)
  have hq := Q.valid h (by omega)
  have dim_eq : G.dim = P.net.dim + Q.net.dim := by
    have he := Fintype.card_congr (Equiv.sumCompl a)
    rw [Fintype.card_sum] at he
    have hp' := hp.one_le_dim
    have hq' := hq.one_le_dim
    unfold dim at hp' hq' ⊢
    rw [hs] at hp' ⊢
    rw [ht] at hq' ⊢
    rw [← he]
    exact dim_leaf_add _ _ _ hn hp' hq'
  rw [dim_eq]
  exact (ih _ _ hp (by omega)).of_split (ih _ _ hq (by omega))
    hp.isConvexBody hq.isConvexBody hp.affineDim_body hq.affineDim_body
    (splitCoords (Equiv.sumCompl a)) (split_mem_iff P Q cover y)

end Net
end Networks
