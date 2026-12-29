-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Cuts
public import Mathlib.Data.Fintype.BigOperators

/-! # Counting orientations after fixing all edges outside a copy of K₄ -/
@[expose] public section
noncomputable section
open Finset

namespace Networks
namespace Net.Four

abbrev Tri := Bool × Bool × Bool

/-- The bits record whether ax, ay, xy point to the first endpoint named. -/
def bit (i : Bool) : ℕ := if i then 1 else 0
def scoreA (t : Tri) := bit t.1 + bit t.2.1
def scoreX (t : Tri) := bit (!t.1) + bit t.2.2
def scoreY (t : Tri) := bit (!t.2.1) + bit (!t.2.2)

/-- At a low residual indegree, exclude two incoming edges. At a high one,
exclude two outgoing edges. -/
def ok (high : Bool) (s : ℕ) : Bool := if high then decide (1 ≤ s) else decide (s ≤ 1)

def triangles (i j k : Bool) : Finset Tri :=
  univ.filter fun t => ok i (scoreA t) && ok j (scoreX t) && ok k (scoreY t)

lemma triangles_card (i j k : Bool) :
    (triangles i j k).card ≤ 4 ∧ ((triangles i j k).filter fun t => t.1).card < 4 := by
  cases i <;> cases j <;> cases k <;> decide

lemma ok_score {d n s : ℕ} {i : Bool} (h : d = n + s + bit i) :
    ok (decide (n + 2 ≤ d)) s = true := by
  cases i <;> simp [ok, bit] at * <;> split <;> omega

variable {V E : Type} [DecidableEq V]
variable {G : Net V E} {a x y z : V} {e : E}

def Link (G : Net V E) (a x : V) (e : E) : Prop :=
  (G.left e = a ∧ G.right e = x) ∨ (G.left e = x ∧ G.right e = a)

def towards (G : Net V E) (a : V) (o : E → Bool) (e : E) : Bool :=
  decide (G.head o e = a)

lemma Link.towards_inj (h : Link G a x e) (hne : a ≠ x) {o r : E → Bool}
    (ht : towards G a o e = towards G a r e) : o e = r e := by
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    cases ho : o e <;> cases hr' : r e <;> simp_all [towards, head, Ne.symm hne]

lemma Link.contribution (h : Link G a x e) (hne : a ≠ x) (o : E → Bool) (v : V) :
    (if G.head o e = v then 1 else 0 : ℕ) =
    if a = v then bit (towards G a o e)
    else if x = v then bit (!towards G a o e) else 0 := by
  by_cases ha : a = v
  · subst v
    simp [bit, towards]
  rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
    cases ho : o e <;> simp [head, bit, towards, ho, hl, hr, ha, hne.symm]

structure Clique (G : Net V E) (a x y z : V) where
  ax : E
  ay : E
  xy : E
  az : E
  xz : E
  yz : E
  lax : Link G a x ax
  lay : Link G a y ay
  lxy : Link G x y xy
  laz : Link G a z az
  lxz : Link G x z xz
  lyz : Link G y z yz
  nax : a ≠ x
  nay : a ≠ y
  nxy : x ≠ y
  naz : a ≠ z
  nxz : x ≠ z
  nyz : y ≠ z

namespace Clique
variable (K : Clique G a x y z)
variable [DecidableEq E]

def core : Finset E := {K.ax, K.ay, K.xy, K.az, K.xz, K.yz}

def tri (o : E → Bool) : Tri :=
  (towards G a o K.ax, towards G a o K.ay, towards G x o K.xy)

omit [DecidableEq V] in
lemma distinct :
    K.ax ∉ ({K.ay, K.xy, K.az, K.xz, K.yz} : Finset E) ∧
    K.ay ∉ ({K.xy, K.az, K.xz, K.yz} : Finset E) ∧
    K.xy ∉ ({K.az, K.xz, K.yz} : Finset E) ∧
    K.az ∉ ({K.xz, K.yz} : Finset E) ∧ K.xz ∉ ({K.yz} : Finset E) := by
  have := K.lax
  have := K.lay
  have := K.lxy
  have := K.laz
  have := K.lxz
  have := K.lyz
  have := K.nax
  have := K.nay
  have := K.nxy
  have := K.naz
  have := K.nxz
  have := K.nyz
  simp only [mem_insert, mem_singleton]
  grind [Link]

omit [DecidableEq V] in
lemma core_card : K.core.card = 6 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := K.distinct
  simp [core, h1, h2, h3, h4, h5]

variable [Fintype E]

def rest (o : E → Bool) : ↥(K.coreᶜ) → Bool := fun e => o e

def outside (r : ↥(K.coreᶜ) → Bool) (v : V) : ℕ :=
  ∑ e ∈ K.coreᶜ, if G.head (fun i => if hi : i ∈ K.coreᶜ then r ⟨i,hi⟩ else false) e = v
    then 1 else 0

lemma split_indeg (o : E → Bool) (v : V) :
    G.indeg o v = K.outside (K.rest o) v +
      ∑ e ∈ K.core, if G.head o e = v then 1 else 0 := by
  unfold indeg
  rw [← Nat.cast_id (card _), ← sum_boole, ← sum_add_sum_compl K.core, add_comm]
  congr 1
  apply sum_congr rfl
  intro e he
  simp [head, he, rest]
  split <;> simp_all

lemma scores (o : E → Bool) :
    G.indeg o a = K.outside (K.rest o) a + scoreA (K.tri o) + bit (towards G a o K.az) ∧
    G.indeg o x = K.outside (K.rest o) x + scoreX (K.tri o) + bit (towards G x o K.xz) ∧
    G.indeg o y = K.outside (K.rest o) y + scoreY (K.tri o) + bit (towards G y o K.yz) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := K.distinct
  simp only [K.split_indeg, core, sum_insert h1, sum_insert h2, sum_insert h3,
    sum_insert h4, sum_insert h5, sum_singleton,
    K.lax.contribution K.nax, K.lay.contribution K.nay, K.lxy.contribution K.nxy,
    K.laz.contribution K.naz, K.lxz.contribution K.nxz, K.lyz.contribution K.nyz,
    K.nax, K.nay, K.nxy, K.nax.symm, K.nay.symm, K.nxy.symm,
    K.naz.symm, K.nxz.symm, K.nyz.symm, ite_true, ite_false, add_zero, zero_add,
    tri, scoreA, scoreX, scoreY, add_assoc, and_self]

lemma tri_injective {o q : E → Bool} (hd : G.indeg o = G.indeg q)
    (hr : K.rest o = K.rest q) (ht : K.tri o = K.tri q) : o = q := by
  have eqbit : ∀ i j, bit i = bit j → i = j := by decide
  have ho := K.scores o
  rw [hd, hr, ht] at ho
  have hq := K.scores q
  have ha := K.laz.towards_inj K.naz (o := o) (r := q) (eqbit _ _ (by omega))
  have hx := K.lxz.towards_inj K.nxz (o := o) (r := q) (eqbit _ _ (by omega))
  have hy := K.lyz.towards_inj K.nyz (o := o) (r := q) (eqbit _ _ (by omega))
  funext e
  by_cases he : e ∈ K.core
  · simp only [core, mem_insert, mem_singleton] at he
    simp only [tri, Prod.mk.injEq] at ht
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact K.lax.towards_inj K.nax ht.1
    · exact K.lay.towards_inj K.nay ht.2.1
    · exact K.lxy.towards_inj K.nxy ht.2.2
    · exact ha
    · exact hx
    · exact hy
  · exact congrFun hr ⟨e, mem_compl.mpr he⟩

def possible (c : V → ℕ) (r : ↥(K.coreᶜ) → Bool) : Finset Tri :=
  triangles (decide (K.outside r a + 2 ≤ c a))
    (decide (K.outside r x + 2 ≤ c x)) (decide (K.outside r y + 2 ≤ c y))

lemma tri_mem {o : E → Bool} {c : V → ℕ} {r : ↥(K.coreᶜ) → Bool}
    (hd : G.indeg o = c) (hr : K.rest o = r) : K.tri o ∈ K.possible c r := by
  obtain ⟨ha,hx,hy⟩ := K.scores o
  rw [hd, hr] at ha hx hy
  simp [possible, triangles, ok_score ha, ok_score hx, ok_score hy]

/-- Outside assignment that forces every extra ax edge to point to x. -/
def favorX : ↥(K.coreᶜ) → Bool := fun i => decide (G.left i = x)

lemma forced {o : E → Bool} (hr : K.rest o = K.favorX)
    (he : ∃ e, Link G a x e ∧ G.head o e = a) : (K.tri o).1 = true := by
  obtain ⟨e,hl,ho⟩ := he
  have hem : e ∈ K.core := by
    by_contra hn
    have hi : o e = decide (G.left e = x) := congrFun hr ⟨e,mem_compl.mpr hn⟩
    rcases hl with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      simp [head, hi, h₁, h₂, K.nax, K.nax.symm] at ho
  have heq : e = K.ax := by
    have := K.lay
    have := K.lxy
    have := K.laz
    have := K.lxz
    have := K.lyz
    have := K.nay
    have := K.nxy
    have := K.naz
    have := K.nxz
    simp only [core, mem_insert, mem_singleton] at hem
    grind [Link]
  subst e
  simp [tri, towards, ho]

include K in
/-- With fixed indegrees there are at most four choices per outside assignment.
If every orientation has some ax edge pointing to a, one fiber is smaller. -/
lemma bounds (c : V → ℕ) (L : Finset (E → Bool)) (hd : ∀ o ∈ L, G.indeg o = c) :
    L.card ≤ 4 * 2 ^ (Fintype.card E - 6) ∧
    ((∀ o ∈ L, ∃ e, Link G a x e ∧ G.head o e = a) →
      L.card < 4 * 2 ^ (Fintype.card E - 6)) := by
  let fiber (r : ↥(K.coreᶜ) → Bool) := L.filter fun o => K.rest o = r
  have inj (r) : Set.InjOn K.tri ↑(fiber r) := by
    intro o ho q hq ht
    obtain ⟨ho,ro⟩ := mem_filter.mp ho
    obtain ⟨hq,rq⟩ := mem_filter.mp hq
    exact K.tri_injective ((hd o ho).trans (hd q hq).symm) (ro.trans rq.symm) ht
  have maps (r) : Set.MapsTo K.tri ↑(fiber r) ↑(K.possible c r) := by
    intro o ho
    obtain ⟨ho,hro⟩ := mem_filter.mp ho
    exact K.tri_mem (hd o ho) hro
  have le (r) (_ : r ∈ univ) : (fiber r).card ≤ 4 :=
    (card_le_card_of_injOn _ (maps r) (inj r)).trans (triangles_card _ _ _).1
  have total : L.card = ∑ r, (fiber r).card :=
    card_eq_sum_card_fiberwise (f := K.rest) (fun _ _ => mem_univ _)
  have size : 4 * 2 ^ (Fintype.card E - 6) = ∑ _r : ↥(K.coreᶜ) → Bool, 4 := by
    simp [K.core_card, Nat.mul_comm]
  rw [total, size]
  refine ⟨sum_le_sum le, fun h => sum_lt_sum le ⟨K.favorX,mem_univ _,?_⟩⟩
  apply lt_of_le_of_lt _ (triangles_card (decide (K.outside K.favorX a + 2 ≤ c a))
    (decide (K.outside K.favorX x + 2 ≤ c x)) (decide (K.outside K.favorX y + 2 ≤ c y))).2
  refine card_le_card_of_injOn K.tri ?_ (inj K.favorX)
  intro o ho
  exact mem_filter.mpr ⟨maps _ ho, K.forced (mem_filter.mp ho).2 (h o (mem_filter.mp ho).1)⟩

end Clique
end Net.Four
end Networks
