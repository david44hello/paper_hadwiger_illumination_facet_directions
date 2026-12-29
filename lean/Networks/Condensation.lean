-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Cuts

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

/-- Edges from the nonchosen end to the selected head. -/
def tail (o : E → Bool) (e : E) : V := if o e then G.right e else G.left e

def ClosedShore (c : V → ℕ) (S : Finset V) : Prop :=
  (∑ v ∈ S, c v) = G.capacity S

/-- Vertex labels are constant on strong components. Closed sets are exactly unions
of labels with no departing arc. External arcs have the same direction for every
orientation of the given indegrees. -/
structure Components {C : Type} (q : V → C) (c : V → ℕ) (o : E → Bool) : Prop where
  onto : Function.Surjective q
  base : G.indeg o = c
  same : ∀ v w, q v = q w ↔ ∀ S, G.ClosedShore c S → (v ∈ S ↔ w ∈ S)
  fixed : ∀ u : E → Bool, G.indeg u = c → ∀ e, q (G.left e) ≠ q (G.right e) → u e = o e
  inside : ∀ S : Finset V, (∃ v ∈ S, ∃ w ∉ S, q v = q w) →
    ∃ e, q (G.left e) = q (G.right e) ∧ G.tail o e ∈ S ∧ G.head o e ∉ S
  ascending : ∃ f : C → ℕ, ∀ e, q (G.left e) ≠ q (G.right e) →
    f (q (G.tail o e)) < f (q (G.head o e))

variable {C : Type} [DecidableEq C]

abbrev Outside (q : V → C) := {e : E // q (G.left e) ≠ q (G.right e)}

def dag (q : V → C) (o : E → Bool) : Net C (G.Outside q) where
  left e := q (G.tail o e.val)
  right e := q (G.head o e.val)

def shore (q : V → C) (S : Finset C) : Finset V :=
  univ.filter fun v => q v ∈ S

def changeAlong (q : V → C) (u : E → Bool) (P : Finset (G.Outside q)) (e : E) : Bool :=
  if e ∈ P.image Subtype.val then !(u e) else u e

def away (q : V → C) (o : E → Bool) (x : E → ℝ) (e : G.Outside q) : ℝ :=
  if o e.val then 1 - x e.val else x e.val

def TripleCut : Prop :=
  ∀ S : Finset V, Proper S →
    3 ≤ (univ.filter fun e => ¬ (G.left e ∈ S ↔ G.right e ∈ S)).card

def UnitFlow (a z : V) (P : Finset E) : Prop :=
  ∀ v : V, (∑ e ∈ P, ((if G.left e = v then (1 : ℝ) else 0) -
    (if G.right e = v then 1 else 0))) =
      (if a = v then 1 else 0) - (if z = v then 1 else 0)

def Outflow (w : E → ℝ) (S : Finset V) : ℝ :=
  (∑ e : E with G.left e ∈ S ∧ G.right e ∉ S, w e) -
  (∑ e : E with G.left e ∉ S ∧ G.right e ∈ S, w e)

structure Ends (a z : V) : Prop where
  ne : a ≠ z
  source : ∀ e, G.right e ≠ a
  sink : ∀ e, G.left e ≠ z
  prev : ∀ v, v ≠ a → ∃ e, G.right e = v
  next : ∀ v, v ≠ z → ∃ e, G.left e = v

end Net
end Networks
