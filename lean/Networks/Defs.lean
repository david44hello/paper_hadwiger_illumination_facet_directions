-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Powerset

/-! # Edge shares, orientations and vertex totals -/
@[expose] public section

noncomputable section
open Finset SlabsIllumination

namespace Networks

/-- Edge labels distinguish parallel copies. A true bit selects the left end. -/
structure Net (V E : Type) where
  left : E → V
  right : E → V

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def FullRange (K : Set (E → ℝ)) : Prop :=
  ∀ e, (∃ x ∈ K, x e = 0) ∧ (∃ y ∈ K, y e = 1)

def Hadwiger (K : Set (E → ℝ)) (d : ℕ) : Prop :=
  illuminationNumber K ≤ 2^d ∧ (illuminationNumber K = 2^d ↔ IsParallelotope K)

def Proper (S : Finset V) : Prop := S.Nonempty ∧ S ≠ univ

def floorVec (b : V → ℝ) (v : V) : ℕ := ⌊b v⌋₊

def frac (b : V → ℝ) (v : V) : ℝ := b v - floorVec b v

def terminals (b : V → ℝ) : Finset V := univ.filter fun v => 0 < frac b v

def rounded (b : V → ℝ) (B : Finset V) (v : V) : ℕ :=
  floorVec b v + if v ∈ B then 1 else 0

def boundary (k : ℕ) (B : Finset V) : Finset V → ZMod 2 :=
  fun J => if J.card + 1 = k ∧ J ⊆ B then 1 else 0

namespace Net

variable (G : Net V E)

def Loopless : Prop := ∀ e, G.left e ≠ G.right e

def Crosses (S : Finset V) (e : E) : Prop := ¬ (G.left e ∈ S ↔ G.right e ∈ S)

def Connects (T : Finset E) : Prop :=
  ∀ S : Finset V, Proper S → ∃ e ∈ T, G.Crosses S e

def Connected : Prop := G.Connects univ

def Tree (T : Finset E) : Prop := G.Connects T ∧ T.card + 1 = Fintype.card V

def Packing (t : ℝ) : Prop :=
  ∃ w : Finset E → ℝ, (∀ T, 0 ≤ w T) ∧ (∀ T, w T ≠ 0 → G.Tree T) ∧
    (∑ T, w T) = t ∧ ∀ e : E, (∑ T : Finset E with e ∈ T, w T) ≤ 1

def share (x : E → ℝ) (e : E) (v : V) : ℝ :=
  (if G.left e = v then x e else 0) + (if G.right e = v then 1 - x e else 0)

def total (x : E → ℝ) (v : V) : ℝ := ∑ e, G.share x e v

def body (b : V → ℝ) : Set (E → ℝ) :=
  {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ G.total x = b}

def Valid (b : V → ℝ) : Prop :=
  2 ≤ Fintype.card V ∧ 1 ≤ Fintype.card E ∧ G.Loopless ∧ G.Connected ∧
    FullRange (G.body b)

def head (o : E → Bool) (e : E) : V := if o e then G.left e else G.right e

def indeg (o : E → Bool) (v : V) : ℕ := (univ.filter fun e => G.head o e = v).card

def Respects (o : E → Bool) (x : E → ℝ) : Prop :=
  ∀ e, (x e = 0 → o e = false) ∧ (x e = 1 → o e = true)

def Realizes (c : V → ℕ) (x : E → ℝ) : Prop :=
  ∃ o : E → Bool, G.indeg o = c ∧ Respects o x

def capacity (S : Finset V) : ℕ :=
  (univ.filter fun e => G.left e ∈ S ∨ G.right e ∈ S).card

def allowed (x : E → ℝ) (S : Finset V) : ℕ :=
  (univ.filter fun e => (G.left e ∈ S ∧ x e ≠ 0) ∨ (G.right e ∈ S ∧ x e ≠ 1)).card

def Usable (c : V → ℕ) : Prop :=
  ∀ S : Finset V, Proper S → (∑ v ∈ S, c v) < G.capacity S

def count (c : V → ℕ) : ℕ :=
  (univ.filter fun o : E → Bool => G.indeg o = c).card

def dim (G : Net V E) : ℕ := Fintype.card E + 1 - Fintype.card V

end Net
end Networks
