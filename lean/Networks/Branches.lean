-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Condensation
public import Networks.Circular

@[expose] public section
noncomputable section
open Finset
namespace Networks.Net

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (G : Net V E)

def Branches {C : Type} (q : V → C) : Prop :=
  Function.Surjective q ∧ ∀ S : Finset V, (∃ v ∈ S, ∃ w ∉ S, q v = q w) →
    ∃ e, q (G.left e) = q (G.right e) ∧ G.Crosses S e

def Linked {C : Type} (q : V → C) (i j : C) : Prop :=
  ∃ e, (q (G.left e) = i ∧ q (G.right e) = j) ∨ (q (G.left e) = j ∧ q (G.right e) = i)

def HasFour : Prop :=
  ∃ q : V → Fin 4, G.Branches q ∧ ∀ i j, i ≠ j → G.Linked q i j

def HasFive : Prop :=
  ∃ q : V → (Bool ⊕ Fin 3), G.Branches q ∧ ∀ i j, G.Linked q (.inl i) (.inr j)

end Networks.Net
