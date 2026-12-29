-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Nat.Choose.Basic

/-! # Selecting a basis of usable roundings -/

@[expose] public section
noncomputable section
open Finset
namespace Networks
namespace Net

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Net V E) (b : V → ℝ) (k : ℕ)

/-- The increment sets with strict cuts. Respect for a specific point is a separate test. -/
def options (A : Finset V) : Finset (Finset V) := by
  classical
  exact (A.powersetCard k).filter (fun B => G.Usable (rounded b B))

def SpansBoundaries (k : ℕ) (R F : Finset (Finset V)) : Prop :=
  ∀ B ∈ F, boundary k B ∈ Submodule.span (ZMod 2) ((boundary k) '' (R : Set (Finset V)))

def BoundaryBasis (k : ℕ) (R F : Finset (Finset V)) : Prop :=
  R ⊆ F ∧ LinearIndependent (ZMod 2) (fun B : ↥R => boundary k B.val) ∧ SpansBoundaries k R F

def Covers (F : Finset (Finset V)) : Prop :=
  ∀ p ∈ G.body b, ∃ B ∈ F, G.Realizes (rounded b B) p

/-- Theorem 6.2, with both existence and the bound for every choice of basis. -/
def BasisClaim : Prop :=
  G.Valid b → 1 ≤ k → (∑ v, frac b v) = (k : ℝ) →
  (∀ F R : Finset (Finset V), F ⊆ G.options b k (terminals b) →
      R ⊆ F → SpansBoundaries k R F →
      ∀ p ∈ G.body b, (∃ B ∈ F, G.Realizes (rounded b B) p) →
        ∃ B ∈ R, G.Realizes (rounded b B) p) ∧
  (∀ A ⊆ terminals b, (∑ v ∈ terminals b \ A, frac b v) < 1 →
      (∃ R, BoundaryBasis k R (G.options b k A)) ∧
      ∀ R, BoundaryBasis k R (G.options b k A) →
        G.Covers b R ∧ R.card ≤ (A.card - 1).choose (k - 1))

end Net
end Networks
