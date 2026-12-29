-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.ParityInject
public import Networks.HalfMatch

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] (M : Net V I)

/-- The two incidences of every matching edge have distinct labels. -/
def ports (M : Net V I) (u : I × Bool) : V :=
  if u.2 then M.left u.1 else M.right u.1

def Matching (M : Net V I) (D : Finset V) : Prop :=
  Function.Injective M.ports ∧ univ.image M.ports = D

def Paired (M : Net V I) (u v : V) : Prop :=
  ∃ i, (M.left i = u ∧ M.right i = v) ∨ (M.left i = v ∧ M.right i = u)

def loopCount (M : Net V I) (T : Finset E) : ℕ := by
  classical
  exact (T.filter fun e => M.Paired (G.left e) (G.right e)).card

def onEdges (T : Finset E) : Net V (↥T) :=
  ⟨fun e => G.left e, fun e => G.right e⟩

/-- Identify the ends of the matching. Right ends become isolated vertices
and have zero rows in the new incidence matrix. -/
def foldVertex (M : Net V I) (v : V) : V := by
  classical
  exact if h : ∃ i, M.right i = v then M.left h.choose else v

def folded (M : Net V I) : Net V E :=
  ⟨M.foldVertex ∘ G.left, M.foldVertex ∘ G.right⟩

abbrev F₂ := ZMod 2

def Coord (R : Finset E) : (E → F₂) →ₗ[F₂] (↥R → F₂) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def TwoLists (D : (I → F₂) →ₗ[F₂] (E → F₂)) (l : ℕ) : Prop :=
  ∃ A B : Finset E, Disjoint A B ∧ A.card = Fintype.card I ∧ B.card = l ∧
    Function.Bijective ((Coord A).comp D) ∧ Function.Surjective ((Coord B).comp D)

def PathBits (M : Net V I) (D : (I → F₂) →ₗ[F₂] (E → F₂)) : Prop :=
  (∀ x, G.incidence (D x) = M.incidence x) ∧ Function.Injective D ∧
  LinearMap.range D = LinearMap.ker (G.folded M).incidence

end Net
end Networks
