-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

noncomputable section
namespace Networks

open SlabsIllumination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coefficients of the affine relations among the heights on `K`. -/
def heightRelations {m : ℕ} (K : Set E) (h : Fin m → (E →ᵃ[ℝ] ℝ)) :
    Submodule ℝ (Fin m → ℝ) :=
  Submodule.span ℝ {c | ∃ b : ℝ, ∀ x ∈ K, ∑ j, c j * h j x = b}

/-- Corollary 1.3, for normalized heights indexed by the facet directions. -/
def Net.FacetsClaim (K : Set E) (d : ℕ) (W : Fin (d + 3) → Submodule ℝ E)
    (h : Fin (d + 3) → (E →ᵃ[ℝ] ℝ)) : Prop :=
  IsPolytope K → 1 ≤ d → affineDim K = d →
  Function.Injective W → Set.range W = facetDirections K →
  (∀ i, IsDirectionHeight K (W i) (h i)) →
  Module.finrank ℝ (heightRelations K h) = 3 ∧
  ∀ A : Matrix (Fin 3) (Fin (d + 3)) ℝ, LinearIndependent ℝ (fun i => A i) →
    (∀ i, A i ∈ heightRelations K h) →
    (∀ f g : Fin 3 → Fin (d + 3), (A.submatrix id f).det ≠ 0 → (A.submatrix id g).det ≠ 0 →
      |(A.submatrix id f).det| = |(A.submatrix id g).det|) →
    illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K)

end Networks
