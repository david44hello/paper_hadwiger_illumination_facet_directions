-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Main
public import Networks.Minor
public import Networks.Facets
public import Networks.Blocks
public import Networks.Selection

@[expose] public section

noncomputable section
open Finset SlabsIllumination
namespace Networks.Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Theorem 1.1. Take a full-range section of a finite connected loopless multigraph
with at least two vertices and at least one edge. The sharp bound holds under
any of the alternatives below. The two packing alternatives give strictness. -/
theorem main (G : Net V E) (b : V → ℝ) :
  G.Valid b →
    1 ≤ G.dim ∧ affineDim (G.body b) = G.dim ∧
    ((Fintype.card V ≤ 6 ∨ Few b ∨ (∃ f, G.NoAlternation f) ∨
      G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
        Hadwiger (G.body b) G.dim) ∧
    ((G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
        illuminationNumber (G.body b) < 2^G.dim) := by
  exact G.main_result b

/-- Corollary 1.2. Take a full-range section of a cube with at least one coordinate.
The coefficient matrix has at most three rows, all independent, and all its
nonzero maximal minors have the same absolute value. The right side is real. -/
theorem minor {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (a : Fin r → ℝ) :
  1 ≤ m → r ≤ 3 → LinearIndependent ℝ (fun i => A i) →
  (∀ f g : Fin r → Fin m, (A.submatrix id f).det ≠ 0 → (A.submatrix id g).det ≠ 0 →
    |(A.submatrix id f).det| = |(A.submatrix id g).det|) →
  let K := {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a}
  FullRange K → 1 ≤ m - r ∧ affineDim K = m - r ∧ Hadwiger K (m - r) := by
  exact minor_bound A a

/-- Corollary 1.3. For a polytope of dimension d ≥ 1 in a finite-dimensional real
normed space, take one normalized height for each of exactly d + 3 facet directions. The relation space has
dimension three. The illumination conclusion uses the equal-modulus condition
on nonzero maximal minors of an independent triple of relations. -/
theorem facets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (K : Set X) (d : ℕ) (W : Fin (d + 3) → Submodule ℝ X)
    (h : Fin (d + 3) → (X →ᵃ[ℝ] ℝ)) :
  IsPolytope K → 1 ≤ d → affineDim K = d →
  Function.Injective W → Set.range W = facetDirections K →
  (∀ i, IsDirectionHeight K (W i) (h i)) →
  Module.finrank ℝ (heightRelations K h) = 3 ∧
  ∀ A : Matrix (Fin 3) (Fin (d + 3)) ℝ, LinearIndependent ℝ (fun i => A i) →
    (∀ i, A i ∈ heightRelations K h) →
    (∀ f g : Fin 3 → Fin (d + 3), (A.submatrix id f).det ≠ 0 → (A.submatrix id g).det ≠ 0 →
      |(A.submatrix id f).det| = |(A.submatrix id g).det|) →
    illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) := by
  exact facets_result K d W h

/-- Theorem 4.4. Assume full range on a finite connected loopless multigraph with
at least two vertices and one edge. For total fractional mass k, partition the
terminals as A, two distinct singletons and B, with card A + 1 = k. The total
shortfall on A and mass on B are each at most one. At equality the corresponding
set must induce a disconnected terminal subgraph. Empty end sets are allowed. -/
theorem extensions_bound (G : Net V E) (b : V → ℝ) (k : ℕ) (A B : Finset V) (x y : V) :
  G.Valid b → (∑ v, frac b v) = (k : ℝ) →
  terminals b = insert x (insert y (A ∪ B)) →
  Disjoint A B → x ∉ A ∪ B → y ∉ A ∪ B → x ≠ y → A.card + 1 = k →
  (∑ v ∈ A, (1 - frac b v)) ≤ 1 → (∑ v ∈ B, frac b v) ≤ 1 →
  ((∑ v ∈ A, (1 - frac b v)) = 1 → G.TerminalDisconnected (terminals b) A) →
  ((∑ v ∈ B, frac b v) = 1 → G.TerminalDisconnected (terminals b) B) →
  Hadwiger (G.body b) G.dim := by
  exact G.extensions_result b k A B x y

/-- Theorem 6.2. Assume full range on a finite connected loopless multigraph with
at least two vertices and one edge, with total fractional mass k ≥ 1. For a family
of usable k-subsets of terminals, a subfamily spanning its binary boundaries
retains coverage of the points of the section. If A is a subset of the terminals
with omitted fractional mass less than one, every boundary basis of the usable
k-subsets in A covers the section and has at most choose(card A − 1, k − 1) members. -/
theorem basis (G : Net V E) (b : V → ℝ) (k : ℕ) :
  G.Valid b → 1 ≤ k → (∑ v, frac b v) = (k : ℝ) →
  (∀ F R : Finset (Finset V), F ⊆ G.options b k (terminals b) →
      R ⊆ F → SpansBoundaries k R F →
      ∀ p ∈ G.body b, (∃ B ∈ F, G.Realizes (rounded b B) p) →
        ∃ B ∈ R, G.Realizes (rounded b B) p) ∧
  (∀ A ⊆ terminals b, (∑ v ∈ terminals b \ A, frac b v) < 1 →
      (∃ R, BoundaryBasis k R (G.options b k A)) ∧
      ∀ R, BoundaryBasis k R (G.options b k A) →
        G.Covers b R ∧ R.card ≤ (A.card - 1).choose (k - 1)) := by
  exact G.basis_selection b k

/-- Theorem 7.2. Assume full range on a finite connected loopless multigraph with
at least two vertices and one edge. Take k disjoint nonempty terminal blocks,
where k ≥ 1 is the total fractional mass. Require total positive shortage below
one and the strict block cut test below. Every positive fractional packing weight
gives a product bound. At weight 22/5, a singleton block or an unused vertex
gives strict inequality. -/
theorem block_bound (G : Net V E) (b : V → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V) :
  G.Valid b → 1 ≤ Fintype.card ι → (∑ v, frac b v) = (Fintype.card ι : ℝ) →
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) → (∀ i, (B i).Nonempty) →
  (∀ i, B i ⊆ terminals b) →
  (∑ i, max (0 : ℝ) (1 - ∑ v ∈ B i, frac b v)) < 1 →
  (∀ S : Finset V, Proper S →
    (∑ v ∈ S, floorVec b v) + (univ.filter fun i => (B i ∩ S).Nonempty).card < G.capacity S) →
  (∀ t : ℝ, 0 < t → G.Packing t →
    (illuminationNumber (G.body b) : ℝ) / 2^G.dim ≤
    (2 * Networks.pMoment t)^(Fintype.card V - 1) *
        ∏ i, Real.sqrt (((B i).card : ℝ) + t/(t+2) * (B i).card * ((B i).card - 1 : ℝ))) ∧
  (G.Packing (22/5) → ((∃ i, (B i).card = 1) ∨ ∃ v, ∀ i, v ∉ B i) →
    illuminationNumber (G.body b) < 2^G.dim) := by
  exact G.blocks b B

end Networks.Net
end
