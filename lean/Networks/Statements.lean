-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.BasisStatement
public import Networks.Circular
public import Networks.IntegralAngles
public import Networks.CosMoment
public import Networks.Extensions

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

/-- The terminal alternative of Theorem 1.1. -/
def Few (b : V → ℝ) : Prop :=
  (terminals b).card ≤ 5 ∨ (terminals b).card = 6 ∧
    ∃ i ∈ terminals b, ∃ j ∈ terminals b, frac b i ≠ frac b j

/-- Theorem 1.1. Equal shares give exactly half of each degree. -/
def MainClaim (b : V → ℝ) : Prop :=
  G.Valid b →
    1 ≤ G.dim ∧ affineDim (G.body b) = G.dim ∧
    ((Fintype.card V ≤ 6 ∨ Few b ∨ (∃ f, G.NoAlternation f) ∨
      G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
        Hadwiger (G.body b) G.dim) ∧
    ((G.Packing 9 ∨ (G.total (fun _ => 1/2) = b ∧ G.Packing 4)) →
        illuminationNumber (G.body b) < 2^G.dim)

/-- Corollary 1.2, stated for nonzero maximal minors of equal absolute value. -/
def MinorClaim {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℝ) (a : Fin r → ℝ) : Prop :=
  1 ≤ m → r ≤ 3 → LinearIndependent ℝ (fun i => A i) →
  (∀ f g : Fin r → Fin m, (A.submatrix id f).det ≠ 0 → (A.submatrix id g).det ≠ 0 →
    |(A.submatrix id f).det| = |(A.submatrix id g).det|) →
  let K := {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a}
  FullRange K → 1 ≤ m - r ∧ affineDim K = m - r ∧ Hadwiger K (m - r)

/-- Theorem 4.4. Terminal disconnection is tested after deleting all other terminals. -/
def ExtensionsClaim (b : V → ℝ) (k : ℕ) (A B : Finset V) (x y : V) : Prop :=
  G.Valid b → (∑ v, frac b v) = (k : ℝ) →
  terminals b = insert x (insert y (A ∪ B)) →
  Disjoint A B → x ∉ A ∪ B → y ∉ A ∪ B → x ≠ y → A.card + 1 = k →
  (∑ v ∈ A, (1 - frac b v)) ≤ 1 → (∑ v ∈ B, frac b v) ≤ 1 →
  ((∑ v ∈ A, (1 - frac b v)) = 1 → G.TerminalDisconnected (terminals b) A) →
  ((∑ v ∈ B, frac b v) = 1 → G.TerminalDisconnected (terminals b) B) →
  Hadwiger (G.body b) G.dim

/-- Theorem 7.2. A spare vertex or a singleton is needed only for the final assertion. -/
def BlockClaim (b : V → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset V) : Prop :=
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
    illuminationNumber (G.body b) < 2^G.dim)

end Net
end Networks
