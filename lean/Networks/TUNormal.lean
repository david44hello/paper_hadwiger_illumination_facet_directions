-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Normalizing the maximal minors by a column basis

The inverse of a column basis puts the identity among the columns. Completing
with identity columns now gives the required bounds for entries and for
two-row minors. In particular, two rows have a fixed relative sign wherever
both are nonzero.
-/

@[expose] public section

noncomputable section
namespace Networks
namespace TU

open Matrix

variable {r m : ℕ}

def Ternary (x : ℝ) : Prop := x = 0 ∨ x = 1 ∨ x = -1

structure Normal (N : Matrix (Fin r) (Fin m) ℝ) : Prop where
  basisCols : ∃ f : Fin r → Fin m, N.submatrix id f = 1
  minor : ∀ g : Fin r → Fin m, Ternary (N.submatrix id g).det

theorem exists_basisCols (A : Matrix (Fin r) (Fin m) ℝ)
    (hli : LinearIndependent ℝ (fun i => A i)) :
    ∃ f : Fin r → Fin m, (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, c, hc, hspan, hlin⟩ := exists_linearIndependent' ℝ A.col
  let := Fintype.ofInjective c hc
  have hrow : LinearIndependent ℝ A.row := hli
  have hcard : Fintype.card κ = Fintype.card (Fin r) := by
    rw [← finrank_span_eq_card hlin, hspan, finrank_span_range_col, hrow.rank_matrix]
  let e := Fintype.equivOfCardEq hcard.symm
  refine ⟨c ∘ e, ?_⟩
  apply isUnit_iff_ne_zero.mp
  rw [← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
  exact hlin.comp e e.injective

theorem normalize (A : Matrix (Fin r) (Fin m) ℝ)
    (hli : LinearIndependent ℝ (fun i => A i))
    (hminor : ∀ f g : Fin r → Fin m, (A.submatrix id f).det ≠ 0 →
      (A.submatrix id g).det ≠ 0 → |(A.submatrix id f).det| = |(A.submatrix id g).det|) :
    ∃ P : Matrix (Fin r) (Fin r) ℝ, IsUnit P ∧ Normal (P * A) := by
  obtain ⟨f, hf⟩ := exists_basisCols A hli
  let B := A.submatrix id f
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hf
  have hmul (g : Fin r → Fin m) :
      (B⁻¹ * A).submatrix id g = B⁻¹ * A.submatrix id g := rfl
  refine ⟨B⁻¹, (isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det_iff.mpr hB),
    ⟨f, (hmul f).trans (nonsing_inv_mul B hB)⟩, fun g => ?_⟩
  rw [hmul, det_mul]
  by_cases hg : (A.submatrix id g).det = 0
  · exact .inl (by rw [hg, mul_zero])
  right
  have heq : |B⁻¹.det * (A.submatrix id g).det| = |(1 : ℝ)| := by
    rw [abs_mul, hminor g f hg hf, ← abs_mul]
    exact congrArg abs (det_nonsing_inv_mul_det B hB)
  exact abs_eq_abs.mp heq

theorem Normal.entry {N : Matrix (Fin r) (Fin m) ℝ} (h : Normal N)
    (i : Fin r) (e : Fin m) : Ternary (N i e) := by
  obtain ⟨f, hf⟩ := h.basisCols
  have hdet := h.minor (Function.update f i e)
  have heq : N.submatrix id (Function.update f i e) =
      (1 : Matrix (Fin r) (Fin r) ℝ).updateCol i (N.col e) := by
    rw [← hf]
    ext j k
    by_cases hk : k = i
    · subst k
      simp [Matrix.col]
    · simp [hk]
  rw [heq, ← cramer_apply, cramer_one] at hdet
  exact hdet

/-- A pair of rows has all its two-column determinants in the same three values. -/
def PairMinors (x y : Fin m → ℝ) : Prop :=
  ∀ i j, Ternary (x i * y j - x j * y i)

theorem Normal.two {N : Matrix (Fin 2) (Fin m) ℝ} (h : Normal N) :
    PairMinors (N 0) (N 1) := by
  intro i j
  simpa [det_fin_two] using h.minor ![i, j]

theorem Normal.pairs {N : Matrix (Fin 3) (Fin m) ℝ} (h : Normal N) :
    PairMinors (N 0) (N 1) ∧ PairMinors (N 0) (N 2) ∧ PairMinors (N 1) (N 2) := by
  obtain ⟨b, hb⟩ := h.basisCols
  have hb' (i j : Fin 3) : N i (b j) = if i = j then 1 else 0 :=
    (congrArg (fun M => M i j) hb).trans Matrix.one_apply
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · simpa [det_fin_three, hb'] using h.minor ![i, j, b 2]
  · simpa [det_fin_three, hb'] using h.minor ![i, b 1, j]
  · simpa [det_fin_three, hb'] using h.minor ![b 0, i, j]

def IsSign (x : ℝ) : Prop := x = 1 ∨ x = -1

variable {x y : ℝ}

theorem Ternary.sign (hx : Ternary x) (hn : x ≠ 0) : IsSign x := hx.resolve_left hn

theorem IsSign.mul (hx : IsSign x) (hy : IsSign y) : IsSign (x * y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [IsSign]

theorem IsSign.ne_zero (hx : IsSign x) : x ≠ 0 := by
  rcases hx with rfl | rfl <;> norm_num

theorem IsSign.mul_ternary (hx : IsSign x) (hy : Ternary y) : Ternary (x * y) := by
  rcases hy with hy | hy
  · exact .inl (by rw [hy, mul_zero])
  · exact .inr (hx.mul hy)

theorem IsSign.neg (hx : IsSign x) : IsSign (-x) := by
  rcases hx with rfl | rfl <;> norm_num [IsSign]

theorem IsSign.eq_of_sub (hx : IsSign x) (hy : IsSign y) (hs : Ternary (x - y)) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [Ternary] at *

theorem IsSign.eq_neg_of_ne (hx : IsSign x) (hy : IsSign y) (h : x ≠ y) : x = -y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at *

theorem IsSign.not_twice (hx : IsSign x) : ¬ Ternary (-(2 * x)) := by
  rcases hx with rfl | rfl <;> norm_num [Ternary]

/-- A common relative sign on the intersection of two row supports. -/
structure Fits (u v : Fin m → ℝ) (p : ℝ) : Prop where
  sign : IsSign p
  eq : ∀ i, u i ≠ 0 → v i ≠ 0 → u i = p * v i

theorem PairMinors.fits {u v : Fin m → ℝ} (h : PairMinors u v)
    (hu : ∀ i, Ternary (u i)) (hv : ∀ i, Ternary (v i)) : ∃ p, Fits u v p := by
  by_cases hboth : ∃ j, u j ≠ 0 ∧ v j ≠ 0
  · obtain ⟨j, hj, hj'⟩ := hboth
    have uj := (hu j).sign hj
    have vj := (hv j).sign hj'
    refine ⟨u j * v j, uj.mul vj, fun i hi hi' => ?_⟩
    have he := (((hu i).sign hi).mul vj).eq_of_sub (uj.mul ((hv i).sign hi')) (h i j)
    rcases vj with hvj | hvj <;> rw [hvj] at he ⊢ <;> simp at he ⊢
    · exact he
    · exact neg_eq_iff_eq_neg.mp he
  · exact ⟨1, .inl rfl, fun i hi hi' => (hboth ⟨i, hi, hi'⟩).elim⟩

/-- The outer positions cannot both be occupied with the middle one empty. -/
def Interval (u v w : Fin m → ℝ) : Prop := ∀ i, u i ≠ 0 → w i ≠ 0 → v i ≠ 0

/-- When all pair signs are consistent, at least one of the three pair supports
is absent. Otherwise the three witnesses give determinant of modulus two. -/
theorem Normal.interval {N : Matrix (Fin 3) (Fin m) ℝ} (h : Normal N)
    {p q t : ℝ} (hp : Fits (N 0) (N 1) p) (hq : Fits (N 0) (N 2) q)
    (ht : Fits (N 1) (N 2) t) (hs : p * t = q) :
    Interval (N 0) (N 2) (N 1) ∨ Interval (N 0) (N 1) (N 2) ∨
      Interval (N 1) (N 0) (N 2) := by
  by_contra! hbad
  obtain ⟨hi, hj, hk⟩ := hbad
  unfold Interval at hi hj hk
  push Not at hi hj hk
  obtain ⟨i, hi0, hi1, hi2⟩ := hi
  obtain ⟨j, hj0, hj2, hj1⟩ := hj
  obtain ⟨k, hk1, hk2, hk0⟩ := hk
  have hdet : (N.submatrix id ![i, j, k]).det =
      -(2 * (N 0 j * N 1 i * N 2 k)) := by
    simp [det_fin_three, hi2, hj1, hk0, hp.eq i hi0 hi1, hq.eq j hj0 hj2, ht.eq k hk1 hk2, ← hs]
    ring
  have hsign := (((h.entry 0 j).sign hj0).mul ((h.entry 1 i).sign hi1)).mul
    ((h.entry 2 k).sign hk2)
  exact hsign.not_twice (hdet ▸ h.minor ![i, j, k])

end TU
end Networks
