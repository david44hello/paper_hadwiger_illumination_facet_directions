-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.TUNormal
public import Mathlib.Tactic.FinCases

/-! # Reduced incidence columns in ranks one through three -/

@[expose] public section

noncomputable section
namespace Networks
namespace TU

open Matrix

variable {r m : ℕ}

def Opposite (x y : ℝ) : Prop := x ≠ 0 → y ≠ 0 → x = -y
def Agree (x y : ℝ) : Prop := x ≠ 0 → y ≠ 0 → x = y

theorem Opposite.symm {x y : ℝ} (h : Opposite x y) : Opposite y x :=
  fun hy hx => by rw [h hx hy, neg_neg]

theorem Agree.symm {x y : ℝ} (h : Agree x y) : Agree y x :=
  fun hy hx => (h hx hy).symm

/-- Columns of a directed incidence matrix with one row omitted, allowing loops. -/
structure Reduced (v : Fin r → ℝ) : Prop where
  ternary : ∀ i, Ternary (v i)
  opposite : ∀ i j, i ≠ j → Opposite (v i) (v j)

def Graphic (N : Matrix (Fin r) (Fin m) ℝ) : Prop :=
  ∃ R : Matrix (Fin r) (Fin r) ℝ, IsUnit R ∧ ∀ e, Reduced ((R * N).col e)

theorem Fits.agree {u v : Fin m → ℝ} {p : ℝ} (h : Fits u v p) (e : Fin m) :
    Agree (u e) (p * v e) :=
  fun hu hv => h.eq e hu (right_ne_zero_of_mul hv)

theorem Fits.opposite {u v : Fin m → ℝ} {p : ℝ} (h : Fits u v p) (e : Fin m) :
    Opposite (u e) (-p * v e) := by
  intro hu hv
  rw [h.eq e hu (right_ne_zero_of_mul hv), neg_mul, neg_neg]

theorem Normal.graphic_one {N : Matrix (Fin 1) (Fin m) ℝ} (h : Normal N) : Graphic N := by
  refine ⟨1, isUnit_one, ?_⟩
  rw [Matrix.one_mul]
  exact fun e => ⟨fun i => h.entry i e, fun _ _ hij => (hij (Subsingleton.elim _ _)).elim⟩

theorem Normal.graphic_two {N : Matrix (Fin 2) (Fin m) ℝ} (h : Normal N) : Graphic N := by
  obtain ⟨p, hp⟩ := h.two.fits (h.entry 0) (h.entry 1)
  refine ⟨!![1, 0; 0, -p], ?_, fun e => ?_⟩
  · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [det_fin_two, hp.sign.ne_zero]
  have hcol : (!![1, 0; 0, -p] * N).col e = ![N 0 e, -p * N 1 e] := by
    funext i
    change (!![1, 0; 0, -p] * N) i e = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> simp
  rw [hcol]
  constructor
  · intro i
    fin_cases i
    · exact h.entry 0 e
    · exact hp.sign.neg.mul_ternary (h.entry 1 e)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact hp.opposite e
      | exact (hp.opposite e).symm

structure Triple (x y z : ℝ) : Prop where
  tx : Ternary x
  ty : Ternary y
  tz : Ternary z
  xy : Opposite x y
  xz : Opposite x z
  yz : Opposite y z

theorem Triple.reduced {v : Fin 3 → ℝ} (h : Triple (v 0) (v 1) (v 2)) : Reduced v := by
  constructor
  · intro i
    fin_cases i
    · exact h.tx
    · exact h.ty
    · exact h.tz
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | exact h.xy
      | exact h.xz
      | exact h.yz
      | exact h.xy.symm
      | exact h.xz.symm
      | exact h.yz.symm

/-- A signed interval on three positions has a reduced incidence vector of
successive differences on the four-vertex path. -/
theorem path_column {x y z : ℝ} (hx : Ternary x) (hy : Ternary y) (hz : Ternary z)
    (hxy : Agree x y) (hyz : Agree y z) (hgap : x ≠ 0 → z ≠ 0 → y ≠ 0) :
    Triple x (y - x) (z - y) := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl <;> norm_num [Agree] at * <;>
    constructor <;> norm_num [Opposite, Ternary]

theorem graphic_of_triples {N : Matrix (Fin 3) (Fin m) ℝ}
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hu : R.det ≠ 0)
    (hc : ∀ e, Triple ((R * N) 0 e) ((R * N) 1 e) ((R * N) 2 e)) :
    Graphic N :=
  ⟨R, (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu),
    fun e => Triple.reduced (v := (R * N).col e) (hc e)⟩

variable {N : Matrix (Fin 3) (Fin m) ℝ} {p q t : ℝ}

/-- The relative signs can be made opposite by row sign changes alone.
The normalized basis then represents a star. -/
theorem Normal.star (h : Normal N) (hp : Fits (N 0) (N 1) p) (hq : Fits (N 0) (N 2) q)
    (ht : Fits (N 1) (N 2) t) (hs : p * t = -q) : Graphic N := by
  apply graphic_of_triples !![1, 0, 0; 0, -p, 0; 0, 0, -q]
  · simp [det_fin_three, hp.sign.ne_zero, hq.sign.ne_zero]
  intro e
  have hyz : Opposite (-p * N 1 e) (-q * N 2 e) := by
    intro hy hz
    rw [ht.eq e (right_ne_zero_of_mul hy) (right_ne_zero_of_mul hz), neg_mul,
      ← mul_assoc, hs]
  have hcol := Triple.mk (h.entry 0 e) (hp.sign.neg.mul_ternary (h.entry 1 e))
    (hq.sign.neg.mul_ternary (h.entry 2 e)) (hp.opposite e) (hq.opposite e) hyz
  simpa [↓Matrix.mul_apply, Fin.sum_univ_three] using hcol

/-- When all signs can be made equal on each column support, take successive
differences in the order supplied by the missing pair support. -/
theorem Normal.path (h : Normal N) (hp : Fits (N 0) (N 1) p) (hq : Fits (N 0) (N 2) q)
    (ht : Fits (N 1) (N 2) t) (hs : p * t = q) : Graphic N := by
  have hyz (e) : Agree (p * N 1 e) (q * N 2 e) := by
    intro hy hz
    rw [ht.eq e (right_ne_zero_of_mul hy) (right_ne_zero_of_mul hz), ← mul_assoc, hs]
  have ty (e) := hp.sign.mul_ternary (h.entry 1 e)
  have tz (e) := hq.sign.mul_ternary (h.entry 2 e)
  rcases h.interval hp hq ht hs with hgap | hgap | hgap
  · apply graphic_of_triples !![1, 0, 0; -1, 0, q; 0, p, -q]
    · simp [det_fin_three, hp.sign.ne_zero, hq.sign.ne_zero]
    intro e
    have hcol := path_column (h.entry 0 e) (tz e) (ty e) (hq.agree e) (hyz e).symm
      (fun hx hy => mul_ne_zero hq.sign.ne_zero (hgap e hx (right_ne_zero_of_mul hy)))
    simpa [↓Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg, add_comm] using hcol
  · apply graphic_of_triples !![1, 0, 0; -1, p, 0; 0, -p, q]
    · simp [det_fin_three, hp.sign.ne_zero, hq.sign.ne_zero]
    intro e
    have hcol := path_column (h.entry 0 e) (ty e) (tz e) (hp.agree e) (hyz e)
      (fun hx hz => mul_ne_zero hp.sign.ne_zero (hgap e hx (right_ne_zero_of_mul hz)))
    simpa [↓Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg, add_comm] using hcol
  · apply graphic_of_triples !![0, p, 0; 1, -p, 0; -1, 0, q]
    · simp [det_fin_three, hp.sign.ne_zero, hq.sign.ne_zero]
    intro e
    have hcol := path_column (ty e) (h.entry 0 e) (tz e) (hp.agree e).symm (hq.agree e)
      (fun hy hz => hgap e (right_ne_zero_of_mul hy) (right_ne_zero_of_mul hz))
    simpa [↓Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg, add_comm] using hcol

/-- Let `p, q, t` be the relative signs for row pairs 01, 02, 12. An empty
intersection permits either sign. If `p * t = q`, scaling rows by `1, p, q`
gives constant signs on each support and the determinant argument gives a
path order. Otherwise scaling by `1, -p, -q` makes every pair opposite. -/
theorem Normal.graphic_three (h : Normal N) : Graphic N := by
  obtain ⟨hxy, hxz, hyz⟩ := h.pairs
  obtain ⟨p, hp⟩ := hxy.fits (h.entry 0) (h.entry 1)
  obtain ⟨q, hq⟩ := hxz.fits (h.entry 0) (h.entry 2)
  obtain ⟨t, ht⟩ := hyz.fits (h.entry 1) (h.entry 2)
  by_cases hs : p * t = q
  · exact h.path hp hq ht hs
  · exact h.star hp hq ht ((hp.sign.mul ht.sign).eq_neg_of_ne hq.sign hs)

/-- Any such system of one to three independent equations is row equivalent
to a reduced incidence matrix. No change of cube coordinates is needed. -/
theorem graphic {A : Matrix (Fin r) (Fin m) ℝ} (hr₀ : 1 ≤ r) (hr : r ≤ 3)
    (hli : LinearIndependent ℝ (fun i => A i))
    (hminor : ∀ f g : Fin r → Fin m, (A.submatrix id f).det ≠ 0 →
      (A.submatrix id g).det ≠ 0 → |(A.submatrix id f).det| = |(A.submatrix id g).det|) :
    Graphic A := by
  obtain ⟨P, hP, hn⟩ := normalize A hli hminor
  have hg : Graphic (P * A) := by
    have hr' : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hr' with rfl | rfl | rfl
    · exact hn.graphic_one
    · exact hn.graphic_two
    · exact hn.graphic_three
  obtain ⟨R, hR, hcol⟩ := hg
  refine ⟨R * P, hR.mul hP, ?_⟩
  rw [Matrix.mul_assoc]
  exact hcol

end TU
end Networks
