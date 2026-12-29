-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.TUClass
public import Mathlib.Data.Fintype.BigOperators

/-! # Realizing reduced incidence columns by a connected network -/

@[expose] public section

noncomputable section
namespace Networks
namespace TU

open Matrix Finset

variable {r m : ℕ}

/-- The vertex at which a column takes the given sign, or the omitted vertex.
A zero column has both ends at the omitted vertex. -/
def endpoint (v : Fin r → ℝ) (s : ℝ) : Option (Fin r) := by
  classical
  exact if h : ∃ i, v i = s then some h.choose else none

theorem Reduced.endpoint_eq {v : Fin r → ℝ} (h : Reduced v) {s : ℝ} (hs : s ≠ 0)
    (i : Fin r) : endpoint v s = some i ↔ v i = s := by
  unfold endpoint
  split
  next hex =>
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact hex.choose_spec
    intro hi
    by_contra hne
    have hop := h.opposite hex.choose i hne (by rwa [hex.choose_spec]) (by rwa [hi])
    rw [hex.choose_spec, hi] at hop
    exact hs (by linarith)
  next hex =>
    exact ⟨by simp, fun hi => (hex ⟨i, hi⟩).elim⟩

/-- The incidence matrix with the row at `none` deleted. -/
def incidence (G : Net (Option (Fin r)) (Fin m)) : Matrix (Fin r) (Fin m) ℝ :=
  Matrix.of fun i e =>
    (if G.left e = some i then 1 else 0) - (if G.right e = some i then 1 else 0)

theorem realize {M : Matrix (Fin r) (Fin m) ℝ} (hM : ∀ e, Reduced (M.col e)) :
    ∃ G : Net (Option (Fin r)) (Fin m), incidence G = M := by
  refine ⟨⟨fun e => endpoint (M.col e) 1, fun e => endpoint (M.col e) (-1)⟩, ?_⟩
  ext i e
  change (if endpoint (M.col e) 1 = some i then (1 : ℝ) else 0) -
    (if endpoint (M.col e) (-1) = some i then 1 else 0) = M.col e i
  simp only [(hM e).endpoint_eq one_ne_zero, (hM e).endpoint_eq (neg_ne_zero.mpr one_ne_zero)]
  rcases (hM e).ternary i with h | h | h <;> rw [h] <;> norm_num

variable (G : Net (Option (Fin r)) (Fin m))

theorem vecMul_incidence (w : Option (Fin r) → ℝ) (e : Fin m) :
    ((fun i => w (some i) - w none) ᵥ* incidence G) e = w (G.left e) - w (G.right e) := by
  have hsum (v : Option (Fin r)) :
      (∑ i, (w (some i) - w none) * (if v = some i then (1 : ℝ) else 0)) =
        w v - w none := by
    cases v <;> simp
  simp only [vecMul, dotProduct, incidence, of_apply, mul_sub, sum_sub_distrib, hsum]
  ring

/-- A cut without crossing edges would give a nonzero linear dependence
among the reduced incidence rows, by subtracting the value at `none`. -/
theorem connected (hinj : Function.Injective (fun y => y ᵥ* incidence G)) : G.Connected := by
  intro S hS
  by_contra hnone
  have hcut (e) : G.left e ∈ S ↔ G.right e ∈ S := by
    by_contra hc
    exact hnone ⟨e, mem_univ e, hc⟩
  let w : Option (Fin r) → ℝ := fun v => if v ∈ S then 1 else 0
  have hzero : (fun i => w (some i) - w none) = 0 := by
    apply hinj
    funext e
    simp only [vecMul_incidence G w, zero_vecMul]
    simp [w, hcut]
  have hconst (v : Option (Fin r)) : w v = w none := by
    cases v with
    | none => rfl
    | some i => exact sub_eq_zero.mp (congrFun hzero i)
  obtain ⟨u, hu⟩ := hS.1
  apply hS.2
  apply eq_univ_of_forall
  intro v
  by_contra hv
  have h := (hconst u).trans (hconst v).symm
  simp [w, hu, hv] at h

theorem total_some (x : Fin m → ℝ) (i : Fin r) :
    G.total x (some i) = (incidence G *ᵥ x) i + G.total 0 (some i) := by
  simp only [Net.total, mulVec, dotProduct, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold Net.share
  simp only [incidence, of_apply, Pi.zero_apply]
  split_ifs <;> ring

theorem total_sum (x : Fin m → ℝ) :
    (∑ v, G.total x v) = (m : ℝ) := by
  unfold Net.total Net.share
  rw [sum_comm]
  simp [sum_add_distrib]

/-- The omitted total follows from conservation of the sum of all shares. -/
theorem total_eq_iff (x y : Fin m → ℝ) :
    G.total x = G.total y ↔ incidence G *ᵥ x = incidence G *ᵥ y := by
  have hsome (i) : G.total x (some i) = G.total y (some i) ↔
      (incidence G *ᵥ x) i = (incidence G *ᵥ y) i := by
    rw [total_some G x, total_some G y, add_left_inj]
  constructor
  · intro heq
    exact funext fun i => (hsome i).mp (congrFun heq _)
  intro heq
  have hs (i) := (hsome i).mpr (congrFun heq i)
  funext v
  cases v with
  | some i => exact hs i
  | none =>
    have h := (total_sum G x).trans (total_sum G y).symm
    simp only [Fintype.sum_option, hs, add_left_inj] at h
    exact h

/-- Realize the exact cube section as a network body on one more vertex
than the number of independent equations. -/
theorem Graphic.network {A : Matrix (Fin r) (Fin m) ℝ} (hg : Graphic A)
    (hli : LinearIndependent ℝ (fun i => A i)) (a : Fin r → ℝ) :
    ∃ (G : Net (Option (Fin r)) (Fin m)) (b : Option (Fin r) → ℝ),
      G.Connected ∧ G.body b =
        {x | (∀ e, x e ∈ Set.Icc (0 : ℝ) 1) ∧ A.mulVec x = a} := by
  obtain ⟨R, hR, hcol⟩ := hg
  obtain ⟨H, hH⟩ := realize hcol
  have hrow : LinearIndependent ℝ A.row := hli
  obtain ⟨y, hy⟩ := hrow.mulVec_surjective a
  refine ⟨H, H.total y, connected H ?_, ?_⟩
  · rw [hH]
    intro u v huv
    change u ᵥ* (R * A) = v ᵥ* (R * A) at huv
    rw [← vecMul_vecMul, ← vecMul_vecMul] at huv
    exact (vecMul_injective_iff_isUnit.mpr hR) ((vecMul_injective_iff.mpr hrow) huv)
  · ext x
    simp only [Net.body, Set.mem_ofPred_eq, total_eq_iff, hH, ← mulVec_mulVec, hy,
      (mulVec_injective_iff_isUnit.mpr hR).eq_iff]

end TU
end Networks
