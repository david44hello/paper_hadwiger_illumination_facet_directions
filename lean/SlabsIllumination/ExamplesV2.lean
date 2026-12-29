-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Paper.StatementsV2

/-!
# Non-Vacuous Compiled Witnesses for `DefsV2`

Verifies that the new normalization and rounding predicates in `SlabsIllumination.DefsV2`
are jointly satisfiable on concrete, non-degenerate geometric examples:
- `witness_carrier`: 2D carrier body `A(x₀, x₁) = x₀ + x₁`, `Y = [-1, 1]`, `c = 0` satisfies
  `Function.Surjective A`, `IsCompact Y`, `Convex ℝ Y`, `(interior Y).Nonempty`,
  `0 ∈ A '' interior (centeredCube 2)`, and `BasisBoxContained A Y 0`.
- `witness_slabCube`: 2D unit square with 3 normalized slabs `f_i(x) = (x 0 + x 1) / 2` satisfies
  `IsNormalizedSlabCube f`, `HasCommonWitness f (fun _ => 1/2)`, and `HasPerRowWitness f (fun _ => 1/2)`.
- `witness_movingIntervals`: 2D moving-interval polytope (`d' = 1`, `m = 4`) satisfies
  `IsNormalizedMovingIntervals L s`, `intervalMinLen s = 1`, and `intervalSpread L 0 = 0`.
- `witness_rounding`: concrete `2 × 2` zero matrix satisfies `roundW M univ ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination.ExamplesV2

open SlabsIllumination

/-- Concrete 2D rank-1 carrier body: `A(x) = x 0 + x 1`, `Y = [-1, 1]`, `c = 0`. -/
def exA : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun x _ := x 0 + x 1
  map_add' x y := by ext _; simp; ring
  map_smul' r x := by ext _; simp; ring

def exY : Set (Fin 1 → ℝ) := {y | y 0 ∈ Set.Icc (-1 : ℝ) 1}

theorem witness_carrier :
    Function.Surjective exA ∧ IsCompact exY ∧ Convex ℝ exY ∧ (interior exY).Nonempty ∧
      (0 : Fin 1 → ℝ) ∈ exA '' interior (centeredCube 2) ∧
      BasisBoxContained exA exY 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨fun i => if i = 0 then y 0 else 0, ?_⟩
    ext j; fin_cases j; simp [exA]
  · have heq : exY = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 1) := by
      ext y; simp only [exY, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_one]
    rw [heq]; exact isCompact_univ_pi fun _ => isCompact_Icc
  · have heq : exY = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 1) := by
      ext y; simp only [exY, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_one]
    rw [heq]; exact convex_pi fun _ _ => convex_Icc _ _
  · refine ⟨0, ?_⟩
    have hsub : Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (-1 : ℝ) 1) ⊆ exY := by
      intro y hy; exact Set.Ioo_subset_Icc_self (hy 0 (Set.mem_univ _))
    have hopen : IsOpen (Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (-1 : ℝ) 1)) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    exact interior_maximal hsub hopen (fun i _ => by norm_num)
  · refine ⟨0, ?_, by ext _; simp [exA]⟩
    have hsub : Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-(1/2 : ℝ)) (1/2)) ⊆ centeredCube 2 := by
      intro x hx i; exact Set.Ioo_subset_Icc_self (hx i (Set.mem_univ _))
    have hopen : IsOpen (Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (-(1/2 : ℝ)) (1/2))) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    exact interior_maximal hsub hopen (fun i _ => by norm_num)
  · intro B hB z hz
    rcases hz with ⟨t, ht, rfl⟩
    have hcard : B.card = 1 := hB.1
    obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hcard
    have hi₀ : |t i₀| ≤ 1 / 2 := ht i₀ (Finset.mem_singleton_self i₀)
    have hcol : linCol exA i₀ 0 = 1 := by
      fin_cases i₀ <;> simp [linCol, exA]
    simp only [exY, Set.mem_setOf_eq, zero_add, one_smul, Finset.sum_singleton,
      Pi.smul_apply, smul_eq_mul, hcol, mul_one, Set.mem_Icc]
    have h1 := abs_le.mp hi₀
    constructor <;> linarith

/-- Concrete 2D normalized 3-slab cube body: `f_i(x) = (x 0 + x 1) / 2` (same normalized slab). -/
def exSlab : Fin 3 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  fun _ =>
    { toFun := fun x => (x 0 + x 1) / 2
      linear :=
        { toFun := fun x => (x 0 + x 1) / 2
          map_add' := fun x y => by simp; ring
          map_smul' := fun r x => by simp; ring }
      map_vadd' := fun p v => by simp; ring }

theorem witness_slabCube :
    IsNormalizedSlabCube exSlab ∧
      HasCommonWitness exSlab (fun _ => 1 / 2) ∧
      HasPerRowWitness exSlab (fun _ => 1 / 2) := by
  have hKeq : slabCubeBody exSlab = unitCube 2 := by
    ext x
    simp only [slabCubeBody, Set.mem_ofPred_eq, unitCube, exSlab, AffineMap.coe_mk, Set.mem_Icc]
    constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, fun _ => ?_⟩
      have h0 := hx 0; have h1 := hx 1
      constructor <;> linarith
  have hhalf : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∈ slabCubeBody exSlab := by
    rw [hKeq]; intro i; norm_num
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hKeq]
    refine ⟨fun _ => 1 / 2, ?_⟩
    have hsub : Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1) ⊆ unitCube 2 := by
      intro x hx i; exact Set.Ioo_subset_Icc_self (hx i (Set.mem_univ _))
    have hopen : IsOpen (Set.pi Set.univ (fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1)) :=
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
    exact interior_maximal hsub hopen (fun i _ => by norm_num)
  · intro i
    rw [hKeq]
    exact ⟨⟨0, fun _ => by norm_num, rfl⟩, ⟨fun _ => 1, fun _ => by norm_num, rfl⟩⟩
  · intro i
    rw [hKeq]
    refine ⟨⟨0, fun _ => by norm_num, by simp [exSlab]⟩,
      ⟨fun _ => 1, fun _ => by norm_num, by norm_num [exSlab]⟩⟩
  · refine ⟨fun _ => 1 / 2, hhalf, fun _ => ?_⟩
    norm_num [exSlab]
  · intro _; refine ⟨fun _ => 1 / 2, hhalf, fun _ _ => ?_⟩
    norm_num [exSlab]

/-- Concrete `2 × 2` zero matrix witness for `roundW M univ ≤ 1`. -/
theorem witness_rounding :
    roundW (0 : Matrix (Fin 2) (Fin 2) ℝ) Finset.univ ≤ 1 := by
  have hzero : ∀ j : Fin 2, roundColWeight (0 : Matrix (Fin 2) (Fin 2) ℝ) j = 0 := by
    intro j
    simp [roundColWeight, roundWeight, colSumAbs]
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, by simp, linearIndependent_empty_type, by simp⟩
  · rintro x ⟨S, _, _, _, rfl⟩
    simp [hzero]

/-- Concrete 2D normalized 4-moving-interval polytope (`d' = 1`, `m = 4`, unit square). -/
def exL : Fin 4 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := fun _ => AffineMap.const ℝ (Fin 1 → ℝ) (0 : ℝ)
def exS : Fin 4 → ℝ := fun _ => 1

theorem witness_movingIntervals :
    IsNormalizedMovingIntervals exL exS ∧
      intervalMinLen exS = 1 ∧
      intervalSpread exL 0 = 0 := by
  have hK : movingIntervalsBody exL exS = unitCube 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext p
    simp [movingIntervalsBody, exL, exS]
  refine ⟨⟨fun _ => by norm_num [exS], ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hK]
    refine ⟨(fun _ => 1 / 2, 1 / 2), ?_⟩
    have hsub : (Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (0 : ℝ) 1)) ×ˢ Set.Ioo (0 : ℝ) 1 ⊆
        unitCube 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact ⟨fun i => Set.Ioo_subset_Icc_self (hx i (Set.mem_univ _)), Set.Ioo_subset_Icc_self ht⟩
    have hopen : IsOpen ((Set.pi Set.univ (fun _ : Fin 1 => Set.Ioo (0 : ℝ) 1)) ×ˢ Set.Ioo (0 : ℝ) 1) :=
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).prod isOpen_Ioo
    exact interior_maximal hsub hopen ⟨fun _ _ => by norm_num, by norm_num⟩
  · intro j
    rw [hK]
    exact ⟨⟨(0, 0), ⟨fun _ => by norm_num, by norm_num⟩, rfl⟩,
      ⟨(fun _ => 1, 0), ⟨fun _ => by norm_num, by norm_num⟩, rfl⟩⟩
  · intro i
    rw [hK]
    exact ⟨⟨(0, 0), ⟨fun _ => by norm_num, by norm_num⟩, by simp [exL]⟩,
      ⟨(0, 1), ⟨fun _ => by norm_num, by norm_num⟩, by simp [exL, exS]⟩⟩
  · unfold intervalMinLen exS; exact Finset.inf'_const _ _
  · unfold intervalSpread intervalSlope exL
    have h1 : Finset.univ.sup' ⟨(0 : Fin 4), Finset.mem_univ _⟩ (fun _ : Fin 4 => (0 : ℝ)) = 0 :=
      Finset.sup'_const _ _
    have h2 : Finset.univ.inf' ⟨(0 : Fin 4), Finset.mem_univ _⟩ (fun _ : Fin 4 => (0 : ℝ)) = 0 :=
      Finset.inf'_const _ _
    change Finset.univ.sup' ⟨(0 : Fin 4), Finset.mem_univ _⟩ (fun _ : Fin 4 => (0 : ℝ)) -
      Finset.univ.inf' ⟨(0 : Fin 4), Finset.mem_univ _⟩ (fun _ : Fin 4 => (0 : ℝ)) = 0
    rw [h1, h2, sub_self]

end SlabsIllumination.ExamplesV2
