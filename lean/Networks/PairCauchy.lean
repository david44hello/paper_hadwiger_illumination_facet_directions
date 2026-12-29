-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Finset

namespace Networks

set_option autoImplicit false

def w (x : ZMod 2) : ℝ := if x = 0 then 1 else 2 / 3

namespace ConditionalCS

def weight {I : Type} [Fintype I] (x : I → ZMod 2) : ℝ :=
  ∏ i, w (x i)

lemma weight_nonneg {I : Type} [Fintype I] (x : I → ZMod 2) :
    0 ≤ weight x := by
  unfold weight
  refine Finset.prod_nonneg fun i _ => ?_
  unfold w
  split <;> norm_num

lemma sum_bit_products (I : Type) [Fintype I] [DecidableEq I]
    (g : ZMod 2 → ℝ) :
    (∑ x : I → ZMod 2, ∏ i, g (x i)) = (g 0 + g 1) ^ Fintype.card I := by
  have h : (∑ z : ZMod 2, g z) = g 0 + g 1 := by
    rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl,
      Finset.sum_pair (zero_ne_one : (0 : ZMod 2) ≠ 1)]
  calc
    _ = ∏ _i : I, ∑ z : ZMod 2, g z :=
      (Fintype.prod_sum (κ := fun _ : I => ZMod 2) (fun _ => g)).symm
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, h]

lemma sum_weight (I : Type) [Fintype I] [DecidableEq I] :
    (∑ x : I → ZMod 2, weight x) = (5 / 3 : ℝ) ^ Fintype.card I := by
  unfold weight
  rw [sum_bit_products I w]
  have h : w 0 + w 1 = 5 / 3 := by norm_num [w]
  rw [h]

lemma sum_weight_sq (I : Type) [Fintype I] [DecidableEq I] :
    (∑ x : I → ZMod 2, weight x ^ 2) = (13 / 9 : ℝ) ^ Fintype.card I := by
  unfold weight
  simp only [← Finset.prod_pow]
  rw [sum_bit_products I (fun z => w z ^ 2)]
  have h : w 0 ^ 2 + w 1 ^ 2 = 13 / 9 := by norm_num [w]
  rw [h]

lemma sum_weight_mul_sq {X A B : Type} [Fintype X]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (p : X → A → ZMod 2) (q : X → B → ZMod 2)
    (h : Function.Bijective (fun x => (p x, q x))) :
    (∑ x, weight (p x) * weight (q x) ^ 2) =
      (5 / 3 : ℝ) ^ Fintype.card A * (13 / 9 : ℝ) ^ Fintype.card B := by
  calc
    _ = ∑ z : (A → ZMod 2) × (B → ZMod 2), weight z.1 * weight z.2 ^ 2 :=
      Fintype.sum_bijective _ h _ _ (fun _ => rfl)
    _ = (∑ a : A → ZMod 2, weight a) * (∑ b : B → ZMod 2, weight b ^ 2) := by
      rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]
    _ = _ := by rw [sum_weight A, sum_weight_sq B]

lemma weighted_le {X : Type} [Fintype X] (c a b : X → ℝ) {t : ℝ}
    (hc : ∀ x, 0 ≤ c x)
    (ha : (∑ x, c x * a x ^ 2) = t)
    (hb : (∑ x, c x * b x ^ 2) = t) :
    (∑ x, c x * a x * b x) ≤ t := by
  refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 by norm_num)
  calc
    2 * (∑ x, c x * a x * b x) ≤
        (∑ x, c x * a x ^ 2) + (∑ x, c x * b x ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      calc
        2 * (c x * a x * b x) = c x * (2 * a x * b x) := by ac_rfl
        _ ≤ c x * (a x ^ 2 + b x ^ 2) :=
          mul_le_mul_of_nonneg_left (two_mul_le_add_sq (a x) (b x)) (hc x)
        _ = _ := mul_add _ _ _
    _ = 2 * t := by rw [ha, hb, two_mul]

def restrictBits {I : Type} (s : Finset I) (x : I → ZMod 2) : s → ZMod 2 :=
  fun i => x i

variable {U V : Type} [Fintype U] [DecidableEq U]

lemma weight_split (s : Finset U) (x : U → ZMod 2) :
    weight x = weight (restrictBits sᶜ x) * weight (restrictBits s x) := by
  unfold weight restrictBits
  rw [Finset.prod_coe_sort sᶜ (fun i => w (x i)),
    Finset.prod_coe_sort s (fun i => w (x i)),
    Finset.prod_compl_mul_prod]

lemma sum_columns (f : (U → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    (x : U → ZMod 2) :
    (∑ i : U, x i • f (Pi.single i 1)) = f x := by
  simpa only [Pi.basisFun_repr, Pi.basisFun_apply, map_sum, f.map_smul] using
    congrArg f ((Pi.basisFun (ZMod 2) U).sum_repr x)

lemma exists_pivots [Fintype V]
    (f : (U → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    (hf : Function.Surjective f) :
    ∃ s : Finset U, s.card = Fintype.card V ∧
      LinearIndepOn (ZMod 2) (fun i : U => f (Pi.single i 1)) (s : Set U) := by
  classical
  let v : U → V → ZMod 2 := fun i => f (Pi.single i 1)
  obtain ⟨t, -, -, hspan, hli⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty (ZMod 2) v)
      (Set.empty_subset (Set.univ : Set U))
  have htop : ⊤ ≤ Submodule.span (ZMod 2) (v '' t) := by
    intro y _
    obtain ⟨x, rfl⟩ := hf y
    rw [← sum_columns f x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact hspan (Set.mem_image_of_mem v (Set.mem_univ i))
  rw [Set.image_eq_range v t] at htop
  let b : Module.Basis t (ZMod 2) (V → ZMod 2) :=
    Module.Basis.mk hli.linearIndependent htop
  refine ⟨t.toFinset, ?_, ?_⟩
  · rw [Set.toFinset_card]
    exact Fintype.card_congr (b.indexEquiv (Pi.basisFun (ZMod 2) V))
  · rw [Set.coe_toFinset]
    exact hli

lemma pivot_kernel (f : (U → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    {s : Finset U}
    (hli : LinearIndepOn (ZMod 2) (fun i : U => f (Pi.single i 1)) (s : Set U))
    (x : U → ZMod 2) (hout : ∀ i ∉ s, x i = 0) (hx : f x = 0) :
    x = 0 := by
  have hsum : (∑ i ∈ s, x i • f (Pi.single i 1)) = 0 := by
    calc
      _ = ∑ i : U, x i • f (Pi.single i 1) := by
        refine Finset.sum_subset (Finset.subset_univ s) ?_
        intro i _ hi
        rw [hout i hi, zero_smul]
      _ = 0 := (sum_columns f x).trans hx
  funext i
  change x i = 0
  by_cases hi : i ∈ s
  · exact (linearIndepOn_iff'.mp hli) s x Set.Subset.rfl hsum i hi
  · exact hout i hi

lemma bijective_of_pivots [Fintype V] [DecidableEq V]
    (s : Finset U) (g : (U → ZMod 2) → (V → ZMod 2))
    (hcard : s.card = Fintype.card V)
    (hg : ∀ x y : U → ZMod 2, (∀ i ∉ s, x i = y i) → g x = g y → x = y) :
    Function.Bijective (fun x : U → ZMod 2 => (restrictBits sᶜ x, g x)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · intro x y hxy
    have hout : restrictBits sᶜ x = restrictBits sᶜ y := congrArg Prod.fst hxy
    refine hg x y ?_ (congrArg Prod.snd hxy)
    intro i hi
    exact congrFun hout ⟨i, Finset.mem_compl.mpr hi⟩
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      ← hcard, ← pow_add, Finset.card_compl_add_card]

lemma split_bijective (s : Finset U) :
    Function.Bijective
      (fun x : U → ZMod 2 => (restrictBits sᶜ x, restrictBits s x)) := by
  refine bijective_of_pivots s (restrictBits s) (Fintype.card_coe s).symm ?_
  intro x y hout hin
  funext i
  by_cases hi : i ∈ s
  · exact congrFun hin ⟨i, hi⟩
  · exact hout i hi

lemma pivot_bijective [Fintype V] [DecidableEq V]
    (f : (U → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    {s : Finset U} (hcard : s.card = Fintype.card V)
    (hli : LinearIndepOn (ZMod 2) (fun i : U => f (Pi.single i 1)) (s : Set U)) :
    Function.Bijective (fun x : U → ZMod 2 => (restrictBits sᶜ x, f x)) := by
  refine bijective_of_pivots s f hcard ?_
  intro x y hout hxy
  apply sub_eq_zero.mp
  refine pivot_kernel f hli (x - y) ?_ ?_
  · intro i hi
    rw [Pi.sub_apply, hout i hi, sub_self]
  · rw [map_sub, hxy, sub_self]

end ConditionalCS

open ConditionalCS

theorem conditional_cauchy_schwarz {U V : Type}
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (f : (U → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2))
    (hf : Function.Surjective f) :
    (∑ x : U → ZMod 2, (∏ i, w (x i)) * (∏ j, w (f x j))) ≤
      (5 / 3 : ℝ) ^ (Fintype.card U - Fintype.card V) *
        (13 / 9 : ℝ) ^ Fintype.card V := by
  obtain ⟨s, hcard, hli⟩ := exists_pivots f hf
  have h₁ := sum_weight_mul_sq (restrictBits sᶜ) (restrictBits s)
    (split_bijective s)
  have h₂ := sum_weight_mul_sq (restrictBits sᶜ) f
    (pivot_bijective f hcard hli)
  simp only [Fintype.card_coe, Finset.card_compl, hcard] at h₁ h₂
  change (∑ x : U → ZMod 2, weight x * weight (f x)) ≤ _
  simp only [weight_split s]
  exact weighted_le
    (fun x => weight (restrictBits sᶜ x))
    (fun x => weight (restrictBits s x))
    (fun x => weight (f x))
    (fun x => weight_nonneg (restrictBits sᶜ x)) h₁ h₂

end Networks
