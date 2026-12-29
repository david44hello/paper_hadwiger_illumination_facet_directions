-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.DefsV2
public import SlabsIllumination.Basic
public import SlabsIllumination.ThreeSlabsCore
public import SlabsIllumination.OneSidedRounding
import Mathlib.Tactic

/-!
# Family X (`§§19–20`): Simultaneous Orthant Lights (`Theorem 1.17`) and Three-Slab Pair Sums (`Theorem 1.18`)

Proves:
- `theorem_1_17_proof` (`\label{X:lights}`, §19): under `W ≤ 1` and per-row witness `\eqref{X:central}`,
  one light per open coordinate orthant illuminates `K`, specializing to `(1 + 1/√ν)² / max(2, m-1)`
  and denominator `2` when all `f_i` take `1/2` at a common point of `K`.
- `theorem_1_18_proof` (`\label{X:pairs}`, §20): for `m = 3` slabs, if the two largest column
  two-largest-moduli sums `v ≥ w` satisfy `v + w/4 ≤ √(2v)` (in particular all `≤ 32/25`), one
  light per open orthant illuminates `K`.
-/

@[expose] public section

noncomputable section

namespace SlabsIllumination

private theorem lights_card_bound {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (w : (Fin d → Bool) → (Fin d → ℝ))
    (hw : Illuminates (slabCubeBody f) (Set.range w)) :
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  classical
  let V := Finset.univ.image w
  have hV : (V : Set (Fin d → ℝ)) = Set.range w := by
    ext x
    simp [V]
  have hne : V.Nonempty := by
    refine ⟨w (fun _ => false), ?_⟩
    exact Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩
  have hi : Illuminates (slabCubeBody f) (V : Set (Fin d → ℝ)) := by
    rw [hV]
    exact hw
  calc
    illuminationNumber (slabCubeBody f) ≤ V.card :=
      illuminationNumber_le_of_illuminates_body hi hne
    _ ≤ (Finset.univ : Finset (Fin d → Bool)).card :=
      Finset.card_image_le
    _ = 2 ^ d := by simp [Fintype.card_fun]

private theorem lights_conclusion {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (h : ∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ b, IsStrictlyInwardAtCorner b (w b)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ b, IsStrictlyInwardAtCorner b (w b)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  refine ⟨h, ?_⟩
  obtain ⟨w, _, hw⟩ := h
  exact lights_card_bound f w hw

private theorem lights_affine_delta {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin d → ℝ) :
    g x - g y = g.linear (x - y) := by
  have h : g (y + (x - y)) = g y + g.linear (x - y) := by
    simpa [vadd_eq_add, add_comm] using g.map_vadd y (x - y)
  rw [show y + (x - y) = x by abel] at h
  linarith

private theorem lights_affine_expansion {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (x y : Fin d → ℝ) :
    g x - g y =
      ∑ j : Fin d, g.linear (Pi.single j (1 : ℝ)) * (x j - y j) := by
  classical
  rw [lights_affine_delta]
  have hv : x - y = ∑ j : Fin d, (x j - y j) • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  simp [mul_comm]

private theorem lights_affine_continuous {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) : Continuous g := by
  have he : (fun x => g x) = fun x => g.linear x + g 0 := by
    funext x
    have h := lights_affine_delta g x 0
    rw [sub_zero] at h
    linarith
  change Continuous (fun x => g x)
  rw [he]
  exact g.linear.continuous_of_finiteDimensional.add continuous_const

private theorem lights_slab_closed {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) :
    IsClosed (slabCubeBody f) := by
  have he : slabCubeBody f =
      unitCube d ∩ ⋂ i : Fin m, (f i) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [slabCubeBody]
  rw [he]
  exact (isConvexBody_unitCube d).isClosed.inter
    (isClosed_iInter fun i => isClosed_Icc.preimage (lights_affine_continuous (f i)))

private theorem lights_reflected_apply {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (i : Fin m)
    (s : Bool) (x : Fin d → ℝ) :
    reflectedHeight f i s x = if s then 1 - f i x else f i x := by
  cases s <;> simp [reflectedHeight]

private theorem lights_reflected_opposite {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (i : Fin m)
    (s : Bool) (x : Fin d → ℝ) :
    reflectedHeight f i (!s) x = 1 - reflectedHeight f i s x := by
  cases s <;> simp [lights_reflected_apply]

private theorem lights_reflected_mem {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    {x : Fin d → ℝ} (hx : x ∈ slabCubeBody f) (i : Fin m) (s : Bool) :
    reflectedHeight f i s x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h₀, h₁⟩ := hx.2 i
  rw [lights_reflected_apply]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
    constructor <;> linarith

private theorem lights_reflected_unique {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (i : Fin m) (x : Fin d → ℝ) (s u : Bool)
    (hs : reflectedHeight f i s x < 1 / 2)
    (hu : reflectedHeight f i u x ≤ 1 / 2) :
    s = u := by
  by_contra h
  have he : u = !s := by
    cases s <;> cases u <;> simp_all
  rw [he, lights_reflected_opposite] at hu
  linarith

private theorem lights_reflected_witness {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (z : Fin d → ℝ) (i : Fin m)
    (hz : t i ≤ f i z ∧ f i z ≤ 1 - t i) (s : Bool) :
    t i ≤ reflectedHeight f i s z := by
  rw [lights_reflected_apply]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [hz.1, hz.2]

private theorem lights_reflected_scaled_delta {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (i : Fin m) (s : Bool) (x y : Fin d → ℝ) :
    (reflectedHeight f i s x - reflectedHeight f i s y) / t i =
      (if s then -(1 : ℝ) else 1) *
        ∑ j : Fin d, scaledSlabMatrix f t i j * (x j - y j) := by
  have he : (f i x - f i y) / t i =
      ∑ j : Fin d, scaledSlabMatrix f t i j * (x j - y j) := by
    rw [lights_affine_expansion, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    simp only [scaledSlabMatrix, slabCoeff]
    ring
  rw [← he]
  cases s <;> simp [lights_reflected_apply] <;> ring

private def lightsParity {α : Type*} (S : Finset α) (b : α → Bool) : ℕ :=
  (∑ i ∈ S, (b i).toNat) % 2

private theorem lightsParity_lt {α : Type*} (S : Finset α) (b : α → Bool) :
    lightsParity S b < 2 := by
  exact Nat.mod_lt _ (by decide)

private theorem lightsParity_ne {α : Type*} [DecidableEq α]
    (S : Finset α) (i : α) (hi : i ∈ S) (a b : α → Bool)
    (hd : a i ≠ b i)
    (he : ∀ j ∈ S, j ≠ i → a j = b j) :
    lightsParity S a ≠ lightsParity S b := by
  have hr : ∑ j ∈ S.erase i, (a j).toNat =
      ∑ j ∈ S.erase i, (b j).toNat := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    rw [he j hjS hji]
  unfold lightsParity
  rw [← Finset.add_sum_erase S (fun j => (a j).toNat) hi,
    ← Finset.add_sum_erase S (fun j => (b j).toNat) hi, hr]
  cases ha : a i <;> cases hb : b i <;>
    simp [ha, hb] at hd ⊢ <;> omega

private theorem lightsParity_adjacent {d : ℕ}
    (b : Fin d → Bool) (j : Fin d) :
    lightsParity Finset.univ b ≠
      lightsParity Finset.univ (Function.update b j (!b j)) := by
  apply lightsParity_ne Finset.univ j (Finset.mem_univ j)
  · simp
  · intro k _ hkj
    simp [Function.update_of_ne hkj]

private theorem lightsParity_choice {α : Type*} {d : ℕ}
    (S : Finset α) (a : α → Bool) (b c : Fin d → Bool)
    (hne : lightsParity Finset.univ b ≠ lightsParity Finset.univ c) :
    lightsParity S a = lightsParity Finset.univ b ∨
      lightsParity S a = lightsParity Finset.univ c := by
  have h₁ := lightsParity_lt S a
  have h₂ := lightsParity_lt Finset.univ b
  have h₃ := lightsParity_lt Finset.univ c
  omega

private def lightsExterior {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (b : Fin d → Bool) : Prop :=
  ∃ i s, reflectedHeight f i s (cornerVec b) ≤ 0

private def lightsTie {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (U : Finset (Fin m))
    (b : Fin d → Bool) (i : Fin m) (s : Bool) : Prop :=
  i ∈ U ∧ reflectedHeight f i s (cornerVec b) = t i ∧
    ∃ σ : Fin m → Bool, σ i = s ∧
      (∀ k ∈ U, k ≠ i → reflectedHeight f k (σ k) (cornerVec b) < t k) ∧
      lightsParity U σ = lightsParity Finset.univ b

private def lightsRequest {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (U : Finset (Fin m))
    (b : Fin d → Bool) (r : Fin m × Bool) : Prop :=
  lightsExterior f b ∧
    (reflectedHeight f r.1 r.2 (cornerVec b) < t r.1 ∨
      lightsTie f t U b r.1 r.2)

private theorem lights_tie_unique {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (ht : ∀ i, t i ≤ 1 / 2)
    (U : Finset (Fin m)) (b : Fin d → Bool)
    {i k : Fin m} {s u : Bool}
    (hi : lightsTie f t U b i s) (hk : lightsTie f t U b k u) :
    (i, s) = (k, u) := by
  obtain ⟨hiU, his, σ, hσi, hσ, hpσ⟩ := hi
  obtain ⟨hkU, hku, τ, hτk, hτ, hpτ⟩ := hk
  have hik : i = k := by
    by_contra hne
    have hlt := hσ k hkU (Ne.symm hne)
    have he := lights_reflected_unique f k (cornerVec b) (σ k) u
      (hlt.trans_le (ht k)) (hku.le.trans (ht k))
    rw [he, hku] at hlt
    exact lt_irrefl _ hlt
  subst k
  have hsu : s = u := by
    by_contra hne
    have hd : σ i ≠ τ i := by
      rw [hσi, hτk]
      exact hne
    have hpne := lightsParity_ne U i hiU σ τ hd (by
      intro j hj hji
      exact lights_reflected_unique f j (cornerVec b) (σ j) (τ j)
        ((hσ j hj hji).trans_le (ht j))
        ((hτ j hj hji).le.trans (ht j)))
    exact hpne (hpσ.trans hpτ.symm)
  rw [hsu]

private theorem lights_request_le {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (U : Finset (Fin m))
    (b : Fin d → Bool) {r : Fin m × Bool}
    (hr : lightsRequest f t U b r) :
    reflectedHeight f r.1 r.2 (cornerVec b) ≤ t r.1 := by
  rcases hr.2 with h | h
  · exact h.le
  · exact h.2.1.le

private theorem lights_request_injective {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (ht : ∀ i, t i ≤ 1 / 2)
    (U : Finset (Fin m)) (b : Fin d → Bool)
    {r q : Fin m × Bool} (hr : lightsRequest f t U b r)
    (hq : lightsRequest f t U b q) (he : r.1 = q.1) :
    r = q := by
  obtain ⟨i, s⟩ := r
  obtain ⟨k, u⟩ := q
  change i = k at he
  subst k
  have hrle := lights_request_le f t U b hr
  have hqle := lights_request_le f t U b hq
  rcases hr.2 with hs | hs
  · have hsu := lights_reflected_unique f i (cornerVec b) s u
      (hs.trans_le (ht i)) (hqle.trans (ht i))
    rw [hsu]
  · rcases hq.2 with hu | hu
    · have hus := lights_reflected_unique f i (cornerVec b) u s
        (hu.trans_le (ht i)) (hrle.trans (ht i))
      rw [hus]
    · exact lights_tie_unique f t ht U b hs hu

private theorem lights_excluded_nonpos {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (ht : ∀ i, t i ≤ 1 / 2)
    (U : Finset (Fin m)) (b : Fin d → Bool)
    (i : Fin m) (s : Bool)
    (hi : reflectedHeight f i s (cornerVec b) ≤ 0)
    {r : Fin m × Bool} (hr : lightsRequest f t U b r)
    (he : r.1 = i) :
    reflectedHeight f r.1 r.2 (cornerVec b) ≤ 0 := by
  obtain ⟨k, u⟩ := r
  change k = i at he
  subst k
  have hu := (lights_request_le f t U b hr).trans (ht i)
  have hsu := lights_reflected_unique f i (cornerVec b) s u (by linarith) hu
  change reflectedHeight f i u (cornerVec b) ≤ 0
  rw [← hsu]
  exact hi

private theorem lights_sum_one_tie {α : Type*} [DecidableEq α]
    (R : Finset α) (a : α → ℝ)
    (hbound : ∀ r ∈ R, a r ≤ 1 / 2)
    (hunique : ∀ r ∈ R, ∀ q ∈ R, 0 < a r → 0 < a q → r = q) :
    ∑ r ∈ R, a r < 1 := by
  by_cases hp : ∃ r ∈ R, 0 < a r
  · obtain ⟨r, hr, hpos⟩ := hp
    have hrest : ∑ q ∈ R.erase r, a q ≤ 0 := by
      apply Finset.sum_nonpos
      intro q hq
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
      exact le_of_not_gt (fun h => hne (hunique q hmem r hr h hpos))
    rw [← Finset.add_sum_erase R a hr]
    linarith [hbound r hr]
  · have hn : ∑ r ∈ R, a r ≤ 0 := by
      apply Finset.sum_nonpos
      intro r hr
      exact le_of_not_gt fun h => hp ⟨r, hr, h⟩
    linarith

private def lightsBudget {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) : Prop :=
  HasPerRowWitness f t ∨
    ∀ i : Fin m, ∑ k ∈ Finset.univ.erase i, t k ≤ 1

private theorem lights_weighted_budget {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hBudget : lightsBudget f t)
    (U : Finset (Fin m)) (b : Fin d → Bool)
    (R : Finset (Fin m × Bool))
    (hR : ∀ r ∈ R, lightsRequest f t U b r)
    (i : Fin m)
    (lam : Fin m × Bool → ℝ)
    (hl0 : ∀ r ∈ R, 0 ≤ lam r)
    (hl1 : ∀ r ∈ R, lam r ≤ 1)
    (hmax : ∀ x ∈ unitCube d,
      ∑ r ∈ R, lam r * reflectedHeight f r.1 r.2 x ≤
      ∑ r ∈ R, lam r * reflectedHeight f r.1 r.2 (cornerVec b))
    (hlower : 1 ≤ ∑ r ∈ R,
      lam r * reflectedHeight f r.1 r.2 (cornerVec b)) :
    ∑ r ∈ R, lam r * (if r.1 = i then 0 else t r.1) ≤
      ∑ r ∈ R, lam r * reflectedHeight f r.1 r.2 (cornerVec b) := by
  classical
  rcases hBudget with hw | hs
  · obtain ⟨z, hz, hcentral⟩ := hw i
    refine le_trans ?_ (hmax z hz.1)
    apply Finset.sum_le_sum
    intro r hr
    apply mul_le_mul_of_nonneg_left _ (hl0 r hr)
    by_cases hri : r.1 = i
    · rw [if_pos hri]
      exact (lights_reflected_mem f hz r.1 r.2).1
    · rw [if_neg hri]
      exact lights_reflected_witness f t z r.1 (hcentral r.1 hri) r.2
  · let a : Fin m → ℝ := fun k => if k = i then 0 else t k
    have ha : ∀ k, 0 ≤ a k := by
      intro k
      dsimp [a]
      split
      · exact le_rfl
      · exact (ht0 k).le
    have hinj : Set.InjOn Prod.fst (↑R : Set (Fin m × Bool)) := by
      intro r hr q hq he
      exact lights_request_injective f t ht1 U b (hR r hr) (hR q hq) he
    calc
      ∑ r ∈ R, lam r * (if r.1 = i then 0 else t r.1)
          ≤ ∑ r ∈ R, a r.1 := by
            apply Finset.sum_le_sum
            intro r hr
            change lam r * a r.1 ≤ a r.1
            exact mul_le_of_le_one_left (ha r.1) (hl1 r hr)
      _ = ∑ k ∈ R.image Prod.fst, a k := (Finset.sum_image hinj).symm
      _ ≤ ∑ k : Fin m, a k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => ha k)
      _ = ∑ k ∈ Finset.univ.erase i, t k := by
        rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)]
        have hai : a i = 0 := by simp [a]
        rw [hai, zero_add]
        apply Finset.sum_congr rfl
        intro k hk
        exact if_neg (Finset.mem_erase.mp hk).1
      _ ≤ 1 := hs i
      _ ≤ _ := hlower

private theorem lights_feasible {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hBudget : lightsBudget f t)
    (U : Finset (Fin m)) (b : Fin d → Bool) :
    ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner b w ∧
      ∀ r, lightsRequest f t U b r →
        0 < (reflectedHeight f r.1 r.2).linear w := by
  classical
  let R := Finset.univ.filter (lightsRequest f t U b)
  have hmem : ∀ r, r ∈ R ↔ lightsRequest f t U b r := by
    intro r
    simp [R]
  suffices h : ∃ w : Fin d → ℝ, IsStrictlyInwardAtCorner b w ∧
      ∀ r ∈ R, 0 < (reflectedHeight f r.1 r.2).linear w by
    obtain ⟨w, hw, hwR⟩ := h
    exact ⟨w, hw, fun r hr => hwR r ((hmem r).mpr hr)⟩
  by_cases hne : R.Nonempty
  · by_contra hinfeas
    obtain ⟨lam, hl0, _, hl1, hmax, hlower⟩ :=
      slab_infeasible_sep f hNorm b R hne hinfeas
    obtain ⟨q, hq⟩ := hne
    obtain ⟨i, s, hi⟩ := ((hmem q).mp hq).1
    let a : Fin m × Bool → ℝ :=
      fun r => lam r * reflectedHeight f r.1 r.2 (cornerVec b)
    let c : Fin m × Bool → ℝ :=
      fun r => lam r * (if r.1 = i then 0 else t r.1)
    have hR : ∀ r ∈ R, lightsRequest f t U b r :=
      fun r hr => (hmem r).mp hr
    have hca : ∑ r ∈ R, c r ≤ ∑ r ∈ R, a r :=
      lights_weighted_budget f t ht0 ht1 hBudget U b R hR i lam hl0 hl1 hmax hlower
    have hac : ∀ r ∈ R, a r ≤ c r := by
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (hl0 r hr)
      by_cases he : r.1 = i
      · rw [if_pos he]
        exact lights_excluded_nonpos f t ht1 U b i s hi (hR r hr) he
      · rw [if_neg he]
        exact lights_request_le f t U b (hR r hr)
    have heq : ∀ r ∈ R, a r = c r := by
      intro r hr
      apply le_antisymm (hac r hr)
      by_contra h
      have hlt : a r < c r := lt_of_not_ge h
      have hsum : ∑ q ∈ R, a q < ∑ q ∈ R, c q :=
        Finset.sum_lt_sum hac ⟨r, hr, hlt⟩
      exact (not_lt_of_ge hca) hsum
    have hpos : ∀ r ∈ R, 0 < a r → lightsTie f t U b r.1 r.2 := by
      intro r hr hpr
      have hlp : 0 < lam r := by
        rcases (hl0 r hr).eq_or_lt with h | h
        · have hz : a r = 0 := by simp [a, ← h]
          exact False.elim ((ne_of_gt hpr) hz)
        · exact h
      have hri : r.1 ≠ i := by
        intro he
        have hz : c r = 0 := by simp [c, he]
        rw [heq r hr, hz] at hpr
        exact lt_irrefl _ hpr
      rcases (hR r hr).2 with hlt | htie
      · have hlt' : a r < c r := by
          dsimp [a, c]
          rw [if_neg hri]
          exact mul_lt_mul_of_pos_left hlt hlp
        exact False.elim ((ne_of_lt hlt') (heq r hr))
      · exact htie
    have hab : ∀ r ∈ R, a r ≤ 1 / 2 := by
      intro r hr
      calc
        a r ≤ lam r * t r.1 :=
          mul_le_mul_of_nonneg_left (lights_request_le f t U b (hR r hr)) (hl0 r hr)
        _ ≤ t r.1 := mul_le_of_le_one_left (ht0 r.1).le (hl1 r hr)
        _ ≤ 1 / 2 := ht1 r.1
    have hlt := lights_sum_one_tie R a hab (by
      intro r hr q hq hpr hpq
      exact lights_tie_unique f t ht1 U b (hpos r hr hpr) (hpos q hq hpq))
    exact (not_lt_of_ge hlower) hlt
  · apply slab_feasible_of_sum_pos_lt f hNorm b R
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private def lightsActive {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) : Finset (Fin m × Bool) :=
  Finset.univ.filter fun r => reflectedHeight f r.1 r.2 p = 0

private def lightsMatches {d : ℕ} (p : Fin d → ℝ) (b : Fin d → Bool) : Prop :=
  ∀ j, (p j = 0 → b j = false) ∧ (p j = 1 → b j = true)

private def lightsCover {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (U : Finset (Fin m)) : Prop :=
  ∀ p ∈ slabCubeBody f, (lightsActive f p).Nonempty →
    ∃ b : Fin d → Bool, lightsMatches p b ∧
      ∀ r ∈ lightsActive f p, lightsRequest f t U b r

private theorem lights_of_cover {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hBudget : lightsBudget f t)
    (U : Finset (Fin m)) (hCover : lightsCover f t U) :
    ∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ b, IsStrictlyInwardAtCorner b (w b)) ∧
      Illuminates (slabCubeBody f) (Set.range w) := by
  classical
  choose w hw hwr using lights_feasible f hNorm t ht0 ht1 hBudget U
  refine ⟨w, hw, ?_⟩
  intro p hp
  rw [intrinsicFrontier_eq_sdiff (lights_slab_closed f)] at hp
  have hpK : p ∈ slabCubeBody f := hp.1
  have hcorner : ∃ b : Fin d → Bool, lightsMatches p b ∧
      ∀ r ∈ lightsActive f p, lightsRequest f t U b r := by
    by_cases hne : (lightsActive f p).Nonempty
    · exact hCover p hpK hne
    · refine ⟨fun j => decide (p j = 1), ?_, ?_⟩
      · intro j
        constructor
        · intro h
          simp [h]
        · intro h
          simp [h]
      · intro r hr
        exact False.elim (hne ⟨r, hr⟩)
  obtain ⟨b, hb, hreq⟩ := hcorner
  refine ⟨w b, ⟨b, rfl⟩, ?_⟩
  apply slab_illuminatesBy_of_active f hNorm p hpK b hb (w b) (hw b)
  intro i s his
  have hmem : (i, s) ∈ lightsActive f p := by
    simp [lightsActive, his]
  exact hwr b (i, s) (hreq (i, s) hmem)

open scoped Classical in
private def lightsSupport {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i =>
    ∃ j, 0 < roundColWeight M j ∧ M i j ≠ 0

private theorem lights_strict_corner {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (U : Finset (Fin m))
    (p : Fin d → ℝ) (b : Fin d → Bool)
    (hext : lightsExterior f b)
    (hstrict : ∀ r ∈ lightsActive f p,
      reflectedHeight f r.1 r.2 (cornerVec b) < t r.1) :
    ∀ r ∈ lightsActive f p, lightsRequest f t U b r := by
  intro r hr
  exact ⟨hext, Or.inl (hstrict r hr)⟩

private theorem lights_single_tie_corner {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (U : Finset (Fin m))
    (p : Fin d → ℝ) (b : Fin d → Bool)
    (σ : Fin m → Bool)
    (hext : lightsExterior f b)
    (hU : ∀ i ∈ U, (i, σ i) ∈ lightsActive f p)
    (hpar : lightsParity U σ = lightsParity Finset.univ b)
    (hle : ∀ r ∈ lightsActive f p,
      reflectedHeight f r.1 r.2 (cornerVec b) ≤ t r.1)
    (htie : ∀ r ∈ lightsActive f p,
      reflectedHeight f r.1 r.2 (cornerVec b) = t r.1 →
        r.1 ∈ U ∧ r.2 = σ r.1 ∧
          ∀ q ∈ lightsActive f p, q ≠ r →
            reflectedHeight f q.1 q.2 (cornerVec b) < t q.1) :
    ∀ r ∈ lightsActive f p, lightsRequest f t U b r := by
  intro r hr
  refine ⟨hext, ?_⟩
  rcases (hle r hr).lt_or_eq with hlt | he
  · exact Or.inl hlt
  · obtain ⟨hrU, hrs, hother⟩ := htie r hr he
    refine Or.inr ⟨hrU, he, σ, hrs.symm, ?_, hpar⟩
    intro k hk hkr
    exact hother (k, σ k) (hU k hk) (fun h => hkr (congrArg Prod.fst h))

private def lightsFree {d : ℕ} (x : Fin d → ℝ) : Finset (Fin d) :=
  Finset.univ.filter fun j => x j ≠ 0 ∧ x j ≠ 1

private def lightsRefines {d : ℕ} (x y : Fin d → ℝ) : Prop :=
  ∀ j, j ∉ lightsFree x → y j = x j

private theorem lights_free_iff {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    j ∈ lightsFree x ↔ x j ≠ 0 ∧ x j ≠ 1 := by
  simp [lightsFree]

private theorem lights_fixed_iff {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    j ∉ lightsFree x ↔ x j = 0 ∨ x j = 1 := by
  rw [lights_free_iff]
  tauto

private theorem lights_free_bounds {d : ℕ} {x : Fin d → ℝ}
    (hx : x ∈ unitCube d) {j : Fin d} (hj : j ∈ lightsFree x) :
    0 < x j ∧ x j < 1 := by
  obtain ⟨h₀, h₁⟩ := (lights_free_iff x j).mp hj
  exact ⟨lt_of_le_of_ne (hx j).1 (Ne.symm h₀), lt_of_le_of_ne (hx j).2 h₁⟩

private theorem lights_free_subset {d : ℕ} {x y : Fin d → ℝ}
    (h : lightsRefines x y) : lightsFree y ⊆ lightsFree x := by
  intro j hj
  by_contra hn
  have he := h j hn
  apply hn
  rw [lights_free_iff] at hj ⊢
  rwa [← he]

private theorem lights_refines_trans {d : ℕ} {x y z : Fin d → ℝ}
    (hxy : lightsRefines x y) (hyz : lightsRefines y z) :
    lightsRefines x z := by
  intro j hj
  exact (hyz j (fun h => hj (lights_free_subset hxy h))).trans (hxy j hj)

private theorem lights_matches_refines {d : ℕ} {x y : Fin d → ℝ}
    {b : Fin d → Bool} (hxy : lightsRefines x y) (hb : lightsMatches y b) :
    lightsMatches x b := by
  intro j
  constructor
  · intro h
    exact (hb j).1 ((hxy j ((lights_fixed_iff x j).mpr (Or.inl h))).trans h)
  · intro h
    exact (hb j).2 ((hxy j ((lights_fixed_iff x j).mpr (Or.inr h))).trans h)

private theorem lights_corner_refines {d : ℕ} {x : Fin d → ℝ}
    {b : Fin d → Bool} (hb : lightsMatches x b) :
    lightsRefines x (cornerVec b) := by
  intro j hj
  rcases (lights_fixed_iff x j).mp hj with h | h
  · simp [cornerVec, (hb j).1 h, h]
  · simp [cornerVec, (hb j).2 h, h]

private theorem lights_active_iff {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) (r : Fin m × Bool) :
    r ∈ lightsActive f p ↔ reflectedHeight f r.1 r.2 p = 0 := by
  simp [lightsActive]

private def lightsSigns {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) (i : Fin m) : Bool :=
  decide (f i p = 1)

private theorem lights_active_sign {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) {r : Fin m × Bool}
    (hr : r ∈ lightsActive f p) : r.2 = lightsSigns f p r.1 := by
  obtain ⟨i, s⟩ := r
  rw [lights_active_iff] at hr
  cases s
  · change reflectedHeight f i false p = 0 at hr
    have he : f i p = 0 := by simpa [lights_reflected_apply] using hr
    simp [lightsSigns, he]
  · change reflectedHeight f i true p = 0 at hr
    have he : f i p = 1 := by
      simp [lights_reflected_apply] at hr
      linarith
    simp [lightsSigns, he]

private theorem lights_active_inj {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) :
    Set.InjOn Prod.fst (↑(lightsActive f p) : Set (Fin m × Bool)) := by
  intro r hr s hs he
  apply Prod.ext he
  exact (lights_active_sign f p hr).trans
    ((congrArg (lightsSigns f p) he).trans (lights_active_sign f p hs).symm)

private theorem lights_active_card {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) :
    (lightsActive f p).card ≤ m := by
  classical
  have h := Finset.card_le_univ ((lightsActive f p).image Prod.fst)
  rw [Finset.card_image_of_injOn (lights_active_inj f p)] at h
  simpa using h

private theorem lights_delta_free {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) {x y : Fin d → ℝ}
    (hxy : lightsRefines x y) :
    g y - g x =
      ∑ j ∈ lightsFree x, g.linear (Pi.single j (1 : ℝ)) * (y j - x j) := by
  classical
  rw [lights_affine_expansion]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [hxy j hj, sub_self, mul_zero]

private theorem lights_step_to_boundary {d : ℕ}
    (x v : Fin d → ℝ) (hx : x ∈ unitCube d)
    (hfix : ∀ j, j ∉ lightsFree x → v j = 0)
    (hv : v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ x + a • v ∈ unitCube d ∧
      lightsRefines x (x + a • v) ∧
      (lightsFree (x + a • v)).card < (lightsFree x).card := by
  classical
  let S := Finset.univ.filter fun j => v j ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    apply hv
    funext j
    change v j = 0
    by_contra hj
    exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let T : Fin d → ℝ := fun j =>
    if 0 < v j then (1 - x j) / v j else x j / (-v j)
  have hT : ∀ j ∈ S, 0 < T j := by
    intro j hj
    have hn := (Finset.mem_filter.mp hj).2
    have hj' : j ∈ lightsFree x := by
      by_contra he
      exact hn (hfix j he)
    obtain ⟨hx₀, hx₁⟩ := lights_free_bounds hx hj'
    by_cases h : 0 < v j
    · rw [show T j = (1 - x j) / v j by simp [T, h]]
      exact div_pos (by linarith) h
    · have hneg : v j < 0 := lt_of_le_of_ne (le_of_not_gt h) hn
      rw [show T j = x j / (-v j) by simp [T, h]]
      exact div_pos hx₀ (by linarith)
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S T hS
  let a := T k
  have ha : 0 < a := hT k hk
  have hsub : lightsRefines x (x + a • v) := by
    intro j hj
    simp [hfix j hj]
  refine ⟨a, ha, ?_, hsub, ?_⟩
  · intro j
    obtain ⟨hx₀, hx₁⟩ := hx j
    change 0 ≤ x j + a * v j ∧ x j + a * v j ≤ 1
    by_cases hz : v j = 0
    · simpa [hz] using And.intro hx₀ hx₁
    have hm : a ≤ T j :=
      hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    by_cases h : 0 < v j
    · rw [show T j = (1 - x j) / v j by simp [T, h]] at hm
      have hle := (le_div_iff₀ h).mp hm
      constructor <;> nlinarith
    · have hn : v j < 0 := lt_of_le_of_ne (le_of_not_gt h) hz
      rw [show T j = x j / (-v j) by simp [T, h]] at hm
      have hle := (le_div_iff₀ (by linarith : 0 < -v j)).mp hm
      constructor <;> nlinarith
  · have hkn := (Finset.mem_filter.mp hk).2
    have hkfree : k ∈ lightsFree x := by
      by_contra h
      exact hkn (hfix k h)
    have hkfixed : k ∉ lightsFree (x + a • v) := by
      rw [lights_fixed_iff]
      change x k + a * v k = 0 ∨ x k + a * v k = 1
      by_cases h : 0 < v k
      · right
        have he : a = (1 - x k) / v k := by simp [a, T, h]
        rw [he, div_mul_cancel₀ _ hkn]
        ring
      · left
        have he : a = x k / (-v k) := by simp [a, T, h]
        have he' := (eq_div_iff (neg_ne_zero.mpr hkn)).mp he
        linarith
    apply Finset.card_lt_card
    exact ⟨lights_free_subset hsub, fun h => hkfixed (h hkfree)⟩

private theorem lights_reduce {d : ℕ} {ι : Type*}
    (g : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (R : Finset ι) (hR : R.Nonempty)
    (p : Fin d → ℝ) (hp : p ∈ unitCube d) :
    ∃ q ∈ unitCube d, lightsRefines p q ∧
      (∀ r ∈ R, g r q ≤ g r p) ∧
      (lightsFree q).card < R.card ∧
      ∀ v : Fin d → ℝ, (∀ j, j ∉ lightsFree q → v j = 0) →
        (∀ r ∈ R, (g r).linear v ≤ 0) → v = 0 := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ x ∈ unitCube d, lightsRefines p x ∧
      (∀ r ∈ R, g r x ≤ g r p) ∧ (lightsFree x).card = n
  have hex : ∃ n, P n :=
    ⟨_, p, hp, fun _ _ => rfl, fun _ _ => le_rfl, rfl⟩
  obtain ⟨q, hq, hpq, hg, hcard⟩ := Nat.find_spec hex
  have hdir : ∀ v : Fin d → ℝ, (∀ j, j ∉ lightsFree q → v j = 0) →
      (∀ r ∈ R, (g r).linear v ≤ 0) → v = 0 := by
    intro v hv hvg
    by_contra hn
    obtain ⟨a, ha, hy, hqy, hlt⟩ :=
      lights_step_to_boundary q v hq hv hn
    have hnew : P (lightsFree (q + a • v)).card := by
      refine ⟨_, hy, lights_refines_trans hpq hqy, ?_, rfl⟩
      intro r hr
      have he := lights_affine_delta (g r) (q + a • v) q
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at he
      have hm := mul_nonpos_of_nonneg_of_nonpos ha.le (hvg r hr)
      linarith [hg r hr]
    have hmin := Nat.find_min' hex hnew
    omega
  refine ⟨q, hq, hpq, hg, ?_, hdir⟩
  by_contra hn
  have hsubset : ∀ n : ℕ, ∀ F : Finset (Fin d), n ≤ F.card →
      ∃ S : Finset (Fin d), S ⊆ F ∧ S.card = n := by
    intro n
    induction n with
    | zero =>
      intro F _
      exact ⟨∅, Finset.empty_subset _, rfl⟩
    | succ n ih =>
      intro F hF
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      have hc := Finset.card_erase_of_mem hj
      obtain ⟨S, hS, hs⟩ := ih (F.erase j) (by omega)
      have hjS : j ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
      refine ⟨insert j S, Finset.insert_subset hj
        (hS.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hjS, hs]
  obtain ⟨S, hS, hSc⟩ :=
    hsubset R.card (lightsFree q) (le_of_not_gt hn)
  let E : (S → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun j =>
      if h : j ∈ S then LinearMap.proj (⟨j, h⟩ : S) else 0
  have hE : ∀ (u : S → ℝ) (j : Fin d), j ∉ lightsFree q → E u j = 0 := by
    intro u j hj
    have hj' : j ∉ S := fun h => hj (hS h)
    simp [E, hj']
  have hE' : ∀ (u : S → ℝ) (j : S), E u j.val = u j := by
    intro u j
    simp [E, j.property]
  let A : (S → ℝ) →ₗ[ℝ] (R → ℝ) :=
    LinearMap.pi fun r => (g r.val).linear.comp E
  have hinj : Function.Injective A := by
    intro u v he
    have hz : E (u - v) = 0 := by
      apply hdir _ (hE _)
      intro r hr
      have ha : A (u - v) = 0 := by rw [map_sub, he, sub_self]
      have hh := congrFun ha (⟨r, hr⟩ : R)
      change (g r).linear (E (u - v)) = 0 at hh
      exact hh.le
    funext j
    have hj := congrFun hz j.val
    rw [hE'] at hj
    exact sub_eq_zero.mp hj
  have hdim : Module.finrank ℝ (S → ℝ) = Module.finrank ℝ (R → ℝ) := by
    simp [hSc]
  have hsur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨u, hu⟩ := hsur (fun _ => -1)
  have hu' : ∀ r ∈ R, (g r).linear (E u) = -1 := by
    intro r hr
    exact congrFun hu (⟨r, hr⟩ : R)
  have hz := hdir (E u) (hE u) (fun r hr => by rw [hu' r hr]; norm_num)
  obtain ⟨r, hr⟩ := hR
  have he := hu' r hr
  rw [hz, map_zero] at he
  norm_num at he

private theorem lights_prepare {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ) (hp : p ∈ slabCubeBody f)
    (hAct : (lightsActive f p).Nonempty) :
    ∃ q ∈ unitCube d, lightsRefines p q ∧
      (∀ r ∈ lightsActive f p, reflectedHeight f r.1 r.2 q ≤ 0) ∧
      (lightsFree q).card < (lightsActive f p).card ∧
      (∀ b, lightsMatches q b → lightsExterior f b) ∧
      ∀ v : Fin d → ℝ, (∀ j, j ∉ lightsFree q → v j = 0) →
        (∀ r ∈ lightsActive f p, (reflectedHeight f r.1 r.2).linear v ≤ 0) →
        v = 0 := by
  classical
  let g : Fin m × Bool → (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    fun r => reflectedHeight f r.1 r.2
  obtain ⟨q, hq, hpq, hg, hc, hd⟩ :=
    lights_reduce g (lightsActive f p) hAct p hp.1
  have hnonpos : ∀ r ∈ lightsActive f p, g r q ≤ 0 := by
    intro r hr
    exact (hg r hr).trans_eq ((lights_active_iff f p r).mp hr)
  refine ⟨q, hq, hpq, hnonpos, hc, ?_, hd⟩
  intro b hb
  by_contra he
  have hpos : ∀ r : Fin m × Bool, 0 < g r (cornerVec b) := by
    intro r
    exact lt_of_not_ge fun h => he ⟨r.1, r.2, h⟩
  have hsub := lights_corner_refines hb
  have hz : q - cornerVec b = 0 := by
    apply hd
    · intro j hj
      simp [hsub j hj]
    · intro r hr
      rw [← lights_affine_delta]
      exact sub_nonpos.mpr ((hnonpos r hr).trans (hpos r).le)
  have heq := sub_eq_zero.mp hz
  obtain ⟨r, hr⟩ := hAct
  have h := hnonpos r hr
  rw [heq] at h
  exact (not_lt_of_ge h) (hpos r)

private theorem lights_signed_rate {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (i : Fin m) (s : Bool) (j : Fin d) :
    |(reflectedHeight f i s).linear (Pi.single j (1 : ℝ))| =
      |slabCoeff f i j| := by
  have he := lights_affine_delta (reflectedHeight f i s)
    (Pi.single j (1 : ℝ)) 0
  have hf := lights_affine_delta (f i) (Pi.single j (1 : ℝ)) 0
  rw [sub_zero] at he hf
  unfold slabCoeff
  rw [← he, ← hf]
  cases s <;> simp [lights_reflected_apply]
  exact abs_sub_comm _ _

private theorem lights_independent_weight {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ)
    (hW : roundW M Finset.univ ≤ 1)
    (S : Finset (Fin d)) (hc : S.card ≤ m - 1)
    (hi : LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.val)) :
    ∑ j ∈ S, roundColWeight M j ≤ 1 := by
  classical
  apply le_trans _ hW
  unfold roundW
  apply le_csSup
  · have hf := Set.finite_range
      (fun T : Finset (Fin d) => ∑ j ∈ T, roundColWeight M j)
    apply Set.Finite.bddAbove
    apply hf.subset
    rintro x ⟨T, _, _, _, hx⟩
    exact ⟨T, hx.symm⟩
  · exact ⟨S, Finset.subset_univ _, hc, hi, rfl⟩

private theorem lights_prepared_independent {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i)
    (p q : Fin d → ℝ)
    (hd : ∀ v : Fin d → ℝ, (∀ j, j ∉ lightsFree q → v j = 0) →
      (∀ r ∈ lightsActive f p, (reflectedHeight f r.1 r.2).linear v ≤ 0) →
      v = 0)
    (T : Finset (Fin d))
    (hT : ∀ j ∈ T, j ∉ lightsFree q →
      ∃ i, scaledSlabMatrix f t i j ≠ 0 ∧
        ∀ k ∈ T, k ≠ j → scaledSlabMatrix f t i k = 0) :
    LinearIndependent ℝ
      (fun j : T => fun i : Fin m => scaledSlabMatrix f t i j.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let v : Fin d → ℝ := ∑ j : T, c j • Pi.single j.val (1 : ℝ)
  have hcoord : ∀ j : T, v j.val = c j := by
    intro j
    simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      have hne : j.val ≠ k.val := fun h => hkj (Subtype.ext h.symm)
      simp [Pi.single_apply, hne, Ne.symm hne]
    · simp
  have hsum : ∀ i, ∑ j : T, c j * scaledSlabMatrix f t i j.val = 0 := by
    intro i
    have h := congrFun hc i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hfix : ∀ j, j ∉ lightsFree q → v j = 0 := by
    intro j hj
    by_cases hjT : j ∈ T
    · let k : T := ⟨j, hjT⟩
      obtain ⟨i, hi, hrest⟩ := hT j hjT hj
      have he := hsum i
      rw [Finset.sum_eq_single k] at he
      · change v k.val = 0
        rw [hcoord]
        exact (mul_eq_zero.mp he).resolve_right hi
      · intro l _ hl
        have hne : l.val ≠ j := fun h => hl (Subtype.ext h)
        rw [hrest l.val l.property hne, mul_zero]
      · simp
    · simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_eq_zero
      intro k _
      have hne : j ≠ k.val := fun h => hjT (h.symm ▸ k.property)
      simp [Pi.single_apply, hne, Ne.symm hne]
  have hlin : ∀ i, (f i).linear v = 0 := by
    intro i
    have he := hsum i
    simp only [scaledSlabMatrix, slabCoeff, ← mul_div_assoc] at he
    rw [← Finset.sum_div] at he
    have hz := (div_eq_zero_iff.mp he).resolve_right (ht i).ne'
    simp only [v, map_sum, map_smul, smul_eq_mul]
    exact hz
  have hv : v = 0 := by
    apply hd v hfix
    intro r _
    have he := lights_affine_delta (reflectedHeight f r.1 r.2) v 0
    have hf := lights_affine_delta (f r.1) v 0
    rw [sub_zero] at he hf
    rw [hlin] at hf
    rw [← he, lights_reflected_apply, lights_reflected_apply]
    cases r.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  intro j
  rw [← hcoord j, hv]
  rfl

private def lightsPay {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin d → ℝ) (j : Fin d) (z : ℝ) : ℝ :=
  max 0 ((z - x j) * g.linear (Pi.single j (1 : ℝ)))

private theorem lights_pay_nonneg {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin d → ℝ) (j : Fin d) (z : ℝ) :
    0 ≤ lightsPay g x j z :=
  le_max_left _ _

private theorem lights_pay_corner {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (x : Fin d → ℝ) (b : Fin d → Bool)
    (hb : lightsMatches x b) :
    g (cornerVec b) - g x ≤
      ∑ j ∈ lightsFree x, (lightsPay g x j 0 + lightsPay g x j 1) := by
  rw [lights_delta_free g (lights_corner_refines hb)]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm]
  cases he : b j
  · have hv : cornerVec b j = 0 := by simp [cornerVec, he]
    rw [hv]
    exact le_trans (le_max_right _ _)
      (le_add_of_nonneg_right (lights_pay_nonneg g x j 1))
  · have hv : cornerVec b j = 1 := by simp [cornerVec, he]
    rw [hv]
    exact le_trans (le_max_right _ _)
      (le_add_of_nonneg_left (lights_pay_nonneg g x j 0))

private def lightsReserve {d : ℕ} {ι : Type*}
    (w : Fin d → ℝ) (R : Finset ι) (a : ι → ℝ) (x : Fin d → ℝ) : Prop :=
  (∀ r ∈ R, 0 ≤ a r) ∧
  (∑ r ∈ R, a r) + (∑ j ∈ lightsFree x, w j) ≤ 1 ∧
  ((∑ r ∈ R, a r) + (∑ j ∈ lightsFree x, w j) < 1 ∨
    ∀ r ∈ R, a r = 0)

private theorem lights_reserve_mono {d : ℕ} {ι : Type*}
    (w : Fin d → ℝ) (hw : ∀ j, 0 ≤ w j)
    {R S : Finset ι} {a : ι → ℝ} {x y : Fin d → ℝ}
    (h : lightsReserve w R a x)
    (hS : S ⊆ R) (hy : lightsRefines x y) :
    lightsReserve w S a y := by
  have ha := Finset.sum_le_sum_of_subset_of_nonneg hS
    (fun r hr _ => h.1 r hr)
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (lights_free_subset hy)
    (fun j _ _ => hw j)
  refine ⟨fun r hr => h.1 r (hS hr), (add_le_add ha hb).trans h.2.1, ?_⟩
  rcases h.2.2 with hlt | hz
  · exact Or.inl (lt_of_le_of_lt (add_le_add ha hb) hlt)
  · exact Or.inr fun r hr => hz r (hS hr)

set_option maxHeartbeats 800000 in
private theorem lights_delay {d : ℕ} {ι : Type*}
    (g : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (w : Fin d → ℝ) (hw : ∀ j, 0 ≤ w j)
    (R₀ : Finset ι) (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (hg : ∀ r ∈ R₀, g r q ≤ 0)
    (hW : ∑ j ∈ lightsFree q, w j ≤ 1)
    (hno : ∀ b, lightsMatches q b → ∃ r ∈ R₀, 1 ≤ g r (cornerVec b)) :
    ∃ (x : Fin d → ℝ) (R : Finset ι) (a : ι → ℝ),
      x ∈ unitCube d ∧ lightsRefines q x ∧ R ⊆ R₀ ∧
      (∀ r ∈ R₀, r ∉ R → ∀ b, lightsMatches x b → g r (cornerVec b) < 1) ∧
      lightsReserve w R a x ∧ (∀ r ∈ R, g r x ≤ a r) ∧
      (lightsFree x).card < R.card ∧
      (∀ r ∈ R, 1 ≤ a r +
        ∑ j ∈ lightsFree x, (lightsPay (g r) x j 0 + lightsPay (g r) x j 1)) ∧
      ∀ j ∈ lightsFree x, ∀ z : ℝ, z = 0 ∨ z = 1 →
        w j ≤ ∑ r ∈ R, lightsPay (g r) x j z := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ (x : Fin d → ℝ) (R : Finset ι) (a : ι → ℝ),
      x ∈ unitCube d ∧ lightsRefines q x ∧ R ⊆ R₀ ∧
      (∀ r ∈ R₀, r ∉ R → ∀ b, lightsMatches x b → g r (cornerVec b) < 1) ∧
      lightsReserve w R a x ∧ (∀ r ∈ R, g r x ≤ a r) ∧
      (lightsFree x).card + R.card = n
  have hex : ∃ n, P n := by
    refine ⟨_, q, R₀, fun _ => 0, hq, fun _ _ => rfl, Finset.Subset.refl _,
      ?_, ?_, hg, rfl⟩
    · intro r hr hn
      exact False.elim (hn hr)
    · refine ⟨fun _ _ => le_rfl, ?_, Or.inr (fun _ _ => rfl)⟩
      simpa using hW
  obtain ⟨x, R, a, hx, hqx, hR, hsafe, ha, hga, hc⟩ := Nat.find_spec hex
  have hmin : ∀ (y : Fin d → ℝ) (S : Finset ι) (c : ι → ℝ),
      y ∈ unitCube d → lightsRefines q y → S ⊆ R₀ →
      (∀ r ∈ R₀, r ∉ S → ∀ b, lightsMatches y b → g r (cornerVec b) < 1) →
      lightsReserve w S c y → (∀ r ∈ S, g r y ≤ c r) →
      (lightsFree x).card + R.card ≤ (lightsFree y).card + S.card := by
    intro y S c hy hqy hS hs hc' hgc
    rw [hc]
    exact Nat.find_min' hex ⟨y, S, c, hy, hqy, hS, hs, hc', hgc, rfl⟩
  have hne : R.Nonempty := by
    let b : Fin d → Bool := fun j => decide (x j = 1)
    have hb : lightsMatches x b := by
      intro j
      constructor <;> intro h <;> simp [b, h]
    obtain ⟨r, hr, hbad⟩ := hno b (lights_matches_refines hqx hb)
    refine ⟨r, ?_⟩
    by_contra hn
    exact (not_lt_of_ge hbad) (hsafe r hr hn b hb)
  have hdim : (lightsFree x).card < R.card := by
    by_contra hn
    obtain ⟨y, hy, hxy, hgy, hcy, _⟩ := lights_reduce g R hne x hx
    have hle := hmin y R a hy (lights_refines_trans hqx hxy) hR
      (fun r hr hn b hb => hsafe r hr hn b (lights_matches_refines hxy hb))
      (lights_reserve_mono w hw ha (Finset.Subset.refl _) hxy)
      (fun r hr => (hgy r hr).trans (hga r hr))
    omega
  refine ⟨x, R, a, hx, hqx, hR, hsafe, ha, hga, hdim, ?_, ?_⟩
  · intro r hr
    have hpeak : ∃ b, lightsMatches x b ∧ 1 ≤ g r (cornerVec b) := by
      by_contra hn
      have hs : ∀ s ∈ R₀, s ∉ R.erase r →
          ∀ b, lightsMatches x b → g s (cornerVec b) < 1 := by
        intro s hs hs' b hb
        by_cases he : s = r
        · subst s
          exact lt_of_not_ge fun h => hn ⟨b, hb, h⟩
        · exact hsafe s hs (fun h => hs' (Finset.mem_erase.mpr ⟨he, h⟩)) b hb
      have hle := hmin x (R.erase r) a hx hqx
        ((Finset.erase_subset _ _).trans hR) hs
        (lights_reserve_mono w hw ha (Finset.erase_subset _ _) (fun _ _ => rfl))
        (fun s hs => hga s (Finset.mem_erase.mp hs).2)
      have her := Finset.card_erase_of_mem hr
      have hpos := Finset.card_pos.mpr hne
      omega
    obtain ⟨b, hb, hbad⟩ := hpeak
    have hle := lights_pay_corner (g r) x b hb
    linarith [hga r hr]
  · intro j hj z hz
    by_contra hn
    have hcheap : ∑ r ∈ R, lightsPay (g r) x j z < w j := lt_of_not_ge hn
    let y := Function.update x j z
    let c : ι → ℝ := fun r => a r + lightsPay (g r) x j z
    have hyj : y j = z := by simp [y]
    have hyk : ∀ k, k ≠ j → y k = x k := by
      intro k hk
      simp [y, Function.update_of_ne hk]
    have hy : y ∈ unitCube d := by
      intro k
      by_cases he : k = j
      · subst k
        rw [hyj]
        rcases hz with rfl | rfl <;> norm_num
      · rw [hyk k he]
        exact hx k
    have hxy : lightsRefines x y := by
      intro k hk
      exact hyk k (fun h => hk (h.symm ▸ hj))
    have hjy : j ∉ lightsFree y := by
      rw [lights_fixed_iff, hyj]
      exact hz
    have hsub : lightsFree y ⊆ (lightsFree x).erase j := by
      intro k hk
      exact Finset.mem_erase.mpr
        ⟨fun he => hjy (he ▸ hk), lights_free_subset hxy hk⟩
    have hlt : (lightsFree y).card < (lightsFree x).card := by
      apply Finset.card_lt_card
      exact ⟨lights_free_subset hxy, fun h => hjy (h hj)⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => hw k)
    have htotal := ha.2.1
    rw [← Finset.add_sum_erase (lightsFree x) w hj] at htotal
    have hstrict : (∑ r ∈ R, c r) + (∑ k ∈ lightsFree y, w k) < 1 := by
      simp only [c, Finset.sum_add_distrib]
      linarith
    have hres : lightsReserve w R c y :=
      ⟨fun r hr => add_nonneg (ha.1 r hr) (lights_pay_nonneg _ _ _ _),
        hstrict.le, Or.inl hstrict⟩
    have hgc : ∀ r ∈ R, g r y ≤ c r := by
      intro r hr
      have he : g r y - g r x =
          (g r).linear (Pi.single j (1 : ℝ)) * (z - x j) := by
        rw [lights_delta_free (g r) hxy, Finset.sum_eq_single j]
        · rw [hyj]
        · intro k _ hk
          rw [hyk k hk, sub_self, mul_zero]
        · exact fun h => False.elim (h hj)
      have hle : g r y - g r x ≤ lightsPay (g r) x j z := by
        rw [he, mul_comm]
        exact le_max_right _ _
      change g r y ≤ a r + lightsPay (g r) x j z
      linarith [hga r hr]
    have hle := hmin y R c hy (lights_refines_trans hqx hxy) hR
      (fun r hr hn b hb => hsafe r hr hn b (lights_matches_refines hxy hb))
      hres hgc
    omega

private theorem lights_cost_half (s P N a : ℝ)
    (hs : 0 < s) (hs' : s ≤ 1 / 2)
    (ha : 0 ≤ a) (hL : P + N ≤ (1 + a) ^ 2)
    (hp : a ^ 2 ≤ s * P) :
    s * P + (1 - s) * N ≤ 1 + a ^ 2 ∧
      (s * P + (1 - s) * N = 1 + a ^ 2 →
        0 < a ^ 2 ∧ P + N = (1 + a) ^ 2) := by
  have h₁ := sq_nonneg (s - (1 - s) * a)
  have h₂ := mul_nonneg (by linarith : 0 ≤ 1 - 2 * s) (sub_nonneg.mpr hp)
  have hs₁ : 0 < 1 - s := by linarith
  have h₃ := mul_nonneg (mul_pos hs hs₁).le (sub_nonneg.mpr hL)
  have he : s * (1 + a ^ 2 - (s * P + (1 - s) * N)) =
      (s - (1 - s) * a) ^ 2 +
        (1 - 2 * s) * (s * P - a ^ 2) +
        s * (1 - s) * ((1 + a) ^ 2 - (P + N)) := by ring
  constructor
  · apply le_of_mul_le_mul_left _ hs
    linarith only [h₁, h₂, h₃, he]
  · intro h
    rw [h, sub_self, mul_zero] at he
    have hz : (s - (1 - s) * a) ^ 2 = 0 := by
      linarith only [he, h₁, h₂, h₃]
    have hap : 0 < a := by
      rcases ha.eq_or_lt with heq | hlt
      · rw [← heq] at hz
        nlinarith
      · exact hlt
    refine ⟨pow_pos hap 2, le_antisymm hL ?_⟩
    by_contra hn
    have hpos := mul_pos (mul_pos hs hs₁) (sub_pos.mpr (lt_of_not_ge hn))
    linarith only [he, h₁, h₂, hpos]

private theorem lights_cost_bound (s P N L : ℝ)
    (hs : 0 < s) (hs' : s < 1)
    (hL₀ : 0 ≤ L) (hL : P + N ≤ L)
    (hP : roundWeight L ≤ s * P)
    (hN : roundWeight L ≤ (1 - s) * N) :
    s * P + (1 - s) * N ≤ 1 + roundWeight L ∧
      (s * P + (1 - s) * N = 1 + roundWeight L →
        0 < roundWeight L ∧ P + N = L) := by
  let a := max (0 : ℝ) (Real.sqrt L - 1)
  have ha : 0 ≤ a := le_max_left _ _
  have hroot : Real.sqrt L ≤ 1 + a := by
    have h : Real.sqrt L - 1 ≤ a := le_max_right _ _
    linarith
  have hsq : L ≤ (1 + a) ^ 2 := by
    rw [← Real.sq_sqrt hL₀]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
  have hw : roundWeight L = a ^ 2 := rfl
  rw [hw] at hP hN ⊢
  have haux : s * P + (1 - s) * N ≤ 1 + a ^ 2 ∧
      (s * P + (1 - s) * N = 1 + a ^ 2 →
        0 < a ^ 2 ∧ P + N = (1 + a) ^ 2) := by
    by_cases h : s ≤ 1 / 2
    · exact lights_cost_half s P N a hs h ha (hL.trans hsq) hP
    · have hh := lights_cost_half (1 - s) N P a (by linarith) (by linarith)
        ha (by linarith) hN
      rw [show 1 - (1 - s) = s by ring, add_comm ((1 - s) * N),
        add_comm N P] at hh
      exact hh
  refine ⟨haux.1, ?_⟩
  intro he
  obtain ⟨hp, he'⟩ := haux.2 he
  exact ⟨hp, le_antisymm hL (by linarith)⟩

private theorem lights_max_mul (a b : ℝ) (ha : 0 ≤ a) :
    max 0 (a * b) = a * max 0 b := by
  rcases le_total 0 b with hb | hb
  · rw [max_eq_right hb, max_eq_right (mul_nonneg ha hb)]
  · rw [max_eq_left hb, mul_zero,
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha hb)]

private theorem lights_pay_column {d : ℕ} {ι : Type*}
    (g : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (R : Finset ι) (x : Fin d → ℝ) (hx : x ∈ unitCube d)
    (j : Fin d) (hj : j ∈ lightsFree x) (L : ℝ)
    (hL₀ : 0 ≤ L)
    (hL : ∑ r ∈ R, |(g r).linear (Pi.single j (1 : ℝ))| ≤ L)
    (hpay : ∀ z : ℝ, z = 0 ∨ z = 1 →
      roundWeight L ≤ ∑ r ∈ R, lightsPay (g r) x j z) :
    let C := ∑ r ∈ R, (lightsPay (g r) x j 0 + lightsPay (g r) x j 1)
    C ≤ 1 + roundWeight L ∧
      (C = 1 + roundWeight L → 0 < roundWeight L ∧
        ∑ r ∈ R, |(g r).linear (Pi.single j (1 : ℝ))| = L) := by
  let X := fun r => (g r).linear (Pi.single j (1 : ℝ))
  let P := ∑ r ∈ R, max 0 (-X r)
  let N := ∑ r ∈ R, max 0 (X r)
  obtain ⟨hs, hs'⟩ := lights_free_bounds hx hj
  have hPN : P + N = ∑ r ∈ R, |X r| := by
    dsimp only [P, N]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    rcases le_total 0 (X r) with h | h
    · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h, abs_of_nonneg h, zero_add]
    · rw [max_eq_right (neg_nonneg.mpr h), max_eq_left h, abs_of_nonpos h, add_zero]
  have hp : ∑ r ∈ R, lightsPay (g r) x j 0 = x j * P := by
    dsimp only [P]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    change max 0 ((0 - x j) * X r) = _
    rw [show (0 - x j) * X r = x j * (-X r) by ring, lights_max_mul _ _ hs.le]
  have hn : ∑ r ∈ R, lightsPay (g r) x j 1 = (1 - x j) * N := by
    dsimp only [N]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact lights_max_mul _ _ (sub_nonneg.mpr hs'.le)
  have h₀ := hpay 0 (Or.inl rfl)
  have h₁ := hpay 1 (Or.inr rfl)
  rw [hp] at h₀
  rw [hn] at h₁
  have h := lights_cost_bound (x j) P N L hs hs' hL₀
    (hPN.le.trans hL) h₀ h₁
  dsimp only
  rw [Finset.sum_add_distrib, hp, hn]
  refine ⟨h.1, ?_⟩
  intro he
  obtain ⟨hw, he'⟩ := h.2 he
  exact ⟨hw, hPN.symm.trans he'⟩

set_option maxHeartbeats 800000 in
private theorem lights_saturation {d : ℕ} {ι : Type*}
    (g : ι → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (L : Fin d → ℝ) (hL₀ : ∀ j, 0 ≤ L j)
    (R₀ : Finset ι)
    (hL : ∀ R : Finset ι, R ⊆ R₀ → ∀ j,
      ∑ r ∈ R, |(g r).linear (Pi.single j (1 : ℝ))| ≤ L j)
    (q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (hg : ∀ r ∈ R₀, g r q ≤ 0)
    (hW : ∑ j ∈ lightsFree q, roundWeight (L j) ≤ 1)
    (hno : ∀ b, lightsMatches q b → ∃ r ∈ R₀, 1 ≤ g r (cornerVec b)) :
    ∃ (x : Fin d → ℝ) (R : Finset ι),
      x ∈ unitCube d ∧ lightsRefines q x ∧ R ⊆ R₀ ∧
      (∀ r ∈ R₀, r ∉ R → ∀ b, lightsMatches x b → g r (cornerVec b) < 1) ∧
      (∀ r ∈ R, g r x ≤ 0) ∧ (lightsFree x).card < R.card ∧
      (∑ j ∈ lightsFree x, roundWeight (L j)) = 1 ∧
      (∀ j ∈ lightsFree x, 0 < roundWeight (L j) ∧
        ∑ r ∈ R, |(g r).linear (Pi.single j (1 : ℝ))| = L j) ∧
      ∀ r ∈ R, ∃ j ∈ lightsFree x, (g r).linear (Pi.single j (1 : ℝ)) ≠ 0 := by
  classical
  let w := fun j => roundWeight (L j)
  have hw : ∀ j, 0 ≤ w j := fun _ => sq_nonneg _
  obtain ⟨x, R, a, hx, hqx, hR, hsafe, ha, hga, hc, hrow, hpay⟩ :=
    lights_delay g w hw R₀ q hq hg hW hno
  let C := fun j => ∑ r ∈ R, (lightsPay (g r) x j 0 + lightsPay (g r) x j 1)
  have hcol : ∀ j ∈ lightsFree x, C j ≤ 1 + w j ∧
      (C j = 1 + w j → 0 < w j ∧
        ∑ r ∈ R, |(g r).linear (Pi.single j (1 : ℝ))| = L j) := by
    intro j hj
    exact lights_pay_column g R x hx j hj (L j) (hL₀ j)
      (hL R hR j) (hpay j hj)
  have hcount : ((lightsFree x).card : ℝ) + 1 ≤ (R.card : ℝ) := by
    exact_mod_cast hc
  have hrows : (R.card : ℝ) ≤ (∑ r ∈ R, a r) + ∑ j ∈ lightsFree x, C j := by
    calc
      (R.card : ℝ) = ∑ _r ∈ R, (1 : ℝ) := by simp
      _ ≤ ∑ r ∈ R, (a r +
          ∑ j ∈ lightsFree x, (lightsPay (g r) x j 0 + lightsPay (g r) x j 1)) :=
        Finset.sum_le_sum hrow
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hcols : (∑ j ∈ lightsFree x, C j) ≤
      ((lightsFree x).card : ℝ) + ∑ j ∈ lightsFree x, w j := by
    calc
      (∑ j ∈ lightsFree x, C j) ≤ ∑ j ∈ lightsFree x, (1 + w j) :=
        Finset.sum_le_sum fun j hj => (hcol j hj).1
      _ = _ := by simp [Finset.sum_add_distrib]
  have htotal := ha.2.1
  have haz : ∀ r ∈ R, a r = 0 := by
    rcases ha.2.2 with hlt | hz
    · exfalso
      linarith only [hlt, hcount, hrows, hcols]
    · exact hz
  have hasum : ∑ r ∈ R, a r = 0 := Finset.sum_eq_zero haz
  have hsat : ∑ j ∈ lightsFree x, w j = 1 := by
    linarith only [hasum, htotal, hcount, hrows, hcols]
  have heq : ∀ j ∈ lightsFree x, C j = 1 + w j := by
    intro j hj
    apply le_antisymm (hcol j hj).1
    by_contra hn
    have hlt : C j < 1 + w j := lt_of_not_ge hn
    have hsum : (∑ k ∈ lightsFree x, C k) <
        ∑ k ∈ lightsFree x, (1 + w k) :=
      Finset.sum_lt_sum (fun k hk => (hcol k hk).1) ⟨j, hj, hlt⟩
    rw [Finset.sum_add_distrib] at hsum
    have hone : (∑ _k ∈ lightsFree x, (1 : ℝ)) =
        ((lightsFree x).card : ℝ) := by simp
    rw [hone] at hsum
    linarith only [hsum, hasum, hsat, hcount, hrows]
  refine ⟨x, R, hx, hqx, hR, hsafe, ?_, hc, hsat,
    fun j hj => (hcol j hj).2 (heq j hj), ?_⟩
  · intro r hr
    exact (hga r hr).trans_eq (haz r hr)
  · intro r hr
    by_contra hn
    have hz : ∀ j ∈ lightsFree x, (g r).linear (Pi.single j (1 : ℝ)) = 0 := by
      intro j hj
      by_contra h
      exact hn ⟨j, hj, h⟩
    have hs : ∑ j ∈ lightsFree x,
        (lightsPay (g r) x j 0 + lightsPay (g r) x j 1) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [lightsPay, hz j hj]
    have h := hrow r hr
    rw [haz r hr, hs] at h
    norm_num at h

private theorem lights_independent_extend {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ)
    (S : Finset (Fin d))
    (hS : LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.val))
    (j : Fin d) (hj : j ∉ S) (i : Fin m)
    (hij : M i j ≠ 0) (hi : ∀ k ∈ S, M i k = 0) :
    LinearIndependent ℝ
      (fun k : (insert j S : Finset (Fin d)) => fun l : Fin m => M l k.val) := by
  classical
  let T := insert j S
  let e : S → T := fun k => ⟨k.val, Finset.mem_insert_of_mem k.property⟩
  let j' : T := ⟨j, Finset.mem_insert_self _ _⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have he : ∑ k : T, c k * M i k.val = 0 := by
    have h := congrFun hc i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
  have hcj : c j' = 0 := by
    rw [Finset.sum_eq_single j'] at he
    · exact (mul_eq_zero.mp he).resolve_right hij
    · intro k _ hk
      have hne : k.val ≠ j := fun h => hk (Subtype.ext h)
      have hmem : k.val ∈ S := (Finset.mem_insert.mp k.property).resolve_left hne
      rw [hi k.val hmem, mul_zero]
    · simp
  have hinj : Function.Injective e := by
    intro k l h
    have hval := congrArg (fun z : T => z.val) h
    exact Subtype.ext hval
  have him : Finset.univ.image e = (Finset.univ : Finset T).erase j' := by
    ext k
    constructor
    · intro hk
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro he'
      have hval : l.val = j := congrArg Subtype.val he'
      exact hj (hval ▸ l.property)
    · intro hk
      have hne : k.val ≠ j :=
        fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
      have hmem : k.val ∈ S := (Finset.mem_insert.mp k.property).resolve_left hne
      exact Finset.mem_image.mpr ⟨⟨k.val, hmem⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  let F : T → (Fin m → ℝ) := fun k => c k • (fun l => M l k.val)
  have hsum : ∑ k : S, c (e k) • (fun l : Fin m => M l k.val) = 0 := by
    change ∑ k : S, F (e k) = 0
    rw [← Finset.sum_image hinj.injOn, him]
    have hfull : ∑ k : T, F k = 0 := hc
    rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ j')] at hfull
    have hz : F j' = 0 := by simp [F, hcj]
    rwa [hz, zero_add] at hfull
  have hzero := Fintype.linearIndependent_iff.mp hS (fun k => c (e k)) hsum
  intro k
  by_cases h : k.val = j
  · have he' : k = j' := Subtype.ext h
    rw [he']
    exact hcj
  · have hmem : k.val ∈ S := (Finset.mem_insert.mp k.property).resolve_left h
    exact hzero ⟨k.val, hmem⟩

set_option maxHeartbeats 1200000 in
private theorem lights_rounding_face {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i)
    (hW : roundW (scaledSlabMatrix f t) Finset.univ ≤ 1)
    (p : Fin d → ℝ) (hp : p ∈ slabCubeBody f)
    (hAct : (lightsActive f p).Nonempty) :
    let U := lightsSupport (scaledSlabMatrix f t)
    (∃ b : Fin d → Bool, lightsMatches p b ∧ lightsExterior f b ∧
      ∀ r ∈ lightsActive f p, reflectedHeight f r.1 r.2 (cornerVec b) < t r.1) ∨
    (∃ (b c : Fin d → Bool) (j : Fin d) (σ : Fin m → Bool),
      c = Function.update b j (!b j) ∧
      (∀ i ∈ U, (i, σ i) ∈ lightsActive f p) ∧
      ∀ a ∈ ({b, c} : Finset (Fin d → Bool)),
        lightsMatches p a ∧ lightsExterior f a ∧
        (∀ r ∈ lightsActive f p,
          reflectedHeight f r.1 r.2 (cornerVec a) ≤ t r.1) ∧
        (∀ r ∈ lightsActive f p,
          reflectedHeight f r.1 r.2 (cornerVec a) = t r.1 →
            r.1 ∈ U ∧ r.2 = σ r.1 ∧
              ∀ q ∈ lightsActive f p, q ≠ r →
                reflectedHeight f q.1 q.2 (cornerVec a) < t q.1)) := by
  classical
  let M := scaledSlabMatrix f t
  let U := lightsSupport M
  let A := lightsActive f p
  let g : Fin m × Bool → (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
    fun r => (t r.1)⁻¹ • reflectedHeight f r.1 r.2
  have hval : ∀ r y, g r y = reflectedHeight f r.1 r.2 y / t r.1 := by
    intro r y
    rw [div_eq_inv_mul]
    rfl
  have hlt : ∀ r y, g r y < 1 ↔ reflectedHeight f r.1 r.2 y < t r.1 := by
    intro r y
    rw [hval, div_lt_iff₀ (ht0 r.1), one_mul]
  have hle : ∀ r y, g r y ≤ 1 ↔ reflectedHeight f r.1 r.2 y ≤ t r.1 := by
    intro r y
    rw [hval, div_le_iff₀ (ht0 r.1), one_mul]
  have hrate : ∀ r j, |(g r).linear (Pi.single j (1 : ℝ))| = |M r.1 j| := by
    intro r j
    have he := lights_affine_delta (g r) (Pi.single j (1 : ℝ)) 0
    rw [sub_zero] at he
    rw [← he, hval, hval, ← sub_div, lights_affine_delta, sub_zero,
      abs_div, lights_signed_rate]
    change |slabCoeff f r.1 j| / |t r.1| = |slabCoeff f r.1 j / t r.1|
    rw [abs_div]
  obtain ⟨q, hq, hpq, hzero, hcard, hext, hd⟩ := lights_prepare f p hp hAct
  have hg : ∀ r ∈ A, g r q ≤ 0 := by
    intro r hr
    rw [hval]
    exact div_nonpos_of_nonpos_of_nonneg (hzero r hr) (ht0 r.1).le
  have hind : ∀ S : Finset (Fin d), S ⊆ lightsFree q →
      LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.val) := by
    intro S hS
    apply lights_prepared_independent f t ht0 p q hd S
    intro j hj hn
    exact False.elim (hn (hS hj))
  have hcA : A.card ≤ m := lights_active_card f p
  have hcq : (lightsFree q).card ≤ m - 1 := by
    change (lightsFree q).card < A.card at hcard
    omega
  have hwq : ∑ j ∈ lightsFree q, roundColWeight M j ≤ 1 :=
    lights_independent_weight M hW _ hcq (hind _ (Finset.Subset.refl _))
  by_cases hs : ∃ b, lightsMatches q b ∧ ∀ r ∈ A, g r (cornerVec b) < 1
  · obtain ⟨b, hb, hb'⟩ := hs
    exact Or.inl ⟨b, lights_matches_refines hpq hb, hext b hb,
      fun r hr => (hlt r _).mp (hb' r hr)⟩
  have hno : ∀ b, lightsMatches q b → ∃ r ∈ A, 1 ≤ g r (cornerVec b) := by
    intro b hb
    by_contra hn
    apply hs
    refine ⟨b, hb, ?_⟩
    intro r hr
    exact lt_of_not_ge fun h => hn ⟨r, hr, h⟩
  have hsum : ∀ R : Finset (Fin m × Bool), R ⊆ A → ∀ j,
      ∑ r ∈ R, |(g r).linear (Pi.single j (1 : ℝ))| =
        ∑ i ∈ R.image Prod.fst, |M i j| := by
    intro R hR j
    have hinj : Set.InjOn Prod.fst (↑R : Set (Fin m × Bool)) := by
      intro r hr s hs' h
      exact lights_active_inj f p (hR hr) (hR hs') h
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun r _ => hrate r j
  have hL : ∀ R : Finset (Fin m × Bool), R ⊆ A → ∀ j,
      ∑ r ∈ R, |(g r).linear (Pi.single j (1 : ℝ))| ≤ colSumAbs M j := by
    intro R hR j
    rw [hsum R hR j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => abs_nonneg _)
  have hL₀ : ∀ j, 0 ≤ colSumAbs M j := by
    intro j
    exact Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨x, R, hx, hqx, hR, hsafe, hgx, hcx, hsat, hcols, hrows⟩ :=
    lights_saturation g (colSumAbs M) hL₀ A hL q hq hg hwq hno
  let S := lightsFree x
  have hS : S ⊆ lightsFree q := lights_free_subset hqx
  have hiS : LinearIndependent ℝ (fun j : S => fun i : Fin m => M i j.val) :=
    hind S hS
  have hfull : ∀ j ∈ S, ∀ i, i ∉ R.image Prod.fst → M i j = 0 := by
    intro j hj i hi
    have he := (hcols j hj).2
    rw [hsum R hR j] at he
    have hsub : (insert i (R.image Prod.fst)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hb : ∑ k ∈ insert i (R.image Prod.fst), |M k j| ≤ colSumAbs M j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => abs_nonneg _)
    rw [Finset.sum_insert hi, he] at hb
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hRU : ∀ r ∈ R, r.1 ∈ U := by
    intro r hr
    obtain ⟨j, hj, hn⟩ := hrows r hr
    have hn' : M r.1 j ≠ 0 := by
      intro hz
      have he := hrate r j
      rw [hz, abs_zero] at he
      exact hn (abs_eq_zero.mp he)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, j, (hcols j hj).1, hn'⟩
  have hUR : ∀ i ∈ U, i ∈ R.image Prod.fst := by
    intro i hi
    by_contra hn
    obtain ⟨j, hjpos, hij⟩ := (Finset.mem_filter.mp hi).2
    have hj : j ∉ S := fun h => hij (hfull j h i hn)
    have hinj : Set.InjOn Prod.fst (↑R : Set (Fin m × Bool)) := by
      intro r hr s hs' he
      exact lights_active_inj f p (hR hr) (hR hs') he
    have hcm : R.card < m := by
      have hlt' : (R.image Prod.fst).card < (Finset.univ : Finset (Fin m)).card := by
        apply Finset.card_lt_card
        exact ⟨Finset.subset_univ _, fun h => hn (h (Finset.mem_univ _))⟩
      rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at hlt'
      exact hlt'
    have hcins : (insert j S).card ≤ m - 1 := by
      rw [Finset.card_insert_of_notMem hj]
      change S.card < R.card at hcx
      omega
    have hiins := lights_independent_extend M S hiS j hj i hij
      (fun k hk => hfull k hk i hn)
    have hb := lights_independent_weight M hW (insert j S) hcins hiins
    rw [Finset.sum_insert hj] at hb
    have he : ∑ k ∈ S, roundColWeight M k = 1 := hsat
    rw [he] at hb
    linarith
  let σ := lightsSigns f p
  have hU : ∀ i ∈ U, (i, σ i) ∈ A := by
    intro i hi
    obtain ⟨r, hr, he⟩ := Finset.mem_image.mp (hUR i hi)
    subst i
    have he' : (r.1, σ r.1) = r :=
      Prod.ext rfl (lights_active_sign f p (hR hr)).symm
    rw [he']
    exact hR hr
  let inc := fun (b : Fin d → Bool) (r : Fin m × Bool) =>
    (if r.2 then -(1 : ℝ) else 1) *
      ∑ j : Fin d, M r.1 j * (cornerVec b j - x j)
  have hinc : ∀ b r, g r (cornerVec b) - g r x = inc b r := by
    intro b r
    rw [hval, hval, ← sub_div, lights_reflected_scaled_delta]
  have hweak : ∀ b, lightsMatches x b → (∀ r ∈ A, inc b r ≤ 1) →
      ∀ r ∈ A, g r (cornerVec b) ≤ 1 := by
    intro b hb hbi r hr
    by_cases hrR : r ∈ R
    · linarith [hinc b r, hbi r hr, hgx r hrR]
    · exact (hsafe r hr hrR b hb).le
  have htied : ∀ b, lightsMatches x b → (∀ r ∈ A, inc b r ≤ 1) →
      ∀ r ∈ A, g r (cornerVec b) = 1 → r ∈ R ∧ inc b r = 1 := by
    intro b hb hbi r hr he
    have hrR : r ∈ R := by
      by_contra hn
      exact (ne_of_lt (hsafe r hr hn b hb)) he
    exact ⟨hrR, le_antisymm (hbi r hr) (by
      linarith [hinc b r, hgx r hrR])⟩
  have hround := one_sided_rounding_strict_or_adjacent_single_tie
    hNorm.1 hm M hW x hx A hAct
    (fun r hr s hs' he => lights_active_inj f p hr hs' he)
  change (∃ b, lightsMatches x b ∧ ∀ r ∈ A, inc b r < 1) ∨
    (∃ (b c : Fin d → Bool) (j : Fin d),
      lightsMatches x b ∧ lightsMatches x c ∧
      c = Function.update b j (!b j) ∧ 0 < roundColWeight M j ∧
      (∀ r ∈ A, inc b r ≤ 1) ∧ (A.filter fun r => inc b r = 1).card ≤ 1 ∧
      (∀ r ∈ A, inc c r ≤ 1) ∧ (A.filter fun r => inc c r = 1).card ≤ 1) at hround
  rcases hround with ⟨b, hb, hbi⟩ |
    ⟨b, c, j, hb, hc, hbc, _, hbi, hbn, hci, hcn⟩
  · exfalso
    obtain ⟨r, hr, hbad⟩ := hno b (lights_matches_refines hqx hb)
    by_cases hrR : r ∈ R
    · linarith [hinc b r, hbi r hr, hgx r hrR]
    · exact (not_lt_of_ge hbad) (hsafe r hr hrR b hb)
  · refine Or.inr ⟨b, c, j, σ, hbc, hU, ?_⟩
    intro a ha
    have hdata : lightsMatches x a ∧ (∀ r ∈ A, inc a r ≤ 1) ∧
        (A.filter fun r => inc a r = 1).card ≤ 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact ⟨hb, hbi, hbn⟩
      · exact ⟨hc, hci, hcn⟩
    obtain ⟨ham, hai, han⟩ := hdata
    have haq := lights_matches_refines hqx ham
    have haw := hweak a ham hai
    refine ⟨lights_matches_refines hpq haq, hext a haq, ?_, ?_⟩
    · intro r hr
      exact (hle r _).mp (haw r hr)
    · intro r hr he
      have her : g r (cornerVec a) = 1 := by
        rw [hval, he, div_self (ht0 r.1).ne']
      obtain ⟨hrR, hir⟩ := htied a ham hai r hr her
      refine ⟨hRU r hrR, lights_active_sign f p hr, ?_⟩
      intro s hs' hne
      apply (hlt s _).mp
      apply lt_of_le_of_ne (haw s hs')
      intro hes
      have his := (htied a ham hai s hs' hes).2
      have hsm : s ∈ A.filter fun r => inc a r = 1 :=
        Finset.mem_filter.mpr ⟨hs', his⟩
      have hrm : r ∈ A.filter fun r => inc a r = 1 :=
        Finset.mem_filter.mpr ⟨hr, hir⟩
      exact hne (Finset.card_le_one.mp han s hsm r hrm)

private theorem lights_rounding_cover {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i)
    (hW : roundW (scaledSlabMatrix f t) Finset.univ ≤ 1) :
    lightsCover f t (lightsSupport (scaledSlabMatrix f t)) := by
  classical
  intro p hp hAct
  let U := lightsSupport (scaledSlabMatrix f t)
  rcases lights_rounding_face hm f hNorm t ht0 hW p hp hAct with
    ⟨b, hb, hext, hstrict⟩ | ⟨b, c, j, σ, hc, hU, hcorners⟩
  · exact ⟨b, hb, lights_strict_corner f t U p b hext hstrict⟩
  · have hne : lightsParity Finset.univ b ≠ lightsParity Finset.univ c := by
      rw [hc]
      exact lightsParity_adjacent b j
    have hchoice : ∃ a ∈ ({b, c} : Finset (Fin d → Bool)),
        lightsParity U σ = lightsParity Finset.univ a := by
      rcases lightsParity_choice U σ b c hne with h | h
      · exact ⟨b, by simp, h⟩
      · exact ⟨c, by simp, h⟩
    obtain ⟨a, ha, hpar⟩ := hchoice
    obtain ⟨ham, hae, hale, hatie⟩ := hcorners a ha
    exact ⟨a, ham, lights_single_tie_corner f t U p a σ hae hU hpar hale hatie⟩

private theorem lights_general_budget {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hBudget : lightsBudget f t)
    (hW : roundW (scaledSlabMatrix f t) Finset.univ ≤ 1) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  apply lights_conclusion f
  exact lights_of_cover f hNorm t ht0 ht1 hBudget
    (lightsSupport (scaledSlabMatrix f t))
    (lights_rounding_cover hm f hNorm t ht0 hW)

/-- **Theorem 1.17 (`\label{X:lights}`, general `W ≤ 1`, §19):** Under `IsNormalizedSlabCube f`,
`0 < t_i ≤ 1/2`, `HasPerRowWitness f t`, and `roundW (scaledSlabMatrix f t) univ ≤ 1`, one light
in each open coordinate orthant illuminates `K`, so `I(K) ≤ 2^d`. -/
theorem theorem_1_17_general_proof {d m : ℕ} (hm : 1 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f)
    (t : Fin m → ℝ) (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1 / 2)
    (hWit : HasPerRowWitness f t)
    (hW : roundW (scaledSlabMatrix f t) Finset.univ ≤ 1) :
    (∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
      Illuminates (slabCubeBody f) (Set.range w)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  exact lights_general_budget hm f hNorm t ht0 ht1 (Or.inl hWit) hW

private theorem lights_weight_bound (L n : ℝ) (hn : 0 < n)
    (hL : L ≤ (1 + 1 / Real.sqrt n) ^ 2) :
    roundWeight L ≤ 1 / n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hq : 0 ≤ 1 / Real.sqrt n := by positivity
  have hroot : Real.sqrt L ≤ 1 + 1 / Real.sqrt n := by
    calc
      Real.sqrt L ≤ Real.sqrt ((1 + 1 / Real.sqrt n) ^ 2) :=
        Real.sqrt_le_sqrt hL
      _ = 1 + 1 / Real.sqrt n := Real.sqrt_sq (by positivity)
  have hmax : max 0 (Real.sqrt L - 1) ≤ 1 / Real.sqrt n := by
    exact max_le hq (by linarith)
  unfold roundWeight
  calc
    (max 0 (Real.sqrt L - 1)) ^ 2 ≤ (1 / Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (le_max_left _ _) hmax 2
    _ = 1 / n := by rw [div_pow, one_pow, Real.sq_sqrt hn.le]

private theorem lights_roundW_uniform {d m : ℕ}
    (M : Matrix (Fin m) (Fin d) ℝ)
    (hn : 0 < min d (m - 1))
    (hM : ∀ j, colSumAbs M j ≤
      (1 + 1 / Real.sqrt ((min d (m - 1) : ℕ) : ℝ)) ^ 2) :
    roundW M Finset.univ ≤ 1 := by
  classical
  let n := min d (m - 1)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hw : ∀ j, roundColWeight M j ≤ 1 / (n : ℝ) := by
    intro j
    exact lights_weight_bound (colSumAbs M j) n hn' (hM j)
  unfold roundW
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset _, by simp, ?_, by simp⟩
    exact linearIndependent_empty_type
  · rintro x ⟨S, _, hSc, _, hx⟩
    rw [hx]
    have hSd : S.card ≤ d := by
      simpa using Finset.card_le_univ S
    have hSn : S.card ≤ n := le_min hSd hSc
    have hSn' : (S.card : ℝ) ≤ n := by exact_mod_cast hSn
    calc
      ∑ j ∈ S, roundColWeight M j ≤ ∑ _j ∈ S, 1 / (n : ℝ) :=
        Finset.sum_le_sum fun j _ => hw j
      _ = (S.card : ℝ) * (1 / (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hSn' (by positivity)
      _ = 1 := by field_simp

private theorem lights_scaled_col {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (D : ℝ) (hD : 0 < D) (j : Fin d) :
    colSumAbs (scaledSlabMatrix f (fun _ => 1 / D)) j =
      (∑ i : Fin m, |slabCoeff f i j|) * D := by
  unfold colSumAbs
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp [scaledSlabMatrix, div_eq_mul_inv, abs_mul, abs_of_pos hD]

private theorem lights_roundW_explicit {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (D : ℝ) (hD : 0 < D)
    (hcol : ∀ j : Fin d, ∑ i : Fin m, |slabCoeff f i j| ≤
      (1 + 1 / Real.sqrt ((min d (m - 1) : ℕ) : ℝ)) ^ 2 / D) :
    roundW (scaledSlabMatrix f (fun _ => 1 / D)) Finset.univ ≤ 1 := by
  apply lights_roundW_uniform
  · omega
  · intro j
    rw [lights_scaled_col f D hD]
    exact (le_div_iff₀ hD).mp (hcol j)

private theorem lights_constant_budget {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (D : ℝ) (hD : 0 < D) (hmD : ((m - 1 : ℕ) : ℝ) ≤ D) :
    lightsBudget f (fun _ => 1 / D) := by
  classical
  right
  intro i
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [← mul_div_assoc, mul_one]
  exact (div_le_iff₀ hD).mpr (by simpa using hmD)

private theorem lights_midpoint_witness {d m : ℕ}
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hz : ∃ z ∈ slabCubeBody f, ∀ i : Fin m, f i z = 1 / 2) :
    HasPerRowWitness f (fun _ => 1 / 2) := by
  obtain ⟨z, hzK, hz⟩ := hz
  intro i
  refine ⟨z, hzK, ?_⟩
  intro k _
  rw [hz k]
  constructor <;> norm_num

/-- **Theorem 1.17 (`\label{X:lights}`, explicit column-sum corollaries, §19):** For `m ≥ 2` and
`ν = min(d, m - 1)`, one light per open coordinate orthant illuminates `K` when:
(1) `∑_i |a_{ij}| ≤ (1 + 1/√ν)² / max(2, m - 1)` for all `j`; or
(2) some `z ∈ K` has `f_i(z) = 1/2` for all `i` and `∑_i |a_{ij}| ≤ (1 + 1/√ν)² / 2` for all `j`. -/
theorem theorem_1_17_explicit_proof {d m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hNorm : IsNormalizedSlabCube f) :
    let ν : ℕ := min d (m - 1)
    ((∀ j : Fin d, ∑ i : Fin m, |slabCoeff f i j| ≤
        (1 + 1 / Real.sqrt (ν : ℝ)) ^ 2 / (max 2 (m - 1) : ℝ)) →
      (∃ w : (Fin d → Bool) → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
        Illuminates (slabCubeBody f) (Set.range w)) ∧
      illuminationNumber (slabCubeBody f) ≤ 2 ^ d) ∧
    ((∃ z ∈ slabCubeBody f, ∀ i : Fin m, f i z = 1 / 2) →
      (∀ j : Fin d, ∑ i : Fin m, |slabCoeff f i j| ≤
        (1 + 1 / Real.sqrt (ν : ℝ)) ^ 2 / 2) →
      (∃ w : (Fin d → Bool) → (Fin d → ℝ),
        (∀ v, IsStrictlyInwardAtCorner v (w v)) ∧
        Illuminates (slabCubeBody f) (Set.range w)) ∧
      illuminationNumber (slabCubeBody f) ≤ 2 ^ d) := by
  dsimp only
  have hm' : 1 ≤ m := by omega
  constructor
  · intro hcol
    let D : ℝ := max 2 ((m : ℝ) - 1)
    have hD2 : 2 ≤ D := le_max_left _ _
    have hD : 0 < D := by linarith
    have hmD : ((m - 1 : ℕ) : ℝ) ≤ D := by
      rw [Nat.cast_sub hm', Nat.cast_one]
      exact le_max_right _ _
    have hcol' : ∀ j : Fin d, ∑ i : Fin m, |slabCoeff f i j| ≤
        (1 + 1 / Real.sqrt ((min d (m - 1) : ℕ) : ℝ)) ^ 2 / D := by
      intro j
      simpa [D, Nat.cast_sub hm'] using hcol j
    have ht0 : ∀ _i : Fin m, 0 < 1 / D := fun _ => by positivity
    have ht1 : ∀ _i : Fin m, 1 / D ≤ 1 / 2 := by
      intro i
      exact one_div_le_one_div_of_le (by norm_num) hD2
    exact lights_general_budget hm' f hNorm (fun _ => 1 / D) ht0 ht1
      (lights_constant_budget f D hD hmD)
      (lights_roundW_explicit hNorm.1 hm f D hD hcol')
  · intro hz hcol
    exact theorem_1_17_general_proof hm' f hNorm (fun _ => 1 / 2)
      (fun _ => by norm_num) (fun _ => le_rfl)
      (lights_midpoint_witness f hz)
      (lights_roundW_explicit hNorm.1 hm f 2 (by norm_num) hcol)

private theorem lights_pair_parameters (v w : ℝ)
    (hw0 : 0 ≤ w) (hwv : w ≤ v) (hvw : v + w / 4 ≤ Real.sqrt (2 * v)) :
    0 ≤ v ∧ v ≤ 2 ∧ (v = 2 → w = 0) ∧ (v + w / 4) ^ 2 ≤ 2 * v := by
  have hv0 := hw0.trans hwv
  have hs : (v + w / 4) ^ 2 ≤ 2 * v := by
    calc
      (v + w / 4) ^ 2 ≤ (Real.sqrt (2 * v)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hvw 2
      _ = 2 * v := Real.sq_sqrt (by positivity)
  have hvs : v ^ 2 ≤ 2 * v := by
    exact le_trans (pow_le_pow_left₀ hv0 (by linarith : v ≤ v + w / 4) 2) hs
  have hv2 : v ≤ 2 := by
    by_contra h
    have hv : 2 < v := lt_of_not_ge h
    nlinarith
  refine ⟨hv0, hv2, ?_, hs⟩
  intro hv
  subst v
  nlinarith [sq_nonneg w]

private theorem lights_pair_quadratic (u t β : ℝ)
    (hu : 0 < u) (h : (u + t / 4) ^ 2 ≤ 2 * u) :
    β * (1 - β) * u + β * t / 4 ≤ 1 / 2 := by
  apply le_of_mul_le_mul_left _ hu
  nlinarith [sq_nonneg (2 * u * β - (u + t / 4))]

private theorem lights_pair_swapped_square (v w : ℝ)
    (hw : 0 < w) (hwv : w ≤ v) (hvw : v ≤ 4 * w)
    (hs : (v + w / 4) ^ 2 ≤ 2 * v) :
    (w + v / 4) ^ 2 ≤ 2 * w := by
  have hv : 0 < v := hw.trans_le hwv
  have hfactor : 0 ≤ 7 * v * w - v ^ 2 - w ^ 2 := by
    have h₁ := mul_nonneg hv.le (sub_nonneg.mpr hvw)
    have h₂ := mul_nonneg hw.le (sub_nonneg.mpr hwv)
    nlinarith
  have hprod := mul_nonneg (sub_nonneg.mpr hwv) hfactor
  have hmul := mul_le_mul_of_nonneg_left hs hw.le
  apply le_of_mul_le_mul_left _ hv
  nlinarith

private theorem lights_pair_average (v w β : ℝ)
    (hw0 : 0 ≤ w) (hwv : w ≤ v) (hvw : v + w / 4 ≤ Real.sqrt (2 * v))
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    β * (1 - β) * v + β * w / 4 ≤ 1 / 2 ∧
      β * (1 - β) * w + β * v / 4 ≤ 1 / 2 := by
  obtain ⟨hv0, hv2, _, hs⟩ := lights_pair_parameters v w hw0 hwv hvw
  rcases hv0.eq_or_lt with hv | hv
  · have hw : w = 0 := by linarith
    rw [← hv, hw]
    constructor <;> norm_num
  · refine ⟨lights_pair_quadratic v w β hv hs, ?_⟩
    by_cases hbig : 4 * w ≤ v
    · have hb : 0 ≤ 1 - β := by linarith
      have hβw : β * w ≤ v / 4 := by
        nlinarith [mul_le_mul_of_nonneg_right hβ1 hw0]
      have hmul := mul_le_mul_of_nonneg_left hβw hb
      nlinarith
    · have hlt : v < 4 * w := lt_of_not_ge hbig
      have hw : 0 < w := by linarith
      exact lights_pair_quadratic w v β hw
        (lights_pair_swapped_square v w hw hwv hlt.le hs)

private theorem lights_edge_obstruction (s x y v : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1)
    (hx : 1 / 2 ≤ -s * x) (hy : 1 / 2 ≤ (1 - s) * y)
    (hxy : |x| + |y| ≤ v) (hv : v < 2) : False := by
  have hx' : 1 / 2 ≤ s * |x| := by
    have h := mul_le_mul_of_nonneg_left (neg_le_abs x) hs0.le
    nlinarith
  have hy' : 1 / 2 ≤ (1 - s) * |y| := by
    have h := mul_le_mul_of_nonneg_left (le_abs_self y) (by linarith : 0 ≤ 1 - s)
    exact hy.trans h
  have h₁ := mul_le_mul_of_nonneg_left hx' (by linarith : 0 ≤ 1 - s)
  have h₂ := mul_le_mul_of_nonneg_left hy' hs0.le
  have h₃ := mul_le_mul_of_nonneg_left hxy
    (mul_nonneg hs0.le (by linarith : 0 ≤ 1 - s))
  have h₄ := mul_lt_mul_of_pos_left hv
    (mul_pos hs0 (by linarith : 0 < 1 - s))
  nlinarith [sq_nonneg (s - 1 / 2)]

private theorem lights_square_average (α β u t Xl Xr Yh Yl Yr : ℝ)
    (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
    (hb0 : 0 ≤ β) (hb1 : β ≤ 1)
    (ht : 0 ≤ t)
    (hh : 1 / 2 ≤ -β * Yh)
    (hl : 1 / 2 ≤ -α * Xl + (1 - β) * Yl)
    (hr : 1 / 2 ≤ (1 - α) * Xr + (1 - β) * Yr)
    (hyl : Yl - Yh ≤ u) (hyr : Yr - Yh ≤ u)
    (hxl : Xr - Xl ≤ t) :
    1 / 2 ≤ β * (1 - β) * u + β * t / 4 := by
  have h1 : 1 / 2 ≤
      α * (1 - α) * (Xr - Xl) +
        (1 - β) * ((1 - α) * Yl + α * Yr) := by
    have hl' := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 1 - α)
    have hr' := mul_le_mul_of_nonneg_left hr ha0
    nlinarith
  have h2 : (1 - α) * Yl + α * Yr ≤ u + Yh := by
    have hl' := mul_le_mul_of_nonneg_left hyl (by linarith : 0 ≤ 1 - α)
    have hr' := mul_le_mul_of_nonneg_left hyr ha0
    nlinarith
  have h3 : α * (1 - α) * (Xr - Xl) ≤ t / 4 := by
    have h₁ := mul_le_mul_of_nonneg_left hxl
      (mul_nonneg ha0 (by linarith : 0 ≤ 1 - α))
    have h₂ := mul_nonneg (sq_nonneg (α - 1 / 2)) ht
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - β)
  have h5 : 1 / 2 ≤ t / 4 + (1 - β) * (u + Yh) := by
    linarith
  have h6 := mul_le_mul_of_nonneg_left h5 hb0
  have h7 := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 1 - β)
  nlinarith

private theorem lights_square_equality (α β u t Xl Xr Yh Yl Yr : ℝ)
    (ha0 : 0 < α) (ha1 : α < 1)
    (hb0 : 0 < β) (hb1 : β < 1)
    (hu0 : 0 ≤ u) (hu2 : u < 2)
    (ht0 : 0 ≤ t) (ht2 : t < 2)
    (hh : 1 / 2 ≤ -β * Yh)
    (hl : 1 / 2 ≤ -α * Xl + (1 - β) * Yl)
    (hr : 1 / 2 ≤ (1 - α) * Xr + (1 - β) * Yr)
    (hyl : Yl - Yh ≤ u) (hyr : Yr - Yh ≤ u)
    (hxl : Xr - Xl ≤ t)
    (havg : β * (1 - β) * u + β * t / 4 ≤ 1 / 2) :
    α = 1 / 2 ∧ -β * Yh = 1 / 2 ∧ Xl = -(t / 2) ∧ Xr = t / 2 ∧
      0 < Yl ∧ 0 < Yr := by
  have hb : 0 < 1 - β := by linarith
  have ha : 0 < 1 - α := by linarith
  have hlow := lights_square_average α β u t Xl Xr Yh Yl Yr
    ha0.le ha1.le hb0.le hb1.le ht0 hh hl hr hyl hyr hxl
  have htp : 0 < t := by
    by_contra h
    have ht : t = 0 := le_antisymm (le_of_not_gt h) ht0
    have hq : β * (1 - β) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (β - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_right hq hu0
    rw [ht] at hlow
    nlinarith
  have hC : (1 - β) * (u + Yh) ≤ 1 / 2 - t / 4 := by
    apply le_of_mul_le_mul_left _ hb0
    have h := mul_le_mul_of_nonneg_left hh hb.le
    nlinarith
  have hleft : t / 4 ≤ -α * Xl := by
    have h := mul_le_mul_of_nonneg_left hyl hb.le
    nlinarith
  have hright : t / 4 ≤ (1 - α) * Xr := by
    have h := mul_le_mul_of_nonneg_left hyr hb.le
    nlinarith
  have heα : α = 1 / 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hleft ha.le
    have h₂ := mul_le_mul_of_nonneg_left hright ha0.le
    have h₃ := mul_le_mul_of_nonneg_left hxl (mul_nonneg ha0.le ha.le)
    have hsq : (α - 1 / 2) ^ 2 * t ≤ 0 := by nlinarith
    have hzero : (α - 1 / 2) ^ 2 ≤ 0 := by
      apply le_of_mul_le_mul_right _ htp
      simpa using hsq
    nlinarith [sq_nonneg (α - 1 / 2)]
  subst α
  have heXl : Xl = -(t / 2) := by linarith
  have heXr : Xr = t / 2 := by linarith
  have heC : (1 - β) * (u + Yh) = 1 / 2 - t / 4 := by
    have h := mul_le_mul_of_nonneg_left hyl hb.le
    rw [heXl] at hl
    nlinarith
  have heYh : -β * Yh = 1 / 2 := by
    have h := congrArg (fun x : ℝ => β * x) heC
    apply le_antisymm _ hh
    apply le_of_mul_le_mul_left _ hb
    nlinarith
  have hYl : 0 < Yl := by
    by_contra h
    have h' := mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt h)
    rw [heXl] at hl
    nlinarith
  have hYr : 0 < Yr := by
    by_contra h
    have h' := mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_gt h)
    rw [heXr] at hr
    nlinarith
  exact ⟨rfl, heYh, heXl, heXr, hYl, hYr⟩

private theorem lights_pair_entry {d : ℕ}
    (M : Matrix (Fin 3) (Fin d) ℝ) (j : Fin d)
    (i k : Fin 3) (hik : i ≠ k) :
    |M i j| + |M k j| ≤ colTwoLargest M j := by
  classical
  let S : Set ℝ := {x | ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧
    x = |M i₁ j| + |M i₂ j|}
  have hfinite : S.Finite := by
    have hsub : S ⊆ Set.range (fun p : Fin 3 × Fin 3 =>
        |M p.1 j| + |M p.2 j|) := by
      rintro x ⟨i₁, i₂, _, rfl⟩
      exact ⟨(i₁, i₂), rfl⟩
    exact (Set.finite_range _).subset hsub
  have hle : |M i j| + |M k j| ≤ sSup S :=
    le_csSup hfinite.bddAbove ⟨i, k, hik, rfl⟩
  simpa [colTwoLargest, S] using hle

private theorem lights_pair_zero_col {d : ℕ}
    (M : Matrix (Fin 3) (Fin d) ℝ) (j : Fin d)
    (hj : colTwoLargest M j ≤ 0) (i : Fin 3) :
    M i j = 0 := by
  obtain ⟨k, hik⟩ : ∃ k : Fin 3, i ≠ k := by
    by_cases h : i = 0
    · exact ⟨1, by omega⟩
    · exact ⟨0, h⟩
  have h := (lights_pair_entry M j i k hik).trans hj
  exact abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (M k j)]) (abs_nonneg _))

private theorem lights_single_coordinate_body {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (j₀ : Fin d)
    (hzero : ∀ j : Fin d, j ≠ j₀ → ∀ i : Fin 3, slabCoeff f i j = 0) :
    slabCubeBody f = unitCube d := by
  classical
  apply Set.Subset.antisymm
  · exact fun _ hx => hx.1
  · intro x hx
    refine ⟨hx, ?_⟩
    intro i
    obtain ⟨⟨a, ha, ha₀⟩, ⟨b, hb, hb₁⟩⟩ := hNorm.2.2.1 j₀
    have hdiff : ∀ y z : Fin d → ℝ,
        f i y - f i z = slabCoeff f i j₀ * (y j₀ - z j₀) := by
      intro y z
      rw [lights_affine_expansion]
      change ∑ j : Fin d, slabCoeff f i j * (y j - z j) = _
      rw [Finset.sum_eq_single j₀]
      · intro j _ hj
        rw [hzero j hj i, zero_mul]
      · simp
    have hxa := hdiff x a
    have hba := hdiff b a
    rw [ha₀, sub_zero] at hxa
    rw [ha₀, hb₁, sub_zero, mul_one] at hba
    have he : f i x = (1 - x j₀) * f i a + x j₀ * f i b := by
      rw [← hba] at hxa
      nlinarith
    obtain ⟨hx₀, hx₁⟩ := hx j₀
    obtain ⟨ha₁, ha₂⟩ := ha.2 i
    obtain ⟨hb₂, hb₃⟩ := hb.2 i
    rw [he]
    constructor
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr hx₁) ha₁) (mul_nonneg hx₀ hb₂)
    · have h₁ := mul_le_mul_of_nonneg_left ha₂ (sub_nonneg.mpr hx₁)
      have h₂ := mul_le_mul_of_nonneg_left hb₃ hx₀
      linarith

private theorem lights_cube_directions (d : ℕ) :
    ∃ w : (Fin d → Bool) → (Fin d → ℝ),
      (∀ b, IsStrictlyInwardAtCorner b (w b)) ∧
      Illuminates (unitCube d) (Set.range w) := by
  classical
  let w : (Fin d → Bool) → (Fin d → ℝ) :=
    fun b j => if b j then -1 else 1
  refine ⟨w, ?_, ?_⟩
  · intro b j
    cases h : b j <;> norm_num [w, h]
  · intro p hp
    rw [intrinsicFrontier_eq_sdiff (isConvexBody_unitCube d).isClosed] at hp
    have hpC : p ∈ unitCube d := hp.1
    let b : Fin d → Bool := fun j => decide (1 / 2 ≤ p j)
    refine ⟨w b, ⟨b, rfl⟩, 1 / 4, by norm_num, ?_⟩
    rw [intrinsicInterior_unitCube]
    intro j
    obtain ⟨h₀, h₁⟩ := hpC j
    change 0 < p j + (1 / 4 : ℝ) * w b j ∧
      p j + (1 / 4 : ℝ) * w b j < 1
    by_cases h : 1 / 2 ≤ p j
    · have he : w b j = -1 := by
        simp only [w, b, decide_eq_true_eq, if_pos h]
      rw [he]
      constructor <;> linarith
    · have he : w b j = 1 := by
        simp only [w, b, decide_eq_true_eq, if_neg h]
      rw [he]
      constructor <;> linarith

private def lightsBit (s : Bool) : ℝ := if s then 1 else 0

private def lightsBoard {d : ℕ} (q : Fin d → ℝ)
    (j k : Fin d) (a b : Bool) : Fin d → Bool :=
  fun i => if i = j then a else if i = k then b else decide (q i = 1)

private theorem lights_board_matches {d : ℕ}
    (q : Fin d → ℝ) (j k : Fin d)
    (hj : j ∈ lightsFree q) (hk : k ∈ lightsFree q)
    (a b : Bool) :
    lightsMatches q (lightsBoard q j k a b) := by
  intro i
  by_cases hij : i = j
  · subst i
    obtain ⟨h₀, h₁⟩ := (lights_free_iff q j).mp hj
    exact ⟨fun h => False.elim (h₀ h), fun h => False.elim (h₁ h)⟩
  by_cases hik : i = k
  · subst i
    obtain ⟨h₀, h₁⟩ := (lights_free_iff q k).mp hk
    exact ⟨fun h => False.elim (h₀ h), fun h => False.elim (h₁ h)⟩
  constructor <;> intro h <;> simp [lightsBoard, hij, hik, h]

private theorem lights_board_swap {d : ℕ}
    (q : Fin d → ℝ) (j k : Fin d) (hjk : j ≠ k)
    (a b : Bool) :
    lightsBoard q j k a b = lightsBoard q k j b a := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [lightsBoard, hjk]
  · simp [lightsBoard, hi]

private theorem lights_board_parity {d : ℕ}
    (q : Fin d → ℝ) (j k : Fin d) (b : Bool) :
    lightsParity Finset.univ (lightsBoard q j k false b) ≠
      lightsParity Finset.univ (lightsBoard q j k true b) := by
  apply lightsParity_ne Finset.univ j (Finset.mem_univ _)
  · simp [lightsBoard]
  · intro i _ hi
    simp [lightsBoard, hi]

private theorem lights_board_value {d : ℕ}
    (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (q : Fin d → ℝ) (j k : Fin d) (hjk : j ≠ k)
    (hfree : lightsFree q = {j, k}) (a b : Bool) :
    g (cornerVec (lightsBoard q j k a b)) =
      g q + (lightsBit a - q j) * g.linear (Pi.single j (1 : ℝ)) +
        (lightsBit b - q k) * g.linear (Pi.single k (1 : ℝ)) := by
  classical
  have hj : j ∈ lightsFree q := by simp [hfree]
  have hk : k ∈ lightsFree q := by simp [hfree]
  have h := lights_delta_free g
    (lights_corner_refines (lights_board_matches q j k hj hk a b))
  rw [hfree, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at h
  have he₁ : cornerVec (lightsBoard q j k a b) j = lightsBit a := by
    simp [cornerVec, lightsBoard, lightsBit]
  have he₂ : cornerVec (lightsBoard q j k a b) k = lightsBit b := by
    simp [cornerVec, lightsBoard, lightsBit, Ne.symm hjk]
  rw [he₁, he₂] at h
  linarith

private theorem lights_pair_rate_bound {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ) (p : Fin d → ℝ)
    (j : Fin d) (v : ℝ)
    (hv : colTwoLargest (fun i j => slabCoeff f i j) j ≤ v)
    {r s : Fin 3 × Bool}
    (hr : r ∈ lightsActive f p) (hs : s ∈ lightsActive f p)
    (hne : r ≠ s) :
    |(reflectedHeight f r.1 r.2).linear (Pi.single j (1 : ℝ))| +
      |(reflectedHeight f s.1 s.2).linear (Pi.single j (1 : ℝ))| ≤ v := by
  rw [lights_signed_rate, lights_signed_rate]
  have hne' : r.1 ≠ s.1 := fun h => hne (lights_active_inj f p hr hs h)
  exact (lights_pair_entry (fun i j => slabCoeff f i j) j r.1 s.1 hne').trans hv

private theorem lights_pair_edge {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (j : Fin d) (hfree : lightsFree q = {j})
    (v : ℝ) (hv2 : v < 2)
    (hmax : colTwoLargest (fun i j => slabCoeff f i j) j ≤ v)
    (hzero : ∀ r ∈ lightsActive f p, reflectedHeight f r.1 r.2 q ≤ 0)
    (hbad : ∀ b, lightsMatches q b →
      ∃ r ∈ lightsActive f p, 1 / 2 ≤ reflectedHeight f r.1 r.2 (cornerVec b)) :
    False := by
  classical
  have hj : j ∈ lightsFree q := by simp [hfree]
  obtain ⟨hs₀, hs₁⟩ := lights_free_bounds hq hj
  let B := fun a => lightsBoard q j j a a
  have hB : ∀ a, lightsMatches q (B a) :=
    fun a => lights_board_matches q j j hj hj a a
  obtain ⟨r, hr, hrb⟩ := hbad (B false) (hB false)
  obtain ⟨s, hs, hsb⟩ := hbad (B true) (hB true)
  let X := fun r : Fin 3 × Bool =>
    (reflectedHeight f r.1 r.2).linear (Pi.single j (1 : ℝ))
  have hval : ∀ (r : Fin 3 × Bool) (a : Bool),
      reflectedHeight f r.1 r.2 (cornerVec (B a)) -
        reflectedHeight f r.1 r.2 q = X r * (lightsBit a - q j) := by
    intro r a
    rw [lights_delta_free _ (lights_corner_refines (hB a)), hfree,
      Finset.sum_singleton]
    simp [B, lightsBoard, cornerVec, lightsBit, X]
  have hleft : 1 / 2 ≤ -q j * X r := by
    have he := hval r false
    simp only [lightsBit, Bool.false_eq_true, ↓reduceIte] at he
    nlinarith [hzero r hr]
  have hright : 1 / 2 ≤ (1 - q j) * X s := by
    have he := hval s true
    simp only [lightsBit, ↓reduceIte] at he
    nlinarith [hzero s hs]
  have hrs : r ≠ s := by
    intro he
    subst s
    have hl := mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hs₁.le)
    have hr' := mul_le_mul_of_nonneg_left hright hs₀.le
    nlinarith
  exact lights_edge_obstruction (q j) (X r) (X s) v hs₀ hs₁
    hleft hright (lights_pair_rate_bound f p j v hmax hr hs hrs) hv2

private theorem lights_three_rows
    {R : Finset (Fin 3 × Bool)} (hc : R.card ≤ 3)
    {h l r : Fin 3 × Bool} (hh : h ∈ R) (hl : l ∈ R) (hr : r ∈ R)
    (hhl : h ≠ l) (hhr : h ≠ r) (hlr : l ≠ r) :
    ∀ s ∈ R, s = h ∨ s = l ∨ s = r := by
  classical
  intro s hs
  by_contra hn
  have hsh : s ≠ h := fun he => hn (Or.inl he)
  have hsl : s ≠ l := fun he => hn (Or.inr (Or.inl he))
  have hsr : s ≠ r := fun he => hn (Or.inr (Or.inr he))
  have hsub : ({s, h, l, r} : Finset (Fin 3 × Bool)) ⊆ R := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  have he : ({s, h, l, r} : Finset (Fin 3 × Bool)).card = 4 := by
    simp [hsh, hsl, hsr, hhl, hhr, hlr]
  omega

private theorem lights_pair_bottom {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p : Fin d → ℝ)
    (B : Bool → Bool → Fin d → Bool)
    (Z X Y : Fin 3 × Bool → ℝ)
    (α β u t : ℝ)
    (ha₀ : 0 < α) (ha₁ : α < 1)
    (hb₀ : 0 < β) (hb₁ : β < 1)
    (hu₀ : 0 ≤ u) (hu₂ : u < 2)
    (ht₀ : 0 ≤ t) (ht₂ : t < 2)
    (havg : β * (1 - β) * u + β * t / 4 ≤ 1 / 2)
    (hz : ∀ r ∈ lightsActive f p, Z r ≤ 0)
    (hX : ∀ r ∈ lightsActive f p, ∀ s ∈ lightsActive f p,
      X r - X s ≤ t)
    (hY : ∀ r ∈ lightsActive f p, ∀ s ∈ lightsActive f p,
      Y r - Y s ≤ u)
    (hval : ∀ (r : Fin 3 × Bool) (a b : Bool),
      reflectedHeight f r.1 r.2 (cornerVec (B a b)) =
        Z r + (lightsBit a - α) * X r + (lightsBit b - β) * Y r)
    (hpar : lightsParity Finset.univ (B false false) ≠
      lightsParity Finset.univ (B true false))
    (hext : ∀ a, lightsExterior f (B a false))
    (hbad : ∀ a, ∃ r ∈ lightsActive f p,
      1 / 2 ≤ reflectedHeight f r.1 r.2 (cornerVec (B a true)))
    (h : Fin 3 × Bool) (hh : h ∈ lightsActive f p)
    (hbottom : ∀ a, 1 / 2 ≤ reflectedHeight f h.1 h.2 (cornerVec (B a false))) :
    ∃ a, ∀ r ∈ lightsActive f p,
      lightsRequest f (fun _ => 1 / 2) Finset.univ (B a false) r := by
  classical
  obtain ⟨l, hl, htl⟩ := hbad false
  obtain ⟨r, hr, htr⟩ := hbad true
  have hbl := hbottom false
  have hbr := hbottom true
  rw [hval h false false] at hbl
  rw [hval h true false] at hbr
  rw [hval l false true] at htl
  rw [hval r true true] at htr
  simp only [lightsBit, Bool.false_eq_true, ↓reduceIte] at hbl hbr htl htr
  have hH : 1 / 2 ≤ -β * Y h := by
    have h₁ := mul_le_mul_of_nonneg_left hbl (sub_nonneg.mpr ha₁.le)
    have h₂ := mul_le_mul_of_nonneg_left hbr ha₀.le
    nlinarith [hz h hh]
  have hL : 1 / 2 ≤ -α * X l + (1 - β) * Y l := by
    nlinarith [hz l hl]
  have hR : 1 / 2 ≤ (1 - α) * X r + (1 - β) * Y r := by
    nlinarith [hz r hr]
  have hyl := hY l hl h hh
  have hyr := hY r hr h hh
  have hxl := hX r hr l hl
  obtain ⟨ha, hyh, hxl', hxr', hyl', hyr'⟩ :=
    lights_square_equality α β u t (X l) (X r) (Y h) (Y l) (Y r)
      ha₀ ha₁ hb₀ hb₁ hu₀ hu₂ ht₀ ht₂ hH hL hR hyl hyr hxl havg
  have htp : 0 < t := by
    have hlow := lights_square_average α β u t (X l) (X r) (Y h) (Y l) (Y r)
      ha₀.le ha₁.le hb₀.le hb₁.le ht₀ hH hL hR hyl hyr hxl
    by_contra hn
    have he : t = 0 := le_antisymm (le_of_not_gt hn) ht₀
    rw [he] at hlow
    nlinarith [mul_nonneg (sq_nonneg (β - 1 / 2)) hu₀]
  have hyhn : Y h < 0 := by
    by_contra hn
    have hm := mul_nonneg hb₀.le (le_of_not_gt hn)
    linarith
  have hhl : h ≠ l := by
    intro he
    rw [he] at hyhn
    linarith
  have hhr : h ≠ r := by
    intro he
    rw [he] at hyhn
    linarith
  have hlr : l ≠ r := by
    intro he
    rw [he] at hxl'
    linarith
  have hall := lights_three_rows (lights_active_card f p) hh hl hr hhl hhr hlr
  have hfull : (lightsActive f p).image Prod.fst = Finset.univ := by
    have hsub : ({h, l, r} : Finset (Fin 3 × Bool)) ⊆ lightsActive f p := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    have hthree : ({h, l, r} : Finset (Fin 3 × Bool)).card = 3 := by
      simp [hhl, hhr, hlr]
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_image_of_injOn (lights_active_inj f p)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  let σ := lightsSigns f p
  have hσ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), (i, σ i) ∈ lightsActive f p := by
    intro i hi
    rw [← hfull] at hi
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp hi
    subst i
    have he' : (s.1, σ s.1) = s :=
      Prod.ext rfl (lights_active_sign f p hs).symm
    rwa [he']
  have hhZ : Z h = 0 := by
    rw [ha] at hbl hbr
    linarith [hz h hh]
  have hhX : X h = 0 := by
    rw [ha] at hbl hbr
    linarith
  have hHval : ∀ a, reflectedHeight f h.1 h.2 (cornerVec (B a false)) = 1 / 2 := by
    intro a
    rw [hval, hhZ, hhX]
    simp only [lightsBit, Bool.false_eq_true, ↓reduceIte]
    linarith
  have hother : ∀ a, ∀ s ∈ lightsActive f p, s ≠ h →
      reflectedHeight f s.1 s.2 (cornerVec (B a false)) < 1 / 2 := by
    intro a s hs hne
    rw [hval, ha]
    rcases hall s hs with he | he | he
    · exact False.elim (hne he)
    · subst s
      rw [hxl']
      have hneg := mul_pos hb₀ hyl'
      cases a <;> simp only [lightsBit, Bool.false_eq_true, ↓reduceIte] <;>
        nlinarith [hz l hl]
    · subst s
      rw [hxr']
      have hneg := mul_pos hb₀ hyr'
      cases a <;> simp only [lightsBit, Bool.false_eq_true, ↓reduceIte] <;>
        nlinarith [hz r hr]
  have hpick : ∃ a, lightsParity Finset.univ σ =
      lightsParity Finset.univ (B a false) := by
    rcases lightsParity_choice Finset.univ σ (B false false) (B true false) hpar with h₁ | h₂
    · exact ⟨false, h₁⟩
    · exact ⟨true, h₂⟩
  obtain ⟨a, hpa⟩ := hpick
  refine ⟨a, lights_single_tie_corner f (fun _ => 1 / 2) Finset.univ
    p (B a false) σ (hext a) hσ hpa ?_ ?_⟩
  · intro s hs
    by_cases he : s = h
    · subst s
      exact (hHval a).le
    · exact (hother a s hs he).le
  · intro s hs he
    have hsh : s = h := by
      by_contra hn
      exact (ne_of_lt (hother a s hs hn)) he
    subst s
    exact ⟨Finset.mem_univ _, lights_active_sign f p hh, hother a⟩

private theorem lights_pair_square {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (p q : Fin d → ℝ) (hq : q ∈ unitCube d)
    (j k : Fin d) (hjk : j ≠ k) (hfree : lightsFree q = {j, k})
    (hzero : ∀ r ∈ lightsActive f p, reflectedHeight f r.1 r.2 q ≤ 0)
    (hext : ∀ b, lightsMatches q b → lightsExterior f b)
    (v w : ℝ) (hw0 : 0 ≤ w) (hwv : w ≤ v) (hv2 : v < 2)
    (havg : ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      β * (1 - β) * v + β * w / 4 ≤ 1 / 2 ∧
        β * (1 - β) * w + β * v / 4 ≤ 1 / 2)
    (hmax : ∀ j : Fin d, colTwoLargest (fun i j => slabCoeff f i j) j ≤ v)
    (hsecond : ∃ j₀ : Fin d, ∀ j : Fin d, j ≠ j₀ →
      colTwoLargest (fun i j => slabCoeff f i j) j ≤ w)
    (hbad : ∀ b, lightsMatches q b →
      ∃ r ∈ lightsActive f p, 1 / 2 ≤ reflectedHeight f r.1 r.2 (cornerVec b))
    (hfail : ∀ b, lightsMatches q b →
      (∀ r ∈ lightsActive f p, lightsRequest f (fun _ => 1 / 2) Finset.univ b r) →
      False) :
    False := by
  classical
  let g := fun r : Fin 3 × Bool => reflectedHeight f r.1 r.2
  let A := fun (i : Fin d) (r : Fin 3 × Bool) =>
    (g r).linear (Pi.single i (1 : ℝ))
  obtain ⟨j₀, hj₀⟩ := hsecond
  have hrow : ∀ (i n : Fin d), i ≠ n → lightsFree q = {i, n} →
      ∀ (c : Bool) (h : Fin 3 × Bool), h ∈ lightsActive f p →
      (∀ a, 1 / 2 ≤ g h (cornerVec (lightsBoard q i n a c))) → False := by
    intro i n hin hfree' c h hh hbot
    have hi : i ∈ lightsFree q := by simp [hfree']
    have hn : n ∈ lightsFree q := by simp [hfree']
    obtain ⟨ha₀, ha₁⟩ := lights_free_bounds hq hi
    obtain ⟨hn₀, hn₁⟩ := lights_free_bounds hq hn
    let β := if c then 1 - q n else q n
    let Y := fun r => if c then -A n r else A n r
    let B := fun (a b : Bool) => lightsBoard q i n a (if b then !c else c)
    have hb₀ : 0 < β := by
      cases c <;> simp only [β, Bool.false_eq_true, ↓reduceIte] <;> linarith
    have hb₁ : β < 1 := by
      cases c <;> simp only [β, Bool.false_eq_true, ↓reduceIte] <;> linarith
    have hB : ∀ a b, lightsMatches q (B a b) :=
      fun a b => lights_board_matches q i n hi hn a _
    have hbound : ∃ u t : ℝ, 0 ≤ u ∧ u < 2 ∧ 0 ≤ t ∧ t < 2 ∧
        colTwoLargest (fun i j => slabCoeff f i j) n ≤ u ∧
        colTwoLargest (fun i j => slabCoeff f i j) i ≤ t ∧
        β * (1 - β) * u + β * t / 4 ≤ 1 / 2 := by
      by_cases he : i = j₀
      · have hne : n ≠ j₀ := by rw [← he]; exact Ne.symm hin
        exact ⟨w, v, hw0, hwv.trans_lt hv2, hw0.trans hwv, hv2,
          hj₀ n hne, hmax i, (havg β hb₀.le hb₁.le).2⟩
      · exact ⟨v, w, hw0.trans hwv, hv2, hw0, hwv.trans_lt hv2,
          hmax n, hj₀ i he, (havg β hb₀.le hb₁.le).1⟩
    obtain ⟨u, t, hu₀, hu₂, ht₀, ht₂, hu, ht, hav⟩ := hbound
    have hX : ∀ r ∈ lightsActive f p, ∀ s ∈ lightsActive f p,
        A i r - A i s ≤ t := by
      intro r hr s hs
      by_cases he : r = s
      · rw [he, sub_self]
        exact ht₀
      · have hle : |A i r| + |A i s| ≤ t :=
          lights_pair_rate_bound f p i t ht hr hs he
        linarith [le_abs_self (A i r), neg_le_abs (A i s)]
    have hY : ∀ r ∈ lightsActive f p, ∀ s ∈ lightsActive f p,
        Y r - Y s ≤ u := by
      intro r hr s hs
      by_cases he : r = s
      · rw [he, sub_self]
        exact hu₀
      · have hle : |A n r| + |A n s| ≤ u :=
          lights_pair_rate_bound f p n u hu hr hs he
        cases c <;> simp only [Y, Bool.false_eq_true, ↓reduceIte] <;>
          linarith [le_abs_self (A n r), neg_le_abs (A n r),
            le_abs_self (A n s), neg_le_abs (A n s)]
    have hval : ∀ (r : Fin 3 × Bool) (a b : Bool),
        reflectedHeight f r.1 r.2 (cornerVec (B a b)) =
          g r q + (lightsBit a - q i) * A i r + (lightsBit b - β) * Y r := by
      intro r a b
      change g r (cornerVec (lightsBoard q i n a (if b then !c else c))) = _
      rw [lights_board_value (g r) q i n hin hfree']
      cases b <;> cases c <;>
        simp only [lightsBit, β, Y, A, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false, Bool.not_true] <;> ring
    have hpar : lightsParity Finset.univ (B false false) ≠
        lightsParity Finset.univ (B true false) :=
      lights_board_parity q i n c
    obtain ⟨a, ha⟩ := lights_pair_bottom f p B (fun r => g r q) (A i) Y
      (q i) β u t ha₀ ha₁ hb₀ hb₁ hu₀ hu₂ ht₀ ht₂ hav hzero hX hY hval
      hpar (fun a => hext _ (hB a false))
      (fun a => hbad _ (hB a true)) h hh hbot
    exact hfail _ (hB a false) ha
  have hj : j ∈ lightsFree q := by simp [hfree]
  have hk : k ∈ lightsFree q := by simp [hfree]
  let B := lightsBoard q j k
  let F := fun (r : Fin 3 × Bool) (a b : Bool) => g r (cornerVec (B a b))
  have hb : ∀ a b, ∃ r ∈ lightsActive f p, 1 / 2 ≤ F r a b :=
    fun a b => hbad _ (lights_board_matches q j k hj hk a b)
  have hhor : ∀ r ∈ lightsActive f p, ∀ b,
      1 / 2 ≤ F r false b → 1 / 2 ≤ F r true b → False := by
    intro r hr b hl hr'
    apply hrow j k hjk hfree b r hr
    intro a
    cases a
    · exact hl
    · exact hr'
  have hver : ∀ r ∈ lightsActive f p, ∀ a,
      1 / 2 ≤ F r a false → 1 / 2 ≤ F r a true → False := by
    intro r hr a hl hr'
    have hf : lightsFree q = {k, j} := by rw [hfree, Finset.pair_comm]
    apply hrow k j (Ne.symm hjk) hf a r hr
    intro b
    rw [← lights_board_swap q j k hjk a b]
    cases b
    · exact hl
    · exact hr'
  have hdiag : ∀ r, F r false false + F r true true =
      F r false true + F r true false := by
    intro r
    dsimp only [F, B]
    rw [lights_board_value (g r) q j k hjk hfree false false,
      lights_board_value (g r) q j k hjk hfree true true,
      lights_board_value (g r) q j k hjk hfree false true,
      lights_board_value (g r) q j k hjk hfree true false]
    ring
  obtain ⟨a, ha, h₀₀⟩ := hb false false
  obtain ⟨b, hb', h₁₀⟩ := hb true false
  obtain ⟨c, hc, h₀₁⟩ := hb false true
  obtain ⟨e, he, h₁₁⟩ := hb true true
  have hab : a ≠ b := by
    intro h
    subst b
    exact hhor a ha false h₀₀ h₁₀
  have hac : a ≠ c := by
    intro h
    subst c
    exact hver a ha false h₀₀ h₀₁
  have hbc : b ≠ c := by
    intro h
    subst c
    have hl : F b false false < 1 / 2 :=
      lt_of_not_ge fun hn => hhor b hb' false hn h₁₀
    have hr : F b true true < 1 / 2 :=
      lt_of_not_ge fun hn => hhor b hb' true h₀₁ hn
    linarith [hdiag b]
  rcases lights_three_rows (lights_active_card f p) ha hb' hc hab hac hbc e he with
    h | h | h
  · subst e
    have hl : F a false true < 1 / 2 :=
      lt_of_not_ge fun hn => hver a ha false h₀₀ hn
    have hr : F a true false < 1 / 2 :=
      lt_of_not_ge fun hn => hhor a ha false h₀₀ hn
    linarith [hdiag a]
  · subst e
    exact hver b hb' true h₁₀ h₁₁
  · subst e
    exact hhor c hc true h₀₁ h₁₁

private theorem lights_pair_cover {d : ℕ}
    (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (v w : ℝ) (hw0 : 0 ≤ w) (hwv : w ≤ v)
    (hv2 : v < 2)
    (havg : ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      β * (1 - β) * v + β * w / 4 ≤ 1 / 2 ∧
        β * (1 - β) * w + β * v / 4 ≤ 1 / 2)
    (hmax : ∀ j : Fin d, colTwoLargest (fun i j => slabCoeff f i j) j ≤ v)
    (hsecond : ∃ j₀ : Fin d, ∀ j : Fin d, j ≠ j₀ →
      colTwoLargest (fun i j => slabCoeff f i j) j ≤ w) :
    lightsCover f (fun _ => 1 / 2) Finset.univ := by
  classical
  intro p hp hAct
  obtain ⟨q, hq, hpq, hzero, hc, hext, _⟩ := lights_prepare f p hp hAct
  by_contra hn
  have hfail : ∀ b, lightsMatches q b →
      (∀ r ∈ lightsActive f p, lightsRequest f (fun _ => 1 / 2) Finset.univ b r) →
      False := by
    intro b hb hr
    exact hn ⟨b, lights_matches_refines hpq hb, hr⟩
  have hbad : ∀ b, lightsMatches q b →
      ∃ r ∈ lightsActive f p, 1 / 2 ≤ reflectedHeight f r.1 r.2 (cornerVec b) := by
    intro b hb
    by_contra h
    apply hfail b hb
    apply lights_strict_corner f (fun _ => 1 / 2) Finset.univ p b (hext b hb)
    intro r hr
    exact lt_of_not_ge fun hle => h ⟨r, hr, hle⟩
  have hc₃ := lights_active_card f p
  have hc' : (lightsFree q).card ≤ 2 := by omega
  interval_cases hcard : (lightsFree q).card
  · have hempty := Finset.card_eq_zero.mp hcard
    let b : Fin d → Bool := fun i => decide (q i = 1)
    have hb : lightsMatches q b := by
      intro i
      constructor <;> intro h <;> simp [b, h]
    have he : cornerVec b = q := by
      funext i
      exact lights_corner_refines hb i (by simp [hempty])
    obtain ⟨r, hr, hle⟩ := hbad b hb
    rw [he] at hle
    linarith [hzero r hr]
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
    exact lights_pair_edge f p q hq j hj v hv2 (hmax j) hzero hbad
  · obtain ⟨j, k, hjk, hfree⟩ := Finset.card_eq_two.mp hcard
    exact lights_pair_square f p q hq j k hjk hfree hzero hext
      v w hw0 hwv hv2 havg hmax hsecond hbad hfail

/-- **Theorem 1.18 (`\label{X:pairs}`, §20):** For a normalized three-slab cube body, if `v ≥ w ≥ 0`
bound the largest and all remaining column sums of the two largest moduli of `(a_{ij})` and
`v + w / 4 ≤ √(2v)` (in particular if every pair sum is at most `32/25`), then one direction per
open coordinate orthant illuminates `K` and `I(K) ≤ 2^d`. -/
theorem theorem_1_18_proof {d : ℕ} (f : Fin 3 → (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hNorm : IsNormalizedSlabCube f)
    (v w : ℝ) (hw0 : 0 ≤ w) (hwv : w ≤ v) (hvw : v + w / 4 ≤ Real.sqrt (2 * v))
    (hmax : ∀ j : Fin d, colTwoLargest (fun i j => slabCoeff f i j) j ≤ v)
    (hsecond : ∃ j₀ : Fin d, ∀ j : Fin d, j ≠ j₀ →
      colTwoLargest (fun i j => slabCoeff f i j) j ≤ w) :
    (∃ dir : (Fin d → Bool) → (Fin d → ℝ),
      (∀ b, IsStrictlyInwardAtCorner b (dir b)) ∧
      Illuminates (slabCubeBody f) (Set.range dir)) ∧
    illuminationNumber (slabCubeBody f) ≤ 2 ^ d := by
  obtain ⟨_, hv2, heq, _⟩ := lights_pair_parameters v w hw0 hwv hvw
  rcases hv2.lt_or_eq with hv | hv
  · apply lights_conclusion f
    have hBudget : lightsBudget f (fun _ => 1 / 2) :=
      lights_constant_budget f 2 (by norm_num) (by norm_num)
    exact lights_of_cover f hNorm (fun _ => 1 / 2)
      (fun _ => by norm_num) (fun _ => le_rfl) hBudget Finset.univ
      (lights_pair_cover f hNorm v w hw0 hwv hv
        (fun β hb0 hb1 => lights_pair_average v w β hw0 hwv hvw hb0 hb1)
        hmax hsecond)
  · have hw : w = 0 := heq hv
    obtain ⟨j₀, hj₀⟩ := hsecond
    have hzero : ∀ j : Fin d, j ≠ j₀ → ∀ i : Fin 3, slabCoeff f i j = 0 := by
      intro j hj i
      have h := hj₀ j hj
      rw [hw] at h
      exact lights_pair_zero_col (fun i j => slabCoeff f i j) j h i
    have hK := lights_single_coordinate_body f hNorm j₀ hzero
    rw [hK]
    exact ⟨lights_cube_directions d, (illuminationNumber_unitCube d).le⟩

end SlabsIllumination
