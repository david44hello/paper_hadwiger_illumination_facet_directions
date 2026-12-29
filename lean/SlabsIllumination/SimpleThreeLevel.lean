-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.TwoHeights
public import SlabsIllumination.HyperplaneSection

/-!
# Section 4 (Part 2): Local and Global Simplicity Splitting (Theorem 1.4)

Proves both parts of Theorem 1.4 (`\label{simple}`):
- `theorem_1_4_local_proof`: a paired three-level `d`-polytope (`d ≥ 1`) with a simple vertex
  whose edge neighbors are all simple splits affinely into a product of unit segments and
  admissible Theorem 1.3 hyperplane sections; hence `I(K) ≤ 2^d` with equality iff parallelotope.
- `theorem_1_4_global_proof`: if every vertex is simple, the section factors can be taken in
  the uniform form `∑ x_i = k + θ` (`m ≥ 3`, `1 ≤ k ≤ m - 2`, `0 < θ < 1`).
-/

@[expose] public section

namespace SlabsIllumination

/-! ## Part 1: Pure Combinatorics for Uniform Simple Sections -/

section UniformCombinatorics

private def boolWeight {m : ℕ} (w : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i => w i = true)).card

private lemma cubeCornerWeight_update_true {m : ℕ} (a : Fin m → ℝ) (u : Fin m → Bool)
    {i : Fin m} (hi : u i = false) :
    cubeCornerWeight a (Function.update u i true) = cubeCornerWeight a u + a i := by
  unfold cubeCornerWeight
  have h1 : ∀ j : Fin m,
      a j * (if Function.update u i true j then (1 : ℝ) else 0) =
        a j * (if u j then 1 else 0) + (if j = i then a i else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Function.update, hji]
  simp_rw [h1, Finset.sum_add_distrib]
  simp

private lemma cubeCornerWeight_update_false {m : ℕ} (a : Fin m → ℝ) (u : Fin m → Bool)
    {i : Fin m} (hi : u i = true) :
    cubeCornerWeight a (Function.update u i false) = cubeCornerWeight a u - a i := by
  have hback : Function.update (Function.update u i false) i true = u := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Function.update, hji]
  have h := cubeCornerWeight_update_true a (Function.update u i false) (i := i) (by simp)
  rw [hback] at h
  linarith

private lemma boolWeight_update_true {m : ℕ} (u : Fin m → Bool) {i : Fin m} (hi : u i = false) :
    boolWeight (Function.update u i true) = boolWeight u + 1 := by
  unfold boolWeight
  have hset : Finset.univ.filter (fun j => Function.update u i true j = true) =
      insert i (Finset.univ.filter (fun j => u j = true)) := by
    ext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update, hji]
  rw [hset, Finset.card_insert_of_notMem]
  simp [hi]

private lemma boolWeight_update_false {m : ℕ} (u : Fin m → Bool) {i : Fin m} (hi : u i = true) :
    boolWeight (Function.update u i false) + 1 = boolWeight u := by
  have hback : Function.update (Function.update u i false) i true = u := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Function.update, hji]
  have h := boolWeight_update_true (Function.update u i false) (i := i) (by simp)
  rw [hback] at h
  exact h.symm

private lemma boolWeight_of_finset {m : ℕ} (S : Finset (Fin m)) :
    boolWeight (fun i => decide (i ∈ S)) = S.card := by
  unfold boolWeight
  have h : Finset.univ.filter (fun i : Fin m => decide (i ∈ S) = true) = S := by
    ext i; simp
  rw [h]

private lemma cubeCornerWeight_of_finset {m : ℕ} (a : Fin m → ℝ) (S : Finset (Fin m)) :
    cubeCornerWeight a (fun i => decide (i ∈ S)) = ∑ i ∈ S, a i := by
  unfold cubeCornerWeight
  have h1 : ∀ i : Fin m,
      a i * (if decide (i ∈ S) = true then (1 : ℝ) else 0) = if i ∈ S then a i else 0 := by
    intro i; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [h1]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Pure combinatorial core of global simplicity (§4 of `slabs.tex`):
if a single-hyperplane section `∑ a_i x_i = c` (`m ≥ 3`, `a_i > 0`) attains both endpoints on
every coordinate, has no binary corners on the hyperplane, and all crossing edges along any
fixed coordinate `i` start at the same corner weight, then all weights `a_i` are equal and
the section has the uniform form `∑ x_i = k + θ` with `1 ≤ k ≤ m - 2`, `0 < θ < 1`. -/
theorem uniform_of_threeLevel_simple_section
    {m : ℕ} (hm : 3 ≤ m) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (c : ℝ)
    (hEnd : AttainsEndpoints (hyperplaneSection a c))
    (hNoBin : ∀ v : Fin m → Bool, cubeCornerWeight a v ≠ c)
    (hConstCross : ∀ (i : Fin m) (u₁ u₂ : Fin m → Bool),
      IsCrossingEdge a c u₁ (Function.update u₁ i true) →
      IsCrossingEdge a c u₂ (Function.update u₂ i true) →
      cubeCornerWeight a u₁ = cubeCornerWeight a u₂) :
    IsUniformSimpleSection (hyperplaneSection a c) := by
  classical
  -- Step 1: 0 < c < ∑ a_i from endpoint attainment.
  have h0_lt_c : cubeCornerWeight a (fun _ => false) < c := by
    have h0 : cubeCornerWeight a (fun _ => false) = 0 := by simp [cubeCornerWeight]
    rw [h0]
    let i0 : Fin m := ⟨0, by omega⟩
    obtain ⟨x, hx, hxi⟩ := (hEnd i0).2
    have hsum : ∑ i, a i * x i = c := hx.2
    have hterm : a i0 * x i0 ≤ ∑ i, a i * x i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (ha i)) (hx.1 i).1) (Finset.mem_univ i0)
    rw [hxi, mul_one, hsum] at hterm
    linarith [ha i0]
  have hc_lt_all : c < cubeCornerWeight a (fun _ => true) := by
    let i0 : Fin m := ⟨0, by omega⟩
    obtain ⟨x, hx, hxi⟩ := (hEnd i0).1
    have hsum : ∑ i, a i * x i = c := hx.2
    have hle : ∀ i : Fin m, a i * x i ≤ (if i = i0 then 0 else a i) := by
      intro i
      by_cases hi : i = i0
      · subst hi; simp [hxi]
      · simp only [hi, ↓reduceIte]
        nlinarith [ha i, (hx.1 i).2]
    have h1 : c ≤ ∑ i : Fin m, (if i = i0 then (0 : ℝ) else a i) := by
      rw [← hsum]
      exact Finset.sum_le_sum fun i _ => hle i
    have h2 : (∑ i : Fin m, if i = i0 then (0 : ℝ) else a i) + a i0 =
        cubeCornerWeight a (fun _ => true) := by
      unfold cubeCornerWeight
      have hpt : ∀ i : Fin m,
          (if i = i0 then (0 : ℝ) else a i) + (if i = i0 then a i0 else 0) = a i * 1 := by
        intro i; by_cases hi : i = i0 <;> simp [hi]
      have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt i
      rw [Finset.sum_add_distrib] at this
      simpa using this
    linarith [ha i0]
  -- Step 2: Find an initial crossing edge (u₀, update u₀ i₀ true) along the prefix chain.
  let pref : ℕ → (Fin m → Bool) := fun n j => decide (j.val < n)
  have hpref0 : cubeCornerWeight a (pref 0) < c := by
    have : pref 0 = fun _ => false := by ext j; simp [pref]
    rwa [this]
  have hprefm : c < cubeCornerWeight a (pref m) := by
    have : pref m = fun _ => true := by ext j; simp [pref, j.isLt]
    rwa [this]
  have hex_cross : ∃ (u₀ : Fin m → Bool) (i₀ : Fin m),
      IsCrossingEdge a c u₀ (Function.update u₀ i₀ true) := by
    have hex_n : ∃ n, n ≤ m ∧ c < cubeCornerWeight a (pref n) := ⟨m, le_rfl, hprefm⟩
    let n₀ := Nat.find hex_n
    have hn₀_spec : n₀ ≤ m ∧ c < cubeCornerWeight a (pref n₀) := Nat.find_spec hex_n
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have : n₀ = 0 := by omega
      rw [this] at hn₀_spec
      linarith [hpref0]
    have hprev_le : ¬ (c < cubeCornerWeight a (pref (n₀ - 1))) := by
      intro hlt
      exact Nat.find_min hex_n (by omega : n₀ - 1 < n₀) ⟨by omega, hlt⟩
    have hprev_lt : cubeCornerWeight a (pref (n₀ - 1)) < c :=
      lt_of_le_of_ne (not_lt.mp hprev_le) (hNoBin (pref (n₀ - 1)))
    let i₀ : Fin m := ⟨n₀ - 1, by omega⟩
    have hi₀_f : pref (n₀ - 1) i₀ = false := by simp [pref, i₀]
    have hupd : Function.update (pref (n₀ - 1)) i₀ true = pref n₀ := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [pref, i₀]; omega
      · have hjne : j.val ≠ n₀ - 1 := fun h => hj (Fin.ext h)
        simp only [Function.update, hj, ↓reduceDIte, pref]
        by_cases hlt : j.val < n₀ - 1
        · have : j.val < n₀ := by omega
          simp [hlt, this]
        · have : ¬ (j.val < n₀) := by omega
          simp [hlt, this]
    refine ⟨pref (n₀ - 1), i₀, ⟨i₀, hi₀_f, rfl⟩, hprev_lt, ?_⟩
    rw [hupd]
    exact hn₀_spec.2
  obtain ⟨u₀, i₀, hcross₀⟩ := hex_cross
  let k := boolWeight u₀
  -- Helper: IsGood u means u is low and has at least one crossing edge upward.
  let IsGood : (Fin m → Bool) → Prop := fun u =>
    cubeCornerWeight a u < c ∧ ∃ i : Fin m, u i = false ∧
      c < cubeCornerWeight a (Function.update u i true)
  have hu₀_good : IsGood u₀ := by
    rcases hcross₀ with ⟨⟨i, hi, hupd⟩, hlt, hgt⟩
    have hi_eq : i = i₀ := by
      by_contra hne
      have h1 : Function.update u₀ i true i = true := by simp
      have h2 : Function.update u₀ i₀ true i = u₀ i := Function.update_of_ne hne _ _
      rw [hupd] at h2
      rw [h1, hi] at h2
      exact Bool.false_ne_true h2.symm
    subst hi_eq
    exact ⟨hlt, i, hi, hgt⟩
  -- Every single extension of a good word is high.
  have hgood_all_high : ∀ u, IsGood u → ∀ j : Fin m, u j = false →
      c < cubeCornerWeight a (Function.update u j true) := by
    intro u ⟨hu_low, i, hi_f, hui_high⟩ j hj_f
    by_cases hji : j = i
    · subst hji; exact hui_high
    · by_contra hnot
      have huj_low : cubeCornerWeight a (Function.update u j true) < c :=
        lt_of_le_of_ne (not_lt.mp hnot) (hNoBin _)
      have hcomm : Function.update (Function.update u j true) i true =
          Function.update (Function.update u i true) j true :=
        Function.update_comm hji _ _ _
      have huji_high : c < cubeCornerWeight a (Function.update (Function.update u j true) i true) := by
        rw [hcomm, cubeCornerWeight_update_true a (Function.update u i true)
          (by simp [Function.update, hji, hj_f])]
        linarith [ha j]
      have hc1 : IsCrossingEdge a c u (Function.update u i true) :=
        ⟨⟨i, hi_f, rfl⟩, hu_low, hui_high⟩
      have hc2 : IsCrossingEdge a c (Function.update u j true)
          (Function.update (Function.update u j true) i true) :=
        ⟨⟨i, by simp [Function.update, Ne.symm hji, hi_f], rfl⟩, huj_low, huji_high⟩
      have heq := hConstCross i u (Function.update u j true) hc1 hc2
      rw [cubeCornerWeight_update_true a u hj_f] at heq
      linarith [ha j]
  -- Exchange preserves IsGood.
  have hgood_exchange : ∀ u, IsGood u → ∀ j ℓ : Fin m, u j = true → u ℓ = false →
      IsGood (Function.update (Function.update u j false) ℓ true) := by
    intro u hu j ℓ hj_t hℓ_f
    have hjℓ : j ≠ ℓ := by intro h; subst h; rw [hj_t] at hℓ_f; exact Bool.noConfusion hℓ_f
    let ubase := Function.update u j false
    let u' := Function.update ubase ℓ true
    have hcomm : Function.update u' j true = Function.update u ℓ true := by
      ext t
      by_cases htℓ : t = ℓ
      · subst htℓ; simp [u', ubase, Function.update, hjℓ.symm]
      · by_cases htj : t = j
        · subst htj; simp [u', ubase, Function.update, hjℓ, hj_t]
        · simp [u', ubase, Function.update, htℓ, htj]
    have hu'j_high : c < cubeCornerWeight a (Function.update u' j true) := by
      rw [hcomm]
      exact hgood_all_high u hu ℓ hℓ_f
    have hu'_low : cubeCornerWeight a u' < c := by
      by_contra hnot
      have hu'_high : c < cubeCornerWeight a u' :=
        lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hNoBin u'))
      have hubase_low : cubeCornerWeight a ubase < c := by
        rw [cubeCornerWeight_update_false a u hj_t]
        linarith [hu.1, ha j]
      have hubase_ℓ : ubase ℓ = false := by simp [ubase, Function.update, hjℓ.symm, hℓ_f]
      have hc1 : IsCrossingEdge a c ubase (Function.update ubase ℓ true) :=
        ⟨⟨ℓ, hubase_ℓ, rfl⟩, hubase_low, hu'_high⟩
      have hc2 : IsCrossingEdge a c u (Function.update u ℓ true) :=
        ⟨⟨ℓ, hℓ_f, rfl⟩, hu.1, hgood_all_high u hu ℓ hℓ_f⟩
      have heq := hConstCross ℓ ubase u hc1 hc2
      rw [cubeCornerWeight_update_false a u hj_t] at heq
      linarith [ha j]
    exact ⟨hu'_low, j, by simp [u', ubase, Function.update, hjℓ], hu'j_high⟩
  -- Every word of weight k is Good (by induction on Hamming diff count).
  have hall_k_good : ∀ (d : ℕ) (u w : Fin m → Bool),
      IsGood u → boolWeight w = boolWeight u →
      (Finset.univ.filter (fun i => u i = true ∧ w i = false)).card ≤ d →
      IsGood w := by
    intro d
    induction d with
    | zero =>
      intro u w hu hwt hdiff
      have hsub : Finset.univ.filter (fun i => u i = true) ⊆
          Finset.univ.filter (fun i => w i = true) := by
        intro i hi
        have hui : u i = true := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        by_contra hwi
        have hwi_f : w i = false := Bool.eq_false_iff.mpr hwi
        have hmem : i ∈ Finset.univ.filter (fun t => u t = true ∧ w t = false) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui, hwi_f⟩
        have hpos : 0 < (Finset.univ.filter (fun t => u t = true ∧ w t = false)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have heqset : Finset.univ.filter (fun i => u i = true) =
          Finset.univ.filter (fun i => w i = true) :=
        Finset.eq_of_subset_of_card_le hsub (by unfold boolWeight at hwt; omega)
      have huw : u = w := by
        ext i
        have hi : i ∈ Finset.univ.filter (fun t => u t = true) ↔
            i ∈ Finset.univ.filter (fun t => w t = true) := by rw [heqset]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        cases h1 : u i <;> cases h2 : w i <;> simp_all
      rwa [← huw]
    | succ d ih =>
      intro u w hu hwt hdiff
      by_cases h0 : (Finset.univ.filter (fun i => u i = true ∧ w i = false)).card = 0
      · exact ih u w hu hwt (by omega)
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
        have ⟨hj_u, hj_w⟩ := (Finset.mem_filter.mp hj).2
        -- There must also exist ℓ with u ℓ = false and w ℓ = true (since equal boolWeight).
        have hex_ℓ : ∃ ℓ : Fin m, u ℓ = false ∧ w ℓ = true := by
          by_contra hall
          push Not at hall
          have hsub : Finset.univ.filter (fun i => w i = true) ⊆
              (Finset.univ.filter (fun i => u i = true)).erase j := by
            intro i hi
            have hwi : w i = true := (Finset.mem_filter.mp hi).2
            have hij : i ≠ j := by intro h; subst h; rw [hwi] at hj_w; exact Bool.noConfusion hj_w
            have hui : u i = true := by
              cases h : u i
              · exact absurd hwi (hall i h)
              · rfl
            exact Finset.mem_erase.mpr ⟨hij, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_u⟩)] at hcard
          unfold boolWeight at hwt
          have hpos : 0 < (Finset.univ.filter (fun i => u i = true)).card :=
            Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_u⟩⟩
          omega
        obtain ⟨ℓ, hℓ_u, hℓ_w⟩ := hex_ℓ
        have hjℓ : j ≠ ℓ := by intro h; subst h; rw [hj_u] at hℓ_u; exact Bool.noConfusion hℓ_u
        let u₁ := Function.update (Function.update u j false) ℓ true
        have hu₁_good : IsGood u₁ := hgood_exchange u hu j ℓ hj_u hℓ_u
        have hu₁_wt : boolWeight u₁ = boolWeight u := by
          have h1 := boolWeight_update_false u hj_u
          have h2 := boolWeight_update_true (Function.update u j false)
            (i := ℓ) (by simp [Function.update, hjℓ.symm, hℓ_u])
          dsimp only [u₁]; omega
        have hdiff₁ : Finset.univ.filter (fun i => u₁ i = true ∧ w i = false) =
            (Finset.univ.filter (fun i => u i = true ∧ w i = false)).erase j := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [u₁, Function.update, hjℓ]
          · by_cases hiℓ : i = ℓ
            · subst hiℓ; simp [u₁, Function.update, hℓ_w]
            · simp [u₁, Function.update, hij, hiℓ]
        have hcard₁ : (Finset.univ.filter (fun i => u₁ i = true ∧ w i = false)).card ≤ d := by
          rw [hdiff₁, Finset.card_erase_of_mem hj]
          omega
        exact ih u₁ w hu₁_good (by rw [hwt, hu₁_wt]) hcard₁
  have hk_low : ∀ w : Fin m → Bool, boolWeight w = k → cubeCornerWeight a w < c :=
    fun w hw => (hall_k_good m u₀ w hu₀_good hw (by
      exact le_trans (Finset.card_le_univ _) (by simp))).1
  have hk_succ_high : ∀ w : Fin m → Bool, boolWeight w = k + 1 → c < cubeCornerWeight a w := by
    intro w hw
    have hpos : 0 < (Finset.univ.filter (fun i => w i = true)).card := by
      unfold boolWeight at hw; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hj_t : w j = true := (Finset.mem_filter.mp hj).2
    let w' := Function.update w j false
    have hw'_wt : boolWeight w' = k := by
      have := boolWeight_update_false w hj_t; dsimp only [w']; omega
    have hw'_good : IsGood w' :=
      hall_k_good m u₀ w' hu₀_good hw'_wt (le_trans (Finset.card_le_univ _) (by simp))
    have hback : Function.update w' j true = w := by
      ext i; by_cases hij : i = j
      · subst hij; simp [w', hj_t]
      · simp [w', Function.update, hij]
    rw [← hback]
    exact hgood_all_high w' hw'_good j (by simp [w'])
  -- Step 3: 1 ≤ k ≤ m - 2.
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let e0 : Fin m → Bool := fun i => decide (i = i0)
    have he0_wt : boolWeight e0 = 1 := by
      have := boolWeight_of_finset ({i0} : Finset (Fin m))
      simpa [e0] using this
    have he0_high : c < cubeCornerWeight a e0 := hk_succ_high e0 (by omega)
    have he0_val : cubeCornerWeight a e0 = a i0 := by
      have := cubeCornerWeight_of_finset a ({i0} : Finset (Fin m))
      simpa [e0] using this
    obtain ⟨x, hx, hxi⟩ := (hEnd i0).2
    have hterm : a i0 * x i0 ≤ ∑ i, a i * x i :=
      Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (ha i)) (hx.1 i).1) (Finset.mem_univ i0)
    rw [hxi, mul_one, hx.2] at hterm
    linarith
  have hk2 : k ≤ m - 2 := by
    have hk_le : k ≤ m - 1 := by
      rcases hu₀_good with ⟨_, i, hi_f, _⟩
      have hsub : Finset.univ.filter (fun j => u₀ j = true) ⊆ Finset.univ.erase i := by
        intro j hj
        have hjt : u₀ j = true := (Finset.mem_filter.mp hj).2
        exact Finset.mem_erase.mpr ⟨fun h => by subst h; rw [hjt] at hi_f; exact Bool.noConfusion hi_f,
          Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    by_contra hnot
    have hk_eq : k = m - 1 := by omega
    let i0 : Fin m := ⟨0, by omega⟩
    let w0 : Fin m → Bool := fun i => decide (i ∈ Finset.univ.erase i0)
    have hw0_wt : boolWeight w0 = k := by
      rw [boolWeight_of_finset, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, hk_eq]
    have hw0_low : cubeCornerWeight a w0 < c := hk_low w0 hw0_wt
    rw [cubeCornerWeight_of_finset] at hw0_low
    obtain ⟨x, hx, hxi⟩ := (hEnd i0).1
    have hle : ∑ i : Fin m, a i * x i ≤ ∑ i ∈ Finset.univ.erase i0, a i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hxi, mul_zero, zero_add]
      exact Finset.sum_le_sum fun i _ => by nlinarith [ha i, (hx.1 i).2]
    rw [hx.2] at hle
    linarith
  -- Step 4: All weights a_i are equal.
  have ha_eq : ∀ p q : Fin m, a p = a q := by
    intro p q
    by_cases hpq : p = q
    · rw [hpq]
    · -- Pick a third coordinate r ∉ {p, q}.
      have hcard_pq : (Finset.univ \ ({p, q} : Finset (Fin m))).card ≥ 1 := by
        have h1 : ({p, q} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
        have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {p, q}
        rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h2
        omega
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({p, q} : Finset (Fin m))).card)
      have hrp : r ≠ p := fun h => (Finset.mem_sdiff.mp hr).2 (by simp [h])
      have hrq : r ≠ q := fun h => (Finset.mem_sdiff.mp hr).2 (by simp [h])
      let rest : Finset (Fin m) := Finset.univ \ {p, q, r}
      have hrest_card : rest.card = m - 3 := by
        have h3 : ({p, q, r} : Finset (Fin m)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hpq, hrp.symm]),
            Finset.card_insert_of_notMem (by simp [hrq.symm]), Finset.card_singleton]
        have h2 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin m)) {p, q, r}
        rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, h3] at h2
        dsimp only [rest]; omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := rest) (n := k - 1) (by omega)
      have hpT : p ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (by simp)
      have hqT : q ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (by simp)
      have hrT : r ∉ T := fun h => (Finset.mem_sdiff.mp (hTsub h)).2 (by simp)
      let u₁ : Fin m → Bool := fun i => decide (i ∈ insert p T)
      let u₂ : Fin m → Bool := fun i => decide (i ∈ insert q T)
      have hu₁_wt : boolWeight u₁ = k := by
        rw [boolWeight_of_finset, Finset.card_insert_of_notMem hpT, hTcard]; omega
      have hu₂_wt : boolWeight u₂ = k := by
        rw [boolWeight_of_finset, Finset.card_insert_of_notMem hqT, hTcard]; omega
      have hu₁_r : u₁ r = false := by simp [u₁, hrp, hrT]
      have hu₂_r : u₂ r = false := by simp [u₂, hrq, hrT]
      have hc1 : IsCrossingEdge a c u₁ (Function.update u₁ r true) :=
        ⟨⟨r, hu₁_r, rfl⟩, hk_low u₁ hu₁_wt,
          hk_succ_high _ (by rw [boolWeight_update_true u₁ hu₁_r, hu₁_wt])⟩
      have hc2 : IsCrossingEdge a c u₂ (Function.update u₂ r true) :=
        ⟨⟨r, hu₂_r, rfl⟩, hk_low u₂ hu₂_wt,
          hk_succ_high _ (by rw [boolWeight_update_true u₂ hu₂_r, hu₂_wt])⟩
      have heq := hConstCross r u₁ u₂ hc1 hc2
      rw [cubeCornerWeight_of_finset, cubeCornerWeight_of_finset,
        Finset.sum_insert hpT, Finset.sum_insert hqT] at heq
      linarith
  -- Step 5: Rescale to ∑ x_i = k + θ.
  let i0 : Fin m := ⟨0, by omega⟩
  let α : ℝ := a i0
  have hα_pos : 0 < α := ha i0
  have ha_const : ∀ i : Fin m, a i = α := fun i => ha_eq i i0
  let θ : ℝ := c / α - (k : ℝ)
  have hθ0 : 0 < θ := by
    have hu₀_val : cubeCornerWeight a u₀ = (k : ℝ) * α := by
      unfold cubeCornerWeight
      have h1 : ∀ i : Fin m, a i * (if u₀ i = true then (1 : ℝ) else 0) =
          if u₀ i = true then α else 0 := by
        intro i; rw [ha_const i]; cases u₀ i <;> simp
      simp_rw [h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rfl
    have hlt : (k : ℝ) * α < c := by rw [← hu₀_val]; exact hu₀_good.1
    dsimp only [θ]
    rw [sub_pos, lt_div_iff₀ hα_pos]
    exact hlt
  have hθ1 : θ < 1 := by
    rcases hu₀_good with ⟨_, i, hi_f, hui_high⟩
    have hui_val : cubeCornerWeight a (Function.update u₀ i true) = ((k : ℝ) + 1) * α := by
      rw [cubeCornerWeight_update_true a u₀ hi_f, ha_const i]
      have hu₀_val : cubeCornerWeight a u₀ = (k : ℝ) * α := by
        unfold cubeCornerWeight
        have h1 : ∀ j : Fin m, a j * (if u₀ j = true then (1 : ℝ) else 0) =
            if u₀ j = true then α else 0 := by
          intro j; rw [ha_const j]; cases u₀ j <;> simp
        simp_rw [h1]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
      rw [hu₀_val]; ring
    have hgt : c < ((k : ℝ) + 1) * α := by rw [← hui_val]; exact hui_high
    dsimp only [θ]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hα_pos]
    linarith
  refine ⟨hm, k, θ, hk1, hk2, hθ0, hθ1, ?_⟩
  ext x
  simp only [hyperplaneSection, Set.mem_setOf_eq, one_mul]
  constructor
  · rintro ⟨hx, hsum⟩
    refine ⟨hx, ?_⟩
    have hsum' : α * (∑ i : Fin m, x i) = c := by
      rw [Finset.mul_sum]
      simpa [ha_const] using hsum
    have hdiv : ∑ i : Fin m, x i = c / α := (eq_div_iff (ne_of_gt hα_pos)).mpr (by linarith)
    dsimp only [θ]
    linarith
  · rintro ⟨hx, hsum⟩
    refine ⟨hx, ?_⟩
    have h1 : ∑ i : Fin m, a i * x i = α * ∑ i : Fin m, x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [ha_const i]
    rw [h1, hsum]
    dsimp only [θ]
    field_simp [ne_of_gt hα_pos]
    ring

end UniformCombinatorics

/-! ## Part 2: Paired Direction Heights, Affine Pullback, and Local Splitting -/

section GeometricHelpers

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Every facet `F` with direction `W` is either `{x ∈ K | h x = 0}` or `{x ∈ K | h x = 1}`
for any direction height `h` associated with `W`. -/
private lemma facet_eq_zero_or_one_of_directionHeight {K S : Set E} (hS : IsFacet K S)
    {h : E →ᵃ[ℝ] ℝ} (hh : IsDirectionHeight K (vectorSpan ℝ S) h) :
    S = {x ∈ K | h x = 0} ∨ S = {x ∈ K | h x = 1} := by
  rcases hS.2.2.2.1 with ⟨φ, hφ_nn, hS_eq⟩
  obtain ⟨x₀, hx₀S⟩ := hS.2.1
  have hx₀K : x₀ ∈ K := hS.1 hx₀S
  have hφx₀ : φ x₀ = 0 := (hS_eq ▸ hx₀S).2
  have hφ_ne : ∃ v ∈ vectorSpan ℝ K, φ.linear v ≠ 0 := by
    have hex : ∃ y ∈ K, y ∉ S := by
      by_contra hall; push Not at hall
      exact hS.2.2.1 (Set.Subset.antisymm hS.1 hall)
    obtain ⟨y, hyK, hyS⟩ := hex
    refine ⟨y - x₀, vsub_mem_vectorSpan ℝ hyK hx₀K, ?_⟩
    have h1 := φ.map_vadd x₀ (y - x₀)
    simp only [vadd_eq_add, sub_add_cancel] at h1
    intro h0
    rw [h0, zero_add, hφx₀] at h1
    exact hyS (hS_eq ▸ ⟨hyK, h1⟩)
  have hφW : ∀ v ∈ vectorSpan ℝ S, φ.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on (c := 0) (fun x hx => (hS_eq ▸ hx).2)
  obtain ⟨c, hc⟩ := hh.2 S hS rfl
  have hhW : ∀ v ∈ vectorSpan ℝ S, h.linear v = 0 :=
    affineMap_linear_eq_zero_of_const_on hc
  obtain ⟨α, hα⟩ := linear_eq_smul_of_codim_one (vectorSpan_mono ℝ hS.1) hS.2.2.2.2 hφW hhW hφ_ne
  have hα_ne : α ≠ 0 := by
    intro hα0
    have hconst : ∀ y ∈ K, h y = c := by
      intro y hyK
      have hv : y - x₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hyK hx₀K
      have h1 := h.map_vadd x₀ (y - x₀)
      simp only [vadd_eq_add, sub_add_cancel] at h1
      rw [h1, hα _ hv, hα0, zero_mul, zero_add, hc x₀ hx₀S]
    have h0 : (0 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨zero_le_one, le_rfl⟩
    rcases h0 with ⟨y₀, hy₀, hhy₀⟩
    rcases h1 with ⟨y₁, hy₁, hhy₁⟩
    linarith [hconst y₀ hy₀, hconst y₁ hy₁]
  have hrel : ∀ y ∈ K, h y - c = α * φ y := by
    intro y hyK
    have hv : y - x₀ ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hyK hx₀K
    have h1 := h.map_vadd x₀ (y - x₀)
    have h2 := φ.map_vadd x₀ (y - x₀)
    simp only [vadd_eq_add, sub_add_cancel] at h1 h2
    rw [h1, hc x₀ hx₀S, add_sub_cancel_right, hα _ hv, h2, hφx₀, add_zero]
  rcases lt_or_gt_of_ne hα_ne with hαneg | hαpos
  · right
    have hc1 : c = 1 := by
      have h1 : (1 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨zero_le_one, le_rfl⟩
      rcases h1 with ⟨y₁, hy₁K, hhy₁⟩
      have hle : h y₁ ≤ c := by nlinarith [hrel y₁ hy₁K, hφ_nn y₁ hy₁K]
      have hge : c ≤ 1 := by
        have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := hh.1 ▸ ⟨x₀, hx₀K, hc x₀ hx₀S⟩
        exact hc_mem.2
      linarith
    ext y
    rw [hS_eq]
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun hyK => ?_
    have hr := hrel y hyK
    rw [hc1] at hr
    constructor
    · intro h0; rw [h0, mul_zero] at hr; linarith
    · intro h1; rw [h1, sub_self] at hr
      exact (mul_eq_zero.mp hr.symm).resolve_left (ne_of_lt hαneg)
  · left
    have hc0 : c = 0 := by
      have h0 : (0 : ℝ) ∈ h '' K := hh.1.symm ▸ ⟨le_rfl, zero_le_one⟩
      rcases h0 with ⟨y₀, hy₀K, hhy₀⟩
      have hge : c ≤ h y₀ := by nlinarith [hrel y₀ hy₀K, hφ_nn y₀ hy₀K]
      have hle : 0 ≤ c := by
        have hc_mem : c ∈ Set.Icc (0 : ℝ) 1 := hh.1 ▸ ⟨x₀, hx₀K, hc x₀ hx₀S⟩
        exact hc_mem.1
      linarith
    ext y
    rw [hS_eq]
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun hyK => ?_
    have hr := hrel y hyK
    rw [hc0, sub_zero] at hr
    constructor
    · intro h0; rw [h0, mul_zero] at hr; exact hr
    · intro h1; rw [h1] at hr
      exact (mul_eq_zero.mp hr.symm).resolve_left (ne_of_gt hαpos)

/-- If every facet has a parallel mate, then for every facet direction `W` and direction height
`h` of `W`, BOTH `{x ∈ K | h x = 0}` and `{x ∈ K | h x = 1}` are facets of `K` with direction `W`. -/
private lemma exists_both_facets_of_hasParallelMates {K : Set E}
    (hMates : HasParallelMates K) {W : Submodule ℝ E} (hW : W ∈ facetDirections K)
    {h : E →ᵃ[ℝ] ℝ} (hh : IsDirectionHeight K W h) :
    (IsFacet K {x ∈ K | h x = 0} ∧ vectorSpan ℝ {x ∈ K | h x = 0} = W) ∧
    (IsFacet K {x ∈ K | h x = 1} ∧ vectorSpan ℝ {x ∈ K | h x = 1} = W) := by
  rcases hW with ⟨F₁, hF₁, rfl⟩
  obtain ⟨F₂, hF₂, hne, hdir₂⟩ := hMates F₁ hF₁
  have h1 := facet_eq_zero_or_one_of_directionHeight hF₁ hh
  have h2 := facet_eq_zero_or_one_of_directionHeight hF₂ (hdir₂.symm ▸ hh)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h2.trans h1.symm) hne
  · exact ⟨⟨h1 ▸ hF₁, h1 ▸ rfl⟩, ⟨h2 ▸ hF₂, h2 ▸ hdir₂⟩⟩
  · exact ⟨⟨h2 ▸ hF₂, h2 ▸ hdir₂⟩, ⟨h1 ▸ hF₁, h1 ▸ rfl⟩⟩
  · exact absurd (h2.trans h1.symm) hne

/-- Replacing a direction height `h` by `1 - h` preserves `IsDirectionHeight`. -/
private def oneSubAffine (h : E →ᵃ[ℝ] ℝ) : E →ᵃ[ℝ] ℝ where
  toFun x := 1 - h x
  linear := -h.linear
  map_vadd' x v := by
    have := h.map_vadd x v
    simp only [vadd_eq_add, LinearMap.neg_apply] at this ⊢
    linarith

private lemma directionHeight_oneSub {K : Set E} {W : Submodule ℝ E} {h : E →ᵃ[ℝ] ℝ}
    (hh : IsDirectionHeight K W h) : IsDirectionHeight K W (oneSubAffine h) := by
  refine ⟨?_, fun S hS hdir => ?_⟩
  · ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : h x ∈ Set.Icc (0 : ℝ) 1 := hh.1 ▸ ⟨x, hx, rfl⟩
      simp only [oneSubAffine, AffineMap.coe_mk, Set.mem_Icc]
      constructor <;> linarith [hx'.1, hx'.2]
    · rintro ⟨ht0, ht1⟩
      have h1t : 1 - t ∈ h '' K := hh.1.symm ▸ ⟨by linarith, by linarith⟩
      rcases h1t with ⟨x, hx, hxt⟩
      exact ⟨x, hx, by simp [oneSubAffine, hxt]⟩
  · obtain ⟨c, hc⟩ := hh.2 S hS hdir
    exact ⟨1 - c, fun x hx => by simp [oneSubAffine, hc x hx]⟩

private lemma affineMap_convex_comb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E →ᵃ[ℝ] F) (x y : E) {a b : ℝ}
    (hab : a + b = 1) : g (a • x + b • y) = a • g x + b • g y := by
  have ha : a = 1 - b := by linarith
  subst ha
  simpa [AffineMap.lineMap_apply_module] using AffineMap.apply_lineMap g x y b

/-- An affine map with image `[0, 1]` on a polytope attains `0` and `1` at vertices. -/
private lemma exists_vertex_attaining_zero_and_one {K : Set E} (hPoly : IsPolytope K)
    {g : E →ᵃ[ℝ] ℝ} (hg : g '' K = Set.Icc (0 : ℝ) 1) :
    (∃ v, IsVertex K v ∧ g v = 0) ∧ (∃ v, IsVertex K v ∧ g v = 1) := by
  classical
  have hKeq : K = convexHull ℝ (Set.extremePoints ℝ K) := hPoly.eq_convexHull_extremePoints
  have hVfin : (Set.extremePoints ℝ K).Finite := by
    rcases hPoly with ⟨S, rfl⟩
    exact S.finite_toSet.subset extremePoints_convexHull_subset
  have hKne : K.Nonempty := by
    have : (0 : ℝ) ∈ g '' K := hg.symm ▸ ⟨le_rfl, zero_le_one⟩
    rcases this with ⟨x, hx, _⟩
    exact ⟨x, hx⟩
  have hVne : (Set.extremePoints ℝ K).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hKeq, hemp, convexHull_empty] at hKne
    exact Set.not_nonempty_empty hKne
  have hVfin_ne : hVfin.toFinset.Nonempty := by
    obtain ⟨v, hv⟩ := hVne
    exact ⟨v, hVfin.mem_toFinset.mpr hv⟩
  constructor
  · obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image hVfin.toFinset (fun x => g x) hVfin_ne
    have hv : v ∈ Set.extremePoints ℝ K := hVfin.mem_toFinset.mp hv_mem
    have hgv_ge : 0 ≤ g v := by
      have hmem : g v ∈ Set.Icc (0 : ℝ) 1 := hg ▸ ⟨v, hv.1, rfl⟩
      exact hmem.1
    have hgv_le : g v ≤ 0 := by
      have hsub : K ⊆ {x | g v ≤ g x} := by
        rw [hKeq]
        refine convexHull_min (fun w hw => hv_min w (hVfin.mem_toFinset.mpr hw)) ?_
        intro x hx y hy a b ha hb hab
        show g v ≤ g (a • x + b • y)
        have hx' : g v ≤ g x := hx
        have hy' : g v ≤ g y := hy
        have hlin : g (a • x + b • y) = a * g x + b * g y :=
          affineMap_convex_comb g x y hab
        rw [hlin]
        nlinarith [hx', hy']
      have h0 : (0 : ℝ) ∈ g '' K := hg.symm ▸ ⟨le_rfl, zero_le_one⟩
      rcases h0 with ⟨x, hx, hgx⟩
      have hsubx : g v ≤ g x := hsub hx
      linarith
    exact ⟨v, hv, le_antisymm hgv_le hgv_ge⟩
  · obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image hVfin.toFinset (fun x => g x) hVfin_ne
    have hv : v ∈ Set.extremePoints ℝ K := hVfin.mem_toFinset.mp hv_mem
    have hgv_le : g v ≤ 1 := by
      have hmem : g v ∈ Set.Icc (0 : ℝ) 1 := hg ▸ ⟨v, hv.1, rfl⟩
      exact hmem.2
    have hgv_ge : 1 ≤ g v := by
      have hsub : K ⊆ {x | g x ≤ g v} := by
        rw [hKeq]
        refine convexHull_min (fun w hw => hv_max w (hVfin.mem_toFinset.mpr hw)) ?_
        intro x hx y hy a b ha hb hab
        show g (a • x + b • y) ≤ g v
        have hx' : g x ≤ g v := hx
        have hy' : g y ≤ g v := hy
        have hlin : g (a • x + b • y) = a * g x + b * g y :=
          affineMap_convex_comb g x y hab
        rw [hlin]
        nlinarith [hx', hy']
      have h1 : (1 : ℝ) ∈ g '' K := hg.symm ▸ ⟨zero_le_one, le_rfl⟩
      rcases h1 with ⟨x, hx, hgx⟩
      have hsubx : g x ≤ g v := hsub hx
      linarith
    exact ⟨v, hv, le_antisymm hgv_le hgv_ge⟩

/-- On a three-level polytope, if `h '' K = [0, 1]` defines a facet `{x ∈ K | h x = 0}`,
then `h` takes at most one strictly intermediate value on vertices of `K`. -/
private lemma threeLevel_unique_intermediate {K : Set E} (hPoly : IsPolytope K)
    (hThree : IsThreeLevel K) {h : E →ᵃ[ℝ] ℝ} (hh : h '' K = Set.Icc (0 : ℝ) 1)
    (hF : IsFacet K {x ∈ K | h x = 0}) {v₁ v₂ : E}
    (hv₁ : IsVertex K v₁) (hv₂ : IsVertex K v₂)
    (h1 : 0 < h v₁ ∧ h v₁ < 1) (h2 : 0 < h v₂ ∧ h v₂ < 1) :
    h v₁ = h v₂ := by
  have hnn : ∀ x ∈ K, 0 ≤ h x := fun x hx => by
    have hmem : h x ∈ Set.Icc (0 : ℝ) 1 := hh ▸ ⟨x, hx, rfl⟩
    exact hmem.1
  have hcard3 : (h '' {v | IsVertex K v}).ncard ≤ 3 := hThree _ hF h hnn rfl
  have hVfin : {v | IsVertex K v}.Finite := by
    rcases hPoly with ⟨S, rfl⟩
    exact S.finite_toSet.subset extremePoints_convexHull_subset
  have himg_fin : (h '' {v | IsVertex K v}).Finite := hVfin.image h
  obtain ⟨⟨w₀, hw₀, hgw₀⟩, ⟨w₁, hw₁, hgw₁⟩⟩ := exists_vertex_attaining_zero_and_one hPoly hh
  by_contra hne
  have hsub : ({(0 : ℝ), 1, h v₁, h v₂} : Set ℝ) ⊆ h '' {v | IsVertex K v} := by
    intro t ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact ⟨w₀, hw₀, hgw₀⟩
    · exact ⟨w₁, hw₁, hgw₁⟩
    · exact ⟨v₁, hv₁, rfl⟩
    · exact ⟨v₂, hv₂, rfl⟩
  have h4 : ({(0 : ℝ), 1, h v₁, h v₂} : Set ℝ).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by simp [ne_of_lt h1.1, ne_of_lt h2.1]),
      Set.ncard_insert_of_notMem (by simp [ne_of_gt h1.2, ne_of_gt h2.2]),
      Set.ncard_pair hne]
  have hle := Set.ncard_le_ncard hsub himg_fin
  omega

/-- Mutual affine inverses `Φ : E →ᵃ[ℝ] F` and `Ψ : F →ᵃ[ℝ] E` between `affineSpan ℝ K` and `F`
preserve vertices, facets, edges, edge-neighbors, simplicity, three-levelness, and parallel mates. -/
private lemma pullback_isVertex {K : Set E} {Ψ : F →ᵃ[ℝ] E} (hΨ_inj : Function.Injective Ψ)
    (hΨ_range : K ⊆ Set.range Ψ) {y : F} :
    IsVertex (Ψ ⁻¹' K) y ↔ IsVertex K (Ψ y) := by
  constructor
  · intro hy
    refine ⟨hy.1, ?_⟩
    intro x₁ hx₁ x₂ hx₂ hmem
    obtain ⟨y₁, rfl⟩ := hΨ_range hx₁
    obtain ⟨y₂, rfl⟩ := hΨ_range hx₂
    have hopen : y ∈ openSegment ℝ y₁ y₂ := by
      rcases hmem with ⟨a, b, ha, hb, hab, heq⟩
      refine ⟨a, b, ha, hb, hab, hΨ_inj ?_⟩
      have hline : Ψ (a • y₁ + b • y₂) = a • Ψ y₁ + b • Ψ y₂ :=
        affineMap_convex_comb Ψ y₁ y₂ hab
      rw [hline, heq]
    exact congrArg Ψ (hy.2 hx₁ hx₂ hopen)
  · intro hy
    refine ⟨hy.1, ?_⟩
    intro y₁ hy₁ y₂ hy₂ hmem
    have hopen : Ψ y ∈ openSegment ℝ (Ψ y₁) (Ψ y₂) := by
      rcases hmem with ⟨a, b, ha, hb, hab, heq⟩
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hline : Ψ (a • y₁ + b • y₂) = a • Ψ y₁ + b • Ψ y₂ :=
        affineMap_convex_comb Ψ y₁ y₂ hab
      rw [← hline, heq]
    exact hΨ_inj (hy.2 hy₁ hy₂ hopen)

private lemma pullback_isFacet {K : Set E} {Φ : E →ᵃ[ℝ] F} {Ψ : F →ᵃ[ℝ] E}
    (hΨ_inj : Function.Injective Ψ) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΨΦ : ∀ z ∈ affineSpan ℝ K, Ψ (Φ z) = z)
    (hΨ_K : Ψ '' (Ψ ⁻¹' K) = K) {S : Set F} :
    IsFacet (Ψ ⁻¹' K) S ↔ IsFacet K (Ψ '' S) := by
  have hPdim : affineDim (Ψ ⁻¹' K) = affineDim K := by
    have := affineDim_image_of_injOn Ψ hΨ_inj.injOn (K := Ψ ⁻¹' K)
    rw [hΨ_K] at this; exact this.symm
  constructor
  · rintro ⟨hsub, hne, hneP, ⟨φ₀, hφ₀_nn, hS_eq⟩, hdim⟩
    refine ⟨?_, hne.image Ψ, ?_, ⟨φ₀.comp Φ, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hsub hy
    · intro hEq
      apply hneP
      ext y
      refine ⟨fun hy => hsub hy, fun hy => ?_⟩
      have hmem : Ψ y ∈ Ψ '' S := hEq.symm ▸ hy
      rcases hmem with ⟨y', hy', heq⟩
      exact hΨ_inj heq ▸ hy'
    · intro z hz
      have hmem : Φ z ∈ Ψ ⁻¹' K := by
        show Ψ (Φ z) ∈ K
        rw [hΨΦ z (subset_affineSpan ℝ K hz)]; exact hz
      exact hφ₀_nn (Φ z) hmem
    · ext z
      simp only [Set.mem_image, Set.mem_setOf_eq, AffineMap.coe_comp, Function.comp_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' := hS_eq ▸ hy
        exact ⟨hy'.1, by rw [hΦΨ]; exact hy'.2⟩
      · rintro ⟨hzK, hφ0⟩
        refine ⟨Φ z, ?_, hΨΦ z (subset_affineSpan ℝ K hzK)⟩
        rw [hS_eq]
        exact ⟨by show Ψ (Φ z) ∈ K; rw [hΨΦ z (subset_affineSpan ℝ K hzK)]; exact hzK, hφ0⟩
    · rw [affineDim_image_of_injOn Ψ hΨ_inj.injOn, hdim, hPdim]
  · rintro ⟨hsub, hne, hneK, ⟨φ, hφ_nn, hS_eq⟩, hdim⟩
    refine ⟨?_, ?_, ?_, ⟨φ.comp Ψ, ?_, ?_⟩, ?_⟩
    · intro y hy; exact hsub ⟨y, hy, rfl⟩
    · rcases hne with ⟨z, y, hy, rfl⟩; exact ⟨y, hy⟩
    · intro hEq; apply hneK; rw [hEq, hΨ_K]
    · intro y hy; exact hφ_nn (Ψ y) hy
    · ext y
      simp only [Set.mem_setOf_eq, AffineMap.coe_comp, Function.comp_apply]
      constructor
      · intro hy
        have hmem : Ψ y ∈ {z ∈ K | φ z = 0} := hS_eq ▸ ⟨y, hy, rfl⟩
        exact ⟨hmem.1, hmem.2⟩
      · rintro ⟨hyK, hφ0⟩
        have hmem : Ψ y ∈ Ψ '' S := hS_eq.symm ▸ ⟨hyK, hφ0⟩
        rcases hmem with ⟨y', hy', heq⟩
        exact hΨ_inj heq ▸ hy'
    · rw [← affineDim_image_of_injOn Ψ hΨ_inj.injOn (K := S), hdim, hPdim]

private lemma pullback_isEdge {K : Set E} {Φ : E →ᵃ[ℝ] F} {Ψ : F →ᵃ[ℝ] E}
    (hΨ_inj : Function.Injective Ψ) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΨΦ : ∀ z ∈ affineSpan ℝ K, Ψ (Φ z) = z)
    {L : Set F} :
    IsEdge (Ψ ⁻¹' K) L ↔ IsEdge K (Ψ '' L) := by
  constructor
  · rintro ⟨hsub, hne, ⟨φ₀, hφ₀_nn, hL_eq⟩, hdim⟩
    refine ⟨?_, hne.image Ψ, ⟨φ₀.comp Φ, ?_, ?_⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩; exact hsub hy
    · intro z hz
      exact hφ₀_nn (Φ z) (by show Ψ (Φ z) ∈ K; rw [hΨΦ z (subset_affineSpan ℝ K hz)]; exact hz)
    · ext z
      simp only [Set.mem_image, Set.mem_setOf_eq, AffineMap.coe_comp, Function.comp_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' := hL_eq ▸ hy
        exact ⟨hy'.1, by rw [hΦΨ]; exact hy'.2⟩
      · rintro ⟨hzK, hφ0⟩
        refine ⟨Φ z, ?_, hΨΦ z (subset_affineSpan ℝ K hzK)⟩
        rw [hL_eq]
        exact ⟨by show Ψ (Φ z) ∈ K; rw [hΨΦ z (subset_affineSpan ℝ K hzK)]; exact hzK, hφ0⟩
    · rw [affineDim_image_of_injOn Ψ hΨ_inj.injOn, hdim]
  · rintro ⟨hsub, hne, ⟨φ, hφ_nn, hL_eq⟩, hdim⟩
    refine ⟨?_, ?_, ⟨φ.comp Ψ, ?_, ?_⟩, ?_⟩
    · intro y hy; exact hsub ⟨y, hy, rfl⟩
    · rcases hne with ⟨z, y, hy, rfl⟩; exact ⟨y, hy⟩
    · intro y hy; exact hφ_nn (Ψ y) hy
    · ext y
      simp only [Set.mem_setOf_eq, AffineMap.coe_comp, Function.comp_apply]
      constructor
      · intro hy
        have hmem : Ψ y ∈ {z ∈ K | φ z = 0} := hL_eq ▸ ⟨y, hy, rfl⟩
        exact ⟨hmem.1, hmem.2⟩
      · rintro ⟨hyK, hφ0⟩
        have hmem : Ψ y ∈ Ψ '' L := hL_eq.symm ▸ ⟨hyK, hφ0⟩
        rcases hmem with ⟨y', hy', heq⟩
        exact hΨ_inj heq ▸ hy'
    · rw [← affineDim_image_of_injOn Ψ hΨ_inj.injOn (K := L), hdim]

private lemma pullback_isSimpleVertex {K : Set E} {Φ : E →ᵃ[ℝ] F} {Ψ : F →ᵃ[ℝ] E}
    (hΨ_inj : Function.Injective Ψ) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΨΦ : ∀ z ∈ affineSpan ℝ K, Ψ (Φ z) = z)
    (hΨ_K : Ψ '' (Ψ ⁻¹' K) = K) (hΨ_range : K ⊆ Set.range Ψ) {y : F} :
    IsSimpleVertex (Ψ ⁻¹' K) y ↔ IsSimpleVertex K (Ψ y) := by
  have hPdim : affineDim (Ψ ⁻¹' K) = affineDim K := by
    have := affineDim_image_of_injOn Ψ hΨ_inj.injOn (K := Ψ ⁻¹' K)
    rw [hΨ_K] at this; exact this.symm
  have hcard : {S | IsFacet (Ψ ⁻¹' K) S ∧ y ∈ S}.ncard =
      {S | IsFacet K S ∧ Ψ y ∈ S}.ncard := by
    have himg : (fun S : Set F => Ψ '' S) '' {S | IsFacet (Ψ ⁻¹' K) S ∧ y ∈ S} =
        {S | IsFacet K S ∧ Ψ y ∈ S} := by
      ext T
      constructor
      · rintro ⟨S, ⟨hS, hyS⟩, rfl⟩
        exact ⟨(pullback_isFacet hΨ_inj hΦΨ hΨΦ hΨ_K).mp hS, ⟨y, hyS, rfl⟩⟩
      · rintro ⟨hT, hyT⟩
        have hTsub : Ψ '' (Ψ ⁻¹' T) = T := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hz
            obtain ⟨u, rfl⟩ := hΨ_range (hT.1 hz)
            exact ⟨u, hz, rfl⟩
        refine ⟨Ψ ⁻¹' T, ⟨(pullback_isFacet hΨ_inj hΦΨ hΨΦ hΨ_K).mpr (hTsub.symm ▸ hT), hyT⟩, hTsub⟩
    rw [← himg]
    exact (Set.ncard_image_of_injective _ (Set.image_injective.mpr hΨ_inj)).symm
  unfold IsSimpleVertex
  rw [pullback_isVertex hΨ_inj hΨ_range, hcard, hPdim]

private lemma pullback_isThreeLevel {K : Set E} {Φ : E →ᵃ[ℝ] F} {Ψ : F →ᵃ[ℝ] E}
    (hΨ_inj : Function.Injective Ψ) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΨΦ : ∀ z ∈ affineSpan ℝ K, Ψ (Φ z) = z)
    (hΨ_K : Ψ '' (Ψ ⁻¹' K) = K) (hΨ_range : K ⊆ Set.range Ψ)
    (hThree : IsThreeLevel K) : IsThreeLevel (Ψ ⁻¹' K) := by
  intro S hS φ₀ hφ₀_nn hS_eq
  have hFS : IsFacet K (Ψ '' S) := (pullback_isFacet hΨ_inj hΦΨ hΨΦ hΨ_K).mp hS
  have hnn : ∀ z ∈ K, 0 ≤ (φ₀.comp Φ) z := by
    intro z hz
    exact hφ₀_nn (Φ z) (by show Ψ (Φ z) ∈ K; rw [hΨΦ z (subset_affineSpan ℝ K hz)]; exact hz)
  have hFeq : Ψ '' S = {z ∈ K | (φ₀.comp Φ) z = 0} := by
    ext z
    simp only [Set.mem_image, Set.mem_setOf_eq, AffineMap.coe_comp, Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' := hS_eq ▸ hy
      exact ⟨hy'.1, by rw [hΦΨ]; exact hy'.2⟩
    · rintro ⟨hzK, hφ0⟩
      refine ⟨Φ z, ?_, hΨΦ z (subset_affineSpan ℝ K hzK)⟩
      rw [hS_eq]
      exact ⟨by show Ψ (Φ z) ∈ K; rw [hΨΦ z (subset_affineSpan ℝ K hzK)]; exact hzK, hφ0⟩
  have h3 := hThree (Ψ '' S) hFS (φ₀.comp Φ) hnn hFeq
  have himg : φ₀ '' {v | IsVertex (Ψ ⁻¹' K) v} = (φ₀.comp Φ) '' {v | IsVertex K v} := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Ψ y, (pullback_isVertex hΨ_inj hΨ_range).mp hy, ?_⟩
      simp [hΦΨ]
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨y, rfl⟩ := hΨ_range hz.1
      exact ⟨y, (pullback_isVertex hΨ_inj hΨ_range).mpr hz, by simp [hΦΨ]⟩
  rw [himg]
  exact h3

private lemma pullback_isPolytope {K : Set E} {Φ : E →ᵃ[ℝ] F} {Ψ : F →ᵃ[ℝ] E}
    (hΨ_inj : Function.Injective Ψ) (hΦΨ : ∀ y, Φ (Ψ y) = y)
    (hΨΦ : ∀ z ∈ affineSpan ℝ K, Ψ (Φ z) = z)
    (hPoly : IsPolytope K) : IsPolytope (Ψ ⁻¹' K) := by
  classical
  rcases hPoly with ⟨S, hK_eq⟩
  refine ⟨S.image Φ, ?_⟩
  have hS_sub : ∀ s ∈ S, s ∈ affineSpan ℝ K :=
    fun s hs => subset_affineSpan ℝ K (hK_eq ▸ subset_convexHull ℝ _ hs)
  have himg : Ψ '' convexHull ℝ ((S.image Φ : Finset F) : Set F) = K := by
    rw [AffineMap.image_convexHull, hK_eq]
    congr 1
    ext z
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
      rw [hΨΦ s (hS_sub s hs)]; exact hs
    · intro hz
      exact ⟨Φ z, ⟨z, hz, rfl⟩, hΨΦ z (hS_sub z hz)⟩
  ext y
  constructor
  · intro hy
    have hmem : Ψ y ∈ Ψ '' convexHull ℝ ((S.image Φ : Finset F) : Set F) := himg.symm ▸ hy
    rcases hmem with ⟨y', hy', heq⟩
    exact hΨ_inj heq ▸ hy'
  · intro hy
    show Ψ y ∈ K
    rw [← himg]
    exact ⟨y, hy, rfl⟩

/-- The master local-splitting coordinate structure for a paired three-level polytope `K` at a
simple vertex `v` whose edge neighbors are simple. -/
private structure LocalSplitCoords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) where
  q : ℕ
  Φ : E →ᵃ[ℝ] (Fin (affineDim K) → ℝ)
  Ψ : (Fin (affineDim K) → ℝ) →ᵃ[ℝ] E
  hΨ_inj : Function.Injective Ψ
  hΨ_range : Set.range Ψ = (affineSpan ℝ K : Set E)
  hΦΨ : ∀ y, Φ (Ψ y) = y
  hΨΦ : ∀ z ∈ affineSpan ℝ K, Ψ (Φ z) = z
  hΨ_K : Ψ '' (Ψ ⁻¹' K) = K
  hP_poly : IsPolytope (Ψ ⁻¹' K)
  hP_dim : affineDim (Ψ ⁻¹' K) = affineDim K
  hP_three : IsThreeLevel (Ψ ⁻¹' K)
  g : Fin q → (Fin (affineDim K) → ℝ) →ᵃ[ℝ] ℝ
  hP_eq : Ψ ⁻¹' K = {y | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ r, g r y ∈ Set.Icc (0 : ℝ) 1}
  hy_range : ∀ i, (fun y : Fin (affineDim K) → ℝ => y i) '' (Ψ ⁻¹' K) = Set.Icc (0 : ℝ) 1
  hg_range : ∀ r, g r '' (Ψ ⁻¹' K) = Set.Icc (0 : ℝ) 1
  hg_zero : ∀ r, 0 < g r 0 ∧ g r 0 < 1
  hFacet_coord0 : ∀ i, IsFacet (Ψ ⁻¹' K) {y ∈ Ψ ⁻¹' K | y i = 0}
  hFacet_coord1 : ∀ i, IsFacet (Ψ ⁻¹' K) {y ∈ Ψ ⁻¹' K | y i = 1}
  hFacet_extra0 : ∀ r, IsFacet (Ψ ⁻¹' K) {y ∈ Ψ ⁻¹' K | g r y = 0}
  hFacet_extra1 : ∀ r, IsFacet (Ψ ⁻¹' K) {y ∈ Ψ ⁻¹' K | g r y = 1}
  hDir_coord0 : ∀ i, vectorSpan ℝ {y ∈ Ψ ⁻¹' K | y i = 0} = LinearMap.ker (LinearMap.proj i)
  hDir_coord1 : ∀ i, vectorSpan ℝ {y ∈ Ψ ⁻¹' K | y i = 1} = LinearMap.ker (LinearMap.proj i)
  hDir_extra0 : ∀ r, vectorSpan ℝ {y ∈ Ψ ⁻¹' K | g r y = 0} = LinearMap.ker (g r).linear
  hDir_extra1 : ∀ r, vectorSpan ℝ {y ∈ Ψ ⁻¹' K | g r y = 1} = LinearMap.ker (g r).linear
  hDir_coord_ne_extra : ∀ i r, LinearMap.ker (LinearMap.proj i) ≠ LinearMap.ker (g r).linear
  hDir_extra_inj : Function.Injective (fun r => LinearMap.ker (g r).linear)
  hSupp_disj : ∀ i r₁ r₂, (g r₁).linear (Pi.single i 1) ≠ 0 →
    (g r₂).linear (Pi.single i 1) ≠ 0 → r₁ = r₂
  hSupp_card : ∀ r, 2 ≤ (Finset.univ.filter (fun i => (g r).linear (Pi.single i 1) ≠ 0)).card

private lemma ker_proj_injective {d : ℕ} :
    Function.Injective (fun i : Fin d => LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) := by
  intro i j hEq
  by_contra hne
  have hmem : (Pi.single i (1 : ℝ) : Fin d → ℝ) ∈
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) := by
    simp [LinearMap.mem_ker, Pi.single_eq_of_ne' hne]
  have hEq' : LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) =
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) := hEq
  rw [← hEq', LinearMap.mem_ker] at hmem
  simp at hmem

private lemma vectorSpan_facet_eq_ker {d : ℕ} {P : Set (Fin d → ℝ)}
    (hPdim : affineDim P = d) {φ : (Fin d → ℝ) →ᵃ[ℝ] ℝ}
    (hφ_ne : φ.linear ≠ 0) (hF : IsFacet P {y ∈ P | φ y = 0}) :
    vectorSpan ℝ {y ∈ P | φ y = 0} = LinearMap.ker φ.linear := by
  have hle : vectorSpan ℝ {y ∈ P | φ y = 0} ≤ LinearMap.ker φ.linear := by
    intro v hv
    exact affineMap_linear_eq_zero_of_const_on (c := 0) (fun _ (hx : _ ∈ {y ∈ P | φ y = 0}) => hx.2) v hv
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ.linear) + 1 = d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ.linear
    have hrange_pos : 0 < Module.finrank ℝ (LinearMap.range φ.linear) := by
      have hex : ∃ v, φ.linear v ≠ 0 := by
        by_contra h; push Not at h
        exact hφ_ne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hex
      haveI : Nontrivial (LinearMap.range φ.linear) :=
        ⟨⟨⟨φ.linear v, ⟨v, rfl⟩⟩, 0, fun h0 => hv (congrArg Subtype.val h0)⟩⟩
      exact Module.finrank_pos
    have hrange_le : Module.finrank ℝ (LinearMap.range φ.linear) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range φ.linear)
      simpa using this
    have hrange_eq : Module.finrank ℝ (LinearMap.range φ.linear) = 1 := by omega
    rw [hrange_eq, Module.finrank_fin_fun] at hrn
    omega
  have hFdim : Module.finrank ℝ (vectorSpan ℝ {y ∈ P | φ y = 0}) =
      Module.finrank ℝ (LinearMap.ker φ.linear) := by
    have := hF.2.2.2.2
    unfold affineDim at this hPdim
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hFdim

/-- Build `LocalSplitCoords K` from local simplicity at `v` and its edge neighbors. -/
private noncomputable def buildLocalSplitCoords
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (v : E) (hv : IsSimpleVertex K v) (hNeigh : ∀ u, IsEdgeNeighbor K v u → IsSimpleVertex K u) :
    LocalSplitCoords K := by
  classical
  let d := affineDim K
  have hWfin := finite_facetDirections hPoly
  have hFfin := finite_facets hPoly
  -- Choose a direction height for every facet direction W ∈ facetDirections K.
  have hex_h : ∀ W ∈ facetDirections K, ∃ h : E →ᵃ[ℝ] ℝ, IsDirectionHeight K W h :=
    fun W hW => exists_directionHeight hPoly hW
  -- Partition facetDirections K into those incident to v and those not incident to v.
  let incFacets : Set (Set E) := {F | IsFacet K F ∧ v ∈ F}
  have hinc_fin : incFacets.Finite := hFfin.subset fun F hF => hF.1
  have hinc_card : incFacets.ncard = d := hv.2
  -- Map each facet F ∈ incFacets to its direction vectorSpan ℝ F; this is injective!
  have hdir_injOn : Set.InjOn (fun F : Set E => vectorSpan ℝ F) incFacets := by
    intro F₁ hF₁ F₂ hF₂ hdir
    obtain ⟨h, hh⟩ := hex_h (vectorSpan ℝ F₁) ⟨F₁, hF₁.1, rfl⟩
    have hdir' : vectorSpan ℝ F₁ = vectorSpan ℝ F₂ := hdir
    have h1 := facet_eq_zero_or_one_of_directionHeight hF₁.1 hh
    have h2 := facet_eq_zero_or_one_of_directionHeight hF₂.1 (hdir' ▸ hh)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h1.trans h2.symm
    · have hv0 : h v = 0 := (h1 ▸ hF₁.2).2
      have hv1 : h v = 1 := (h2 ▸ hF₂.2).2
      linarith
    · have hv1 : h v = 1 := (h1 ▸ hF₁.2).2
      have hv0 : h v = 0 := (h2 ▸ hF₂.2).2
      linarith
    · exact h1.trans h2.symm
  let incDirs : Set (Submodule ℝ E) := (fun F => vectorSpan ℝ F) '' incFacets
  have hincDirs_sub : incDirs ⊆ facetDirections K := by
    rintro _ ⟨F, hF, rfl⟩; exact ⟨F, hF.1, rfl⟩
  have hincDirs_fin : incDirs.Finite := hinc_fin.image _
  have hincDirs_card : incDirs.ncard = d := by
    have hto : hincDirs_fin.toFinset = hinc_fin.toFinset.image (fun F => vectorSpan ℝ F) := by
      ext W
      simp only [Set.Finite.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨F, hF, rfl⟩; exact ⟨F, hF, rfl⟩
      · rintro ⟨F, hF, rfl⟩; exact ⟨F, hF, rfl⟩
    rw [Set.ncard_eq_toFinset_card _ hincDirs_fin, hto, Finset.card_image_of_injOn]
    · rw [← Set.ncard_eq_toFinset_card _ hinc_fin, hinc_card]
    · intro F₁ hF₁ F₂ hF₂ hEq
      exact hdir_injOn (hinc_fin.mem_toFinset.mp hF₁) (hinc_fin.mem_toFinset.mp hF₂) hEq
  let remDirs : Set (Submodule ℝ E) := facetDirections K \ incDirs
  have hremDirs_fin : remDirs.Finite := hWfin.subset Set.sdiff_subset
  let q := remDirs.ncard
  -- Enumerate incDirs as W_inc : Fin d → Submodule ℝ E and remDirs as W_rem : Fin q → Submodule ℝ E.
  let eInc : Fin d ≃ hincDirs_fin.toFinset :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card _ hincDirs_fin, hincDirs_card])
  let eRem : Fin q ≃ hremDirs_fin.toFinset :=
    Fintype.equivOfCardEq (by simp [q, Set.ncard_eq_toFinset_card _ hremDirs_fin])
  let Winc : Fin d → Submodule ℝ E := fun i => (eInc i).1
  let Wrem : Fin q → Submodule ℝ E := fun r => (eRem r).1
  have hWinc_mem : ∀ i, Winc i ∈ facetDirections K :=
    fun i => hincDirs_sub (hincDirs_fin.mem_toFinset.mp (eInc i).2)
  have hWrem_mem : ∀ r, Wrem r ∈ facetDirections K :=
    fun r => (hremDirs_fin.mem_toFinset.mp (eRem r).2).1
  have hWinc_inj : Function.Injective Winc := fun i j h => eInc.injective (Subtype.ext h)
  have hWrem_inj : Function.Injective Wrem := fun i j h => eRem.injective (Subtype.ext h)
  have hWdisj : ∀ i r, Winc i ≠ Wrem r := by
    intro i r hEq
    have h1 : Winc i ∈ incDirs := hincDirs_fin.mem_toFinset.mp (eInc i).2
    have h2 : Wrem r ∉ incDirs := (hremDirs_fin.mem_toFinset.mp (eRem r).2).2
    exact h2 (hEq ▸ h1)
  -- Choose oriented direction heights x_i (with x_i v = 0) and f_r (with 0 < f_r v < 1).
  have hex_x : ∀ i : Fin d, ∃ h : E →ᵃ[ℝ] ℝ, IsDirectionHeight K (Winc i) h ∧ h v = 0 := by
    intro i
    obtain ⟨h0, hh0⟩ := hex_h (Winc i) (hWinc_mem i)
    have hmem : Winc i ∈ incDirs := hincDirs_fin.mem_toFinset.mp (eInc i).2
    rcases hmem with ⟨F, ⟨hF, hvF⟩, hdir⟩
    rcases facet_eq_zero_or_one_of_directionHeight hF (hdir.symm ▸ hh0) with h0eq | h1eq
    · exact ⟨h0, hh0, (h0eq ▸ hvF).2⟩
    · refine ⟨oneSubAffine h0, directionHeight_oneSub hh0, ?_⟩
      simp [oneSubAffine, (h1eq ▸ hvF).2]
  choose x hx_dir hx_v using hex_x
  choose f hf_dir using fun r : Fin q => hex_h (Wrem r) (hWrem_mem r)
  have hf_v : ∀ r : Fin q, 0 < f r v ∧ f r v < 1 := by
    intro r
    have hvK : v ∈ K := hv.1.1
    have hIcc : f r v ∈ Set.Icc (0 : ℝ) 1 := (hf_dir r).1 ▸ ⟨v, hvK, rfl⟩
    have hboth := exists_both_facets_of_hasParallelMates hMates (hWrem_mem r) (hf_dir r)
    have hnot : Wrem r ∉ incDirs := (hremDirs_fin.mem_toFinset.mp (eRem r).2).2
    have hne0 : f r v ≠ 0 := by
      intro h0
      exact hnot ⟨{z ∈ K | f r z = 0}, ⟨hboth.1.1, hvK, h0⟩, hboth.1.2⟩
    have hne1 : f r v ≠ 1 := by
      intro h1
      exact hnot ⟨{z ∈ K | f r z = 1}, ⟨hboth.2.1, hvK, h1⟩, hboth.2.2⟩
    exact ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hne0), lt_of_le_of_ne hIcc.2 hne1⟩
  -- Combine all facet directions for polytope_eq_inter_directionHeights.
  let WAll : Fin (d + q) → Submodule ℝ E := Fin.append Winc Wrem
  let hAll : Fin (d + q) → (E →ᵃ[ℝ] ℝ) := Fin.append x f
  have hWAll_cover : facetDirections K ⊆ Set.range WAll := by
    intro W hW
    by_cases hinc : W ∈ incDirs
    · let i := eInc.symm ⟨W, hincDirs_fin.mem_toFinset.mpr hinc⟩
      refine ⟨Fin.castAdd q i, ?_⟩
      simp [WAll, Winc, i]
    · let r := eRem.symm ⟨W, hremDirs_fin.mem_toFinset.mpr ⟨hW, hinc⟩⟩
      refine ⟨Fin.natAdd d r, ?_⟩
      simp [WAll, Wrem, r]
  have hhAll_dir : ∀ j : Fin (d + q), IsDirectionHeight K (WAll j) (hAll j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun r => ?_) j
    · simpa [WAll, hAll] using hx_dir i
    · simpa [WAll, hAll] using hf_dir r
  have hK_Hrep : K = {z ∈ affineSpan ℝ K | (∀ i, x i z ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ r, f r z ∈ Set.Icc (0 : ℝ) 1} := by
    conv_lhs => rw [polytope_eq_inter_directionHeights hPoly hd WAll hWAll_cover hAll hhAll_dir]
    ext z
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hall
      exact ⟨fun i => by simpa [hAll] using hall (Fin.castAdd q i),
        fun r => by simpa [hAll] using hall (Fin.natAdd d r)⟩
    · rintro ⟨hxI, hfI⟩ j
      refine Fin.addCases (fun i => ?_) (fun r => ?_) j
      · simpa [hAll] using hxI i
      · simpa [hAll] using hfI r
  -- Define Φ : E →ᵃ[ℝ] (Fin d → ℝ) by Φ z i = x i z.
  let Φ : E →ᵃ[ℝ] (Fin d → ℝ) :=
    { toFun := fun z i => x i z
      linear := LinearMap.pi fun i => (x i).linear
      map_vadd' := fun z w => by
        ext i
        simpa [vadd_eq_add] using (x i).map_vadd z w }
  -- Show Φ.linear restricted to vectorSpan ℝ K is injective (since v is a vertex!).
  let L0 : vectorSpan ℝ K →ₗ[ℝ] (Fin d → ℝ) := Φ.linear.comp (Submodule.subtype _)
  have hL0_inj : Function.Injective L0 := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, hw⟩ h0
    by_contra hwne
    have hw_ne0 : w ≠ 0 := fun h => hwne (Subtype.ext h)
    have hxw : ∀ i, (x i).linear w = 0 := fun i => congrFun h0 i
    -- Choose ε > 0 small enough that f r (v ± ε • w) ∈ [0, 1] for all r.
    have hex_ε : ∃ ε : ℝ, 0 < ε ∧ ∀ r : Fin q,
        f r (v + ε • w) ∈ Set.Icc (0 : ℝ) 1 ∧ f r (v - ε • w) ∈ Set.Icc (0 : ℝ) 1 := by
      let δ_r : Fin q → ℝ := fun r =>
        min (f r v) (1 - f r v) / (|(f r).linear w| + 1)
      have hδ_pos : ∀ r : Fin q, 0 < δ_r r := fun r =>
        div_pos (lt_min (hf_v r).1 (sub_pos.mpr (hf_v r).2)) (by positivity)
      let ε : ℝ := if hq : (Finset.univ : Finset (Fin q)).Nonempty then
        (Finset.univ.inf' hq δ_r) / 2 else 1
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        split_ifs with hq
        · exact half_pos ((Finset.lt_inf'_iff hq).mpr fun r _ => hδ_pos r)
        · exact one_pos
      refine ⟨ε, hε_pos, fun r => ?_⟩
      have hq : (Finset.univ : Finset (Fin q)).Nonempty := ⟨r, Finset.mem_univ r⟩
      have hε_le : ε ≤ δ_r r := by
        dsimp only [ε]
        rw [dif_pos hq]
        have hinf : Finset.univ.inf' hq δ_r ≤ δ_r r := Finset.inf'_le δ_r (Finset.mem_univ r)
        linarith [hδ_pos r]
      have hstep : |ε * (f r).linear w| ≤ min (f r v) (1 - f r v) := by
        rw [abs_mul, abs_of_pos hε_pos]
        have h1 : ε * |(f r).linear w| ≤ δ_r r * (|(f r).linear w| + 1) := by
          have : |(f r).linear w| ≤ |(f r).linear w| + 1 := by linarith
          nlinarith [hε_pos, abs_nonneg ((f r).linear w)]
        have hden : (|(f r).linear w| + 1 : ℝ) ≠ 0 := by positivity
        dsimp only [δ_r] at h1
        rwa [div_mul_cancel₀ _ hden] at h1
      have hm1 : |ε * (f r).linear w| ≤ f r v := le_trans hstep (min_le_left _ _)
      have hm2 : |ε * (f r).linear w| ≤ 1 - f r v := le_trans hstep (min_le_right _ _)
      have hplus : f r (v + ε • w) = f r v + ε * (f r).linear w := by
        have := (f r).map_vadd v (ε • w)
        simp only [vadd_eq_add, map_smul, smul_eq_mul, add_comm (ε • w) v] at this
        linarith
      have hminus : f r (v - ε • w) = f r v - ε * (f r).linear w := by
        have := (f r).map_vadd v ((-ε) • w)
        rw [vadd_eq_add, neg_smul, add_comm, ← sub_eq_add_neg, map_neg, map_smul, smul_eq_mul,
          vadd_eq_add] at this
        linarith
      rw [abs_le] at hm1 hm2
      rw [hplus, hminus]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨ε, hε_pos, hε_f⟩ := hex_ε
    have hv_span : v ∈ affineSpan ℝ K := subset_affineSpan ℝ K hv.1.1
    have hplusK : v + ε • w ∈ K := by
      rw [hK_Hrep]
      refine ⟨add_mem_affineSpan_of_mem_vectorSpan hv_span ((vectorSpan ℝ K).smul_mem ε hw),
        fun i => ?_, fun r => (hε_f r).1⟩
      have := (x i).map_vadd v (ε • w)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, hxw i, mul_zero, zero_add, hx_v i,
        add_comm (ε • w) v] at this
      rw [this]; exact ⟨le_rfl, zero_le_one⟩
    have hminusK : v - ε • w ∈ K := by
      rw [hK_Hrep]
      have hsub_eq : v - ε • w = v + (-ε) • w := by rw [neg_smul, sub_eq_add_neg]
      refine ⟨hsub_eq ▸ add_mem_affineSpan_of_mem_vectorSpan hv_span ((vectorSpan ℝ K).smul_mem (-ε) hw),
        fun i => ?_, fun r => (hε_f r).2⟩
      have := (x i).map_vadd v ((-ε) • w)
      simp only [vadd_eq_add, map_smul, smul_eq_mul, hxw i, mul_zero, zero_add, hx_v i,
        add_comm ((-ε) • w) v] at this
      rw [hsub_eq, this]; exact ⟨le_rfl, zero_le_one⟩
    have hmid : v ∈ openSegment ℝ (v + ε • w) (v - ε • w) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      module
    have hEq := hv.1.2 hplusK hminusK hmid
    have hεw : ε • w = 0 := by
      have : v + ε • w - v = 0 := by rw [hEq, sub_self]
      simpa using this
    exact hw_ne0 ((smul_eq_zero.mp hεw).resolve_left (ne_of_gt hε_pos))
  -- Since finrank (vectorSpan ℝ K) = d = finrank (Fin d → ℝ), L0 is a linear equivalence!
  let Leq : vectorSpan ℝ K ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofBijective L0
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_fin_fun]; rfl) |>.mp hL0_inj |> fun hsurj => ⟨hL0_inj, hsurj⟩)
  let Ψ : (Fin d → ℝ) →ᵃ[ℝ] E :=
    { toFun := fun y => v + (Leq.symm y : E)
      linear := (Submodule.subtype _).comp Leq.symm.toLinearMap
      map_vadd' := fun y w => by
        simp only [vadd_eq_add, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
          LinearEquiv.coe_toLinearMap, map_add, Submodule.coe_add]
        abel }
  have hΨ_inj : Function.Injective Ψ := by
    intro y₁ y₂ hEq
    exact Leq.symm.injective (Subtype.ext (add_left_cancel hEq))
  have hΨ_range : Set.range Ψ = (affineSpan ℝ K : Set E) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ K hv.1.1) (Leq.symm y).2
    · intro hz
      refine ⟨Leq ⟨z - v, sub_mem_vectorSpan_of_mem_affineSpan hz (subset_affineSpan ℝ K hv.1.1)⟩, ?_⟩
      simp [Ψ]
  have hΦΨ : ∀ y : Fin d → ℝ, Φ (Ψ y) = y := by
    intro y
    have h1 := Φ.map_vadd v (Leq.symm y : E)
    have hΦv : Φ v = 0 := by ext i; exact hx_v i
    simp only [Ψ, AffineMap.coe_mk, vadd_eq_add, hΦv, add_zero, add_comm (Leq.symm y : E) v] at h1 ⊢
    rw [h1]
    have h2 : Φ.linear (Leq.symm y : E) = Leq (Leq.symm y) := rfl
    rw [h2, LinearEquiv.apply_symm_apply]
  have hΨΦ : ∀ z ∈ affineSpan ℝ K, Ψ (Φ z) = z := by
    intro z hz
    have hmem : z ∈ Set.range Ψ := hΨ_range.symm ▸ hz
    rcases hmem with ⟨y, rfl⟩
    rw [hΦΨ]
  have hΨ_K : Ψ '' (Ψ ⁻¹' K) = K := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz
      have hmem : z ∈ Set.range Ψ := hΨ_range.symm ▸ subset_affineSpan ℝ K hz
      rcases hmem with ⟨y, rfl⟩
      exact ⟨y, hz, rfl⟩
  have hK_sub_range : K ⊆ Set.range Ψ := by rw [hΨ_range]; exact subset_affineSpan ℝ K
  let P : Set (Fin d → ℝ) := Ψ ⁻¹' K
  have hP_poly : IsPolytope P := pullback_isPolytope hΨ_inj hΦΨ hΨΦ hPoly
  have hP_dim : affineDim P = d := by
    have := affineDim_image_of_injOn Ψ hΨ_inj.injOn (K := P)
    rw [hΨ_K] at this; exact this.symm
  have hP_three : IsThreeLevel P :=
    pullback_isThreeLevel hΨ_inj hΦΨ hΨΦ hΨ_K hK_sub_range hThree
  let g : Fin q → (Fin d → ℝ) →ᵃ[ℝ] ℝ := fun r => (f r).comp Ψ
  have hP_eq : P = {y | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ r, g r y ∈ Set.Icc (0 : ℝ) 1} := by
    ext y
    show Ψ y ∈ K ↔ _
    rw [hK_Hrep]
    have hspan : Ψ y ∈ affineSpan ℝ K := SetLike.mem_coe.mp (hΨ_range ▸ ⟨y, rfl⟩)
    have hxΨ : ∀ i, x i (Ψ y) = y i := fun i => congrFun (hΦΨ y) i
    simp [hspan, hxΨ, g]
  have hy_range : ∀ i, (fun y : Fin d → ℝ => y i) '' P = Set.Icc (0 : ℝ) 1 := by
    intro i
    rw [← (hx_dir i).1, ← hΨ_K]
    ext t
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Ψ y, ⟨y, hy, rfl⟩, congrFun (hΦΨ y) i⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, (congrFun (hΦΨ y) i).symm⟩
  have hg_range : ∀ r, g r '' P = Set.Icc (0 : ℝ) 1 := by
    intro r
    rw [← (hf_dir r).1, ← hΨ_K]
    ext t
    simp only [Set.mem_image, g, AffineMap.coe_comp, Function.comp_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨Ψ y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  have hg_zero : ∀ r, 0 < g r 0 ∧ g r 0 < 1 := by
    intro r
    have hΨ0 : Ψ 0 = v := by simp [Ψ]
    simpa [g, hΨ0] using hf_v r
  -- Transfer all 2(d + q) facets from K to P.
  have hFacet_coord0 : ∀ i, IsFacet P {y ∈ P | y i = 0} := by
    intro i
    have hboth := exists_both_facets_of_hasParallelMates hMates (hWinc_mem i) (hx_dir i)
    rw [pullback_isFacet hΨ_inj hΦΨ hΨΦ hΨ_K]
    have heq : Ψ '' {y ∈ P | y i = 0} = {z ∈ K | x i z = 0} := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyP, hyi⟩, rfl⟩
        have hxΨ : x i (Ψ y) = y i := congrFun (hΦΨ y) i
        exact ⟨hyP, by rw [hxΨ]; exact hyi⟩
      · rintro ⟨hzK, hxz⟩
        obtain ⟨y, rfl⟩ := hK_sub_range hzK
        have hxΨ : x i (Ψ y) = y i := congrFun (hΦΨ y) i
        exact ⟨y, ⟨hzK, by rw [← hxΨ]; exact hxz⟩, rfl⟩
    rw [heq]; exact hboth.1.1
  have hFacet_coord1 : ∀ i, IsFacet P {y ∈ P | y i = 1} := by
    intro i
    have hboth := exists_both_facets_of_hasParallelMates hMates (hWinc_mem i) (hx_dir i)
    rw [pullback_isFacet hΨ_inj hΦΨ hΨΦ hΨ_K]
    have heq : Ψ '' {y ∈ P | y i = 1} = {z ∈ K | x i z = 1} := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyP, hyi⟩, rfl⟩
        have hxΨ : x i (Ψ y) = y i := congrFun (hΦΨ y) i
        exact ⟨hyP, by rw [hxΨ]; exact hyi⟩
      · rintro ⟨hzK, hxz⟩
        obtain ⟨y, rfl⟩ := hK_sub_range hzK
        have hxΨ : x i (Ψ y) = y i := congrFun (hΦΨ y) i
        exact ⟨y, ⟨hzK, by rw [← hxΨ]; exact hxz⟩, rfl⟩
    rw [heq]; exact hboth.2.1
  have hFacet_extra0 : ∀ r, IsFacet P {y ∈ P | g r y = 0} := by
    intro r
    have hboth := exists_both_facets_of_hasParallelMates hMates (hWrem_mem r) (hf_dir r)
    rw [pullback_isFacet hΨ_inj hΦΨ hΨΦ hΨ_K]
    have heq : Ψ '' {y ∈ P | g r y = 0} = {z ∈ K | f r z = 0} := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyP, hyr⟩, rfl⟩; exact ⟨hyP, hyr⟩
      · rintro ⟨hzK, hfz⟩
        obtain ⟨y, rfl⟩ := hK_sub_range hzK
        exact ⟨y, ⟨hzK, hfz⟩, rfl⟩
    rw [heq]; exact hboth.1.1
  have hFacet_extra1 : ∀ r, IsFacet P {y ∈ P | g r y = 1} := by
    intro r
    have hboth := exists_both_facets_of_hasParallelMates hMates (hWrem_mem r) (hf_dir r)
    rw [pullback_isFacet hΨ_inj hΦΨ hΨΦ hΨ_K]
    have heq : Ψ '' {y ∈ P | g r y = 1} = {z ∈ K | f r z = 1} := by
      ext z
      constructor
      · rintro ⟨y, ⟨hyP, hyr⟩, rfl⟩; exact ⟨hyP, hyr⟩
      · rintro ⟨hzK, hfz⟩
        obtain ⟨y, rfl⟩ := hK_sub_range hzK
        exact ⟨y, ⟨hzK, hfz⟩, rfl⟩
    rw [heq]; exact hboth.2.1
  -- Linear parts of projections and g_r are nonzero.
  have hproj_ne : ∀ i : Fin d, (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) ≠ 0 := by
    intro i h0
    have := LinearMap.congr_fun h0 (Pi.single i (1 : ℝ))
    simp at this
  have hg_ne : ∀ r : Fin q, (g r).linear ≠ 0 := by
    intro r h0
    have h0mem : (0 : ℝ) ∈ g r '' P := (hg_range r).symm ▸ ⟨le_rfl, zero_le_one⟩
    have h1mem : (1 : ℝ) ∈ g r '' P := (hg_range r).symm ▸ ⟨zero_le_one, le_rfl⟩
    rcases h0mem with ⟨y₀, _, hy₀⟩
    rcases h1mem with ⟨y₁, _, hy₁⟩
    have hdiff := (g r).map_vadd y₀ (y₁ - y₀)
    simp only [vadd_eq_add, sub_add_cancel, h0, LinearMap.zero_apply, zero_add] at hdiff
    linarith
  have hDir_coord0 : ∀ i, vectorSpan ℝ {y ∈ P | y i = 0} = LinearMap.ker (LinearMap.proj i) :=
    fun i => vectorSpan_facet_eq_ker hP_dim
      (φ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).toAffineMap)
      (hproj_ne i) (hFacet_coord0 i)
  have hDir_coord1 : ∀ i, vectorSpan ℝ {y ∈ P | y i = 1} = LinearMap.ker (LinearMap.proj i) := by
    intro i
    have hsub_eq : {y ∈ P | y i = 1} = {y ∈ P | oneSubAffine (LinearMap.proj i).toAffineMap y = 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, oneSubAffine, AffineMap.coe_mk,
        LinearMap.coe_toAffineMap, LinearMap.proj_apply]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    have hlin_ne : (oneSubAffine (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).toAffineMap).linear ≠ 0 := by
      intro h0
      exact hproj_ne i (neg_eq_zero.mp h0)
    have hker := vectorSpan_facet_eq_ker hP_dim hlin_ne (hsub_eq ▸ hFacet_coord1 i)
    rw [← hsub_eq] at hker
    simpa [oneSubAffine, LinearMap.ker_neg] using hker
  have hDir_extra0 : ∀ r, vectorSpan ℝ {y ∈ P | g r y = 0} = LinearMap.ker (g r).linear :=
    fun r => vectorSpan_facet_eq_ker hP_dim (hg_ne r) (hFacet_extra0 r)
  have hDir_extra1 : ∀ r, vectorSpan ℝ {y ∈ P | g r y = 1} = LinearMap.ker (g r).linear := by
    intro r
    have hsub_eq : {y ∈ P | g r y = 1} = {y ∈ P | oneSubAffine (g r) y = 0} := by
      ext y
      simp only [Set.mem_ofPred_eq, oneSubAffine, AffineMap.coe_mk]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    have hlin_ne : (oneSubAffine (g r)).linear ≠ 0 := by
      intro h0; exact hg_ne r (neg_eq_zero.mp h0)
    have hker := vectorSpan_facet_eq_ker hP_dim hlin_ne (hsub_eq ▸ hFacet_extra1 r)
    rw [← hsub_eq] at hker
    simpa [oneSubAffine, LinearMap.ker_neg] using hker
  -- Compare kernels on P via Ψ.linear with Winc / Wrem on K!
  have hmap_coord : ∀ i, Submodule.map Ψ.linear (LinearMap.ker (LinearMap.proj i)) = Winc i := by
    intro i
    rw [← hDir_coord0 i, AffineMap.map_vectorSpan]
    have hboth := exists_both_facets_of_hasParallelMates hMates (hWinc_mem i) (hx_dir i)
    have heq : Ψ '' {y ∈ P | y i = 0} = {z ∈ K | x i z = 0} := by
      ext z; constructor
      · rintro ⟨y, ⟨hyP, hyi⟩, rfl⟩
        have hxΨ : x i (Ψ y) = y i := congrFun (hΦΨ y) i
        exact ⟨hyP, by rw [hxΨ]; exact hyi⟩
      · rintro ⟨hzK, hxz⟩; obtain ⟨y, rfl⟩ := hK_sub_range hzK
        have hxΨ : x i (Ψ y) = y i := congrFun (hΦΨ y) i
        exact ⟨y, ⟨hzK, by rw [← hxΨ]; exact hxz⟩, rfl⟩
    rw [heq]; exact hboth.1.2
  have hmap_extra : ∀ r, Submodule.map Ψ.linear (LinearMap.ker (g r).linear) = Wrem r := by
    intro r
    rw [← hDir_extra0 r, AffineMap.map_vectorSpan]
    have hboth := exists_both_facets_of_hasParallelMates hMates (hWrem_mem r) (hf_dir r)
    have heq : Ψ '' {y ∈ P | g r y = 0} = {z ∈ K | f r z = 0} := by
      ext z; constructor
      · rintro ⟨y, ⟨hyP, hyr⟩, rfl⟩; exact ⟨hyP, hyr⟩
      · rintro ⟨hzK, hfz⟩; obtain ⟨y, rfl⟩ := hK_sub_range hzK
        exact ⟨y, ⟨hzK, hfz⟩, rfl⟩
    rw [heq]; exact hboth.1.2
  have hDir_coord_ne_extra : ∀ i r, LinearMap.ker (LinearMap.proj i) ≠ LinearMap.ker (g r).linear := by
    intro i r hEq
    have := congrArg (Submodule.map Ψ.linear) hEq
    rw [hmap_coord i, hmap_extra r] at this
    exact hWdisj i r this
  have hDir_extra_inj : Function.Injective (fun r => LinearMap.ker (g r).linear) := by
    intro r₁ r₂ hEq
    have := congrArg (Submodule.map Ψ.linear) hEq
    rw [hmap_extra r₁, hmap_extra r₂] at this
    exact hWrem_inj this
  -- NOW: follow the edge along coordinate i from 0 to u_i, use simplicity of u_i for disjoint supports!
  have h0_memP : (0 : Fin d → ℝ) ∈ P := by
    rw [hP_eq]
    exact ⟨fun i => ⟨le_rfl, zero_le_one⟩, fun r => ⟨le_of_lt (hg_zero r).1, le_of_lt (hg_zero r).2⟩⟩
  have h0_vert : IsVertex P (0 : Fin d → ℝ) := by
    rw [pullback_isVertex hΨ_inj hK_sub_range]
    have hΨ0 : Ψ 0 = v := by simp [Ψ]
    rw [hΨ0]; exact hv.1
  have hSupp_disj : ∀ i r₁ r₂, (g r₁).linear (Pi.single i 1) ≠ 0 →
      (g r₂).linear (Pi.single i 1) ≠ 0 → r₁ = r₂ := by
    intro i r₁ r₂ hα1 hα2
    -- Construct the coordinate edge L_i = {y ∈ P | ∀ j ≠ i, y j = 0} and its other endpoint u_i = t_i • e_i.
    let e_i : Fin d → ℝ := Pi.single i 1
    let Tset : Set ℝ := {t : ℝ | t • e_i ∈ P}
    have h0T : (0 : ℝ) ∈ Tset := by simpa [Tset] using h0_memP
    have hTbdd : BddAbove Tset := by
      refine ⟨1, fun t ht => ?_⟩
      have h1 : t • e_i ∈ {y | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ r, g r y ∈ Set.Icc (0 : ℝ) 1} :=
        hP_eq ▸ ht
      simpa [e_i] using (h1.1 i).2
    -- Some small ε > 0 lies in Tset because 0 < g r 0 < 1 for all r.
    have hex_pos : ∃ ε : ℝ, 0 < ε ∧ ε ∈ Tset := by
      let δ_r : Fin q → ℝ := fun r =>
        min (g r 0) (1 - g r 0) / (|(g r).linear e_i| + 1)
      have hδ_pos : ∀ r, 0 < δ_r r := fun r =>
        div_pos (lt_min (hg_zero r).1 (sub_pos.mpr (hg_zero r).2)) (by positivity)
      let ε : ℝ := if hq : (Finset.univ : Finset (Fin q)).Nonempty then
        min (1 / 2) ((Finset.univ.inf' hq δ_r) / 2) else 1 / 2
      have hε_pos : 0 < ε := by
        dsimp only [ε]
        split_ifs with hq
        · exact lt_min (by norm_num) (half_pos ((Finset.lt_inf'_iff hq).mpr fun r _ => hδ_pos r))
        · norm_num
      have hε_le1 : ε ≤ 1 := by
        dsimp only [ε]
        split_ifs with hq
        · exact le_trans (min_le_left _ _) (by norm_num)
        · norm_num
      refine ⟨ε, hε_pos, ?_⟩
      show ε • e_i ∈ P
      rw [hP_eq]
      refine ⟨fun j => ?_, fun r => ?_⟩
      · by_cases hji : j = i
        · subst hji; simp [e_i, le_of_lt hε_pos, hε_le1]
        · simp [e_i, Pi.single_eq_of_ne hji]
      · have hq : (Finset.univ : Finset (Fin q)).Nonempty := ⟨r, Finset.mem_univ r⟩
        have hε_le : ε ≤ δ_r r := by
          dsimp only [ε]; rw [dif_pos hq]
          have h1 : min (1 / 2) ((Finset.univ.inf' hq δ_r) / 2) ≤ (Finset.univ.inf' hq δ_r) / 2 :=
            min_le_right _ _
          have h2 : Finset.univ.inf' hq δ_r ≤ δ_r r := Finset.inf'_le δ_r (Finset.mem_univ r)
          linarith [hδ_pos r]
        have hstep : |ε * (g r).linear e_i| ≤ min (g r 0) (1 - g r 0) := by
          rw [abs_mul, abs_of_pos hε_pos]
          have h1 : ε * |(g r).linear e_i| ≤ δ_r r * (|(g r).linear e_i| + 1) := by
            have : |(g r).linear e_i| ≤ |(g r).linear e_i| + 1 := by linarith
            nlinarith [hε_pos, abs_nonneg ((g r).linear e_i)]
          have hden : (|(g r).linear e_i| + 1 : ℝ) ≠ 0 := by positivity
          dsimp only [δ_r] at h1
          rwa [div_mul_cancel₀ _ hden] at h1
        have hm1 : |ε * (g r).linear e_i| ≤ g r 0 := le_trans hstep (min_le_left _ _)
        have hm2 : |ε * (g r).linear e_i| ≤ 1 - g r 0 := le_trans hstep (min_le_right _ _)
        have hval : g r (ε • e_i) = g r 0 + ε * (g r).linear e_i := by
          have := (g r).map_vadd 0 (ε • e_i)
          simp only [vadd_eq_add, add_zero, map_smul, smul_eq_mul] at this
          linarith
        rw [abs_le] at hm1 hm2
        rw [hval]
        exact ⟨by linarith, by linarith⟩
    let t_i : ℝ := sSup Tset
    have hti_pos : 0 < t_i := by
      obtain ⟨ε, hε_pos, hεT⟩ := hex_pos
      exact lt_of_lt_of_le hε_pos (le_csSup hTbdd hεT)
    have hTclosed : IsClosed Tset :=
      hP_poly.isClosed.preimage (continuous_id.smul continuous_const)
    have hti_mem : t_i ∈ Tset :=
      hTclosed.csSup_mem ⟨0, h0T⟩ hTbdd
    let u_i : Fin d → ℝ := t_i • e_i
    have hui_memP : u_i ∈ P := hti_mem
    have hui_ne0 : u_i ≠ 0 := by
      intro h0
      have := congrFun h0 i
      simp [u_i, e_i] at this
      linarith
    -- Show L_i = {y ∈ P | ∑_{j ≠ i} y j = 0} is an edge of P containing 0 and u_i.
    let φ_i : (Fin d → ℝ) →ᵃ[ℝ] ℝ :=
      (∑ j ∈ Finset.univ.erase i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).toAffineMap
    have hφ_i_apply : ∀ y : Fin d → ℝ, φ_i y = ∑ j ∈ Finset.univ.erase i, y j := by
      intro y; simp [φ_i]
    have hφ_i_nn : ∀ y ∈ P, 0 ≤ φ_i y := by
      intro y hy
      rw [hφ_i_apply]
      exact Finset.sum_nonneg fun j _ => ((hP_eq ▸ hy).1 j).1
    let L_i : Set (Fin d → ℝ) := {y ∈ P | φ_i y = 0}
    have hL_char : ∀ y, y ∈ L_i ↔ y ∈ P ∧ ∀ j, j ≠ i → y j = 0 := by
      intro y
      simp only [L_i, Set.mem_setOf_eq, hφ_i_apply]
      refine and_congr_right fun hyP => ?_
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ((hP_eq ▸ hyP).1 j).1)]
      constructor
      · intro h j hji; exact h j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      · intro h j hj; exact h j (Finset.mem_erase.mp hj).1
    have h0_memL : (0 : Fin d → ℝ) ∈ L_i := (hL_char 0).mpr ⟨h0_memP, fun _ _ => rfl⟩
    have hui_memL : u_i ∈ L_i := (hL_char u_i).mpr ⟨hui_memP, fun j hji => by
      simp [u_i, e_i, Pi.single_eq_of_ne hji]⟩
    have hL_dim : affineDim L_i = 1 := by
      have hvec_eq : vectorSpan ℝ L_i = Submodule.span ℝ {e_i} := by
        refine le_antisymm ?_ ?_
        · rw [vectorSpan_def, Submodule.span_le]
          rintro v ⟨y₁, hy₁, y₂, hy₂, rfl⟩
          have hy₁' := (hL_char y₁).mp hy₁
          have hy₂' := (hL_char y₂).mp hy₂
          have hveq : y₁ - y₂ = (y₁ i - y₂ i) • e_i := by
            ext j
            by_cases hji : j = i
            · subst hji; simp [e_i]
            · simp [e_i, Pi.single_eq_of_ne hji, hy₁'.2 j hji, hy₂'.2 j hji]
          change y₁ - y₂ ∈ Submodule.span ℝ {e_i}
          rw [hveq]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · rw [Submodule.span_singleton_le_iff_mem]
          have hmem : u_i - 0 ∈ vectorSpan ℝ L_i := vsub_mem_vectorSpan ℝ hui_memL h0_memL
          simp only [sub_zero, u_i] at hmem
          have := (vectorSpan ℝ L_i).smul_mem t_i⁻¹ hmem
          rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hti_pos), one_smul] at this
      unfold affineDim
      rw [hvec_eq, finrank_span_singleton]
      intro h0
      have := congrFun h0 i
      simp [e_i] at this
    have hL_edge : IsEdge P L_i :=
      ⟨fun _ hy => hy.1, ⟨0, h0_memL⟩, ⟨φ_i, hφ_i_nn, rfl⟩, hL_dim⟩
    -- u_i is a vertex of P!
    have hui_vert : IsVertex P u_i := by
      refine ⟨hui_memP, ?_⟩
      intro y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, heq⟩
      have hφsum : a * φ_i y₁ + b * φ_i y₂ = 0 := by
        have h1 : φ_i (a • y₁ + b • y₂) = a * φ_i y₁ + b * φ_i y₂ := by
          simp only [hφ_i_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [← h1, heq]
        exact hui_memL.2
      have hφ1 : φ_i y₁ = 0 := by nlinarith [hφ_i_nn y₁ hy₁, hφ_i_nn y₂ hy₂]
      have hφ2 : φ_i y₂ = 0 := by nlinarith [hφ_i_nn y₁ hy₁, hφ_i_nn y₂ hy₂]
      have hy₁L := (hL_char y₁).mp ⟨hy₁, hφ1⟩
      have hy₂L := (hL_char y₂).mp ⟨hy₂, hφ2⟩
      have hy₁_eq : y₁ = (y₁ i) • e_i := by
        ext j; by_cases hji : j = i
        · subst hji; simp [e_i]
        · simp [e_i, Pi.single_eq_of_ne hji, hy₁L.2 j hji]
      have hy₂_eq : y₂ = (y₂ i) • e_i := by
        ext j; by_cases hji : j = i
        · subst hji; simp [e_i]
        · simp [e_i, Pi.single_eq_of_ne hji, hy₂L.2 j hji]
      have ht1 : y₁ i ≤ t_i := le_csSup hTbdd (by show (y₁ i) • e_i ∈ P; rwa [← hy₁_eq])
      have ht2 : y₂ i ≤ t_i := le_csSup hTbdd (by show (y₂ i) • e_i ∈ P; rwa [← hy₂_eq])
      have hi_eq : a * y₁ i + b * y₂ i = t_i := by
        have := congrFun heq i
        simpa [u_i, e_i] using this
      have h1eq : y₁ i = t_i := by nlinarith
      rw [hy₁_eq, h1eq]
    -- Therefore u_i is an edge neighbor of 0, so Ψ u_i is an edge neighbor of v, hence simple!
    have hui_simple : IsSimpleVertex P u_i := by
      rw [pullback_isSimpleVertex hΨ_inj hΦΨ hΨΦ hΨ_K hK_sub_range]
      refine hNeigh (Ψ u_i) ⟨hv.1, (pullback_isVertex hΨ_inj hK_sub_range).mp hui_vert, ?_,
        Ψ '' L_i, (pullback_isEdge hΨ_inj hΦΨ hΨΦ).mp hL_edge, ?_, ⟨u_i, hui_memL, rfl⟩⟩
      · intro hEq
        have hΨ0 : Ψ 0 = v := by simp [Ψ]
        rw [← hΨ0] at hEq
        exact hui_ne0 (hΨ_inj hEq.symm)
      · have hΨ0 : Ψ 0 = v := by simp [Ψ]
        rw [← hΨ0]; exact ⟨0, h0_memL, rfl⟩
    -- Now count facets of P containing u_i:
    -- d - 1 coordinate facets {y j = 0} (j ≠ i), plus one facet for r₁ and one for r₂!
    have hgr_01 : ∀ r : Fin q, (g r).linear e_i ≠ 0 → g r u_i = 0 ∨ g r u_i = 1 := by
      intro r hα
      have hval : g r u_i = g r 0 + t_i * (g r).linear e_i := by
        have := (g r).map_vadd 0 (t_i • e_i)
        simp only [vadd_eq_add, add_zero, map_smul, smul_eq_mul] at this
        linarith
      have hne_c : g r u_i ≠ g r 0 := by
        intro hEq
        have : t_i * (g r).linear e_i = 0 := by linarith
        exact hα ((mul_eq_zero.mp this).resolve_left (ne_of_gt hti_pos))
      have hIcc : g r u_i ∈ Set.Icc (0 : ℝ) 1 := (hP_eq ▸ hui_memP).2 r
      by_contra hnot
      push Not at hnot
      have hstrict : 0 < g r u_i ∧ g r u_i < 1 :=
        ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hnot.1), lt_of_le_of_ne hIcc.2 hnot.2⟩
      exact hne_c (threeLevel_unique_intermediate hP_poly hP_three (hg_range r) (hFacet_extra0 r)
        hui_vert h0_vert hstrict (hg_zero r))
    by_contra hr12
    -- Build an explicit set of (d + 1) distinct facets containing u_i!
    let F_coord : Fin d → Set (Fin d → ℝ) := fun j => {y ∈ P | y j = 0}
    let F_extra : Fin q → Set (Fin d → ℝ) := fun r =>
      if g r u_i = 0 then {y ∈ P | g r y = 0} else {y ∈ P | g r y = 1}
    have hFe_mem : ∀ r, (g r).linear e_i ≠ 0 → IsFacet P (F_extra r) ∧ u_i ∈ F_extra r ∧
        vectorSpan ℝ (F_extra r) = LinearMap.ker (g r).linear := by
      intro r hα
      dsimp only [F_extra]
      rcases hgr_01 r hα with h0 | h1
      · simp only [h0, ↓reduceIte]
        exact ⟨hFacet_extra0 r, ⟨hui_memP, h0⟩, hDir_extra0 r⟩
      · have hne0 : g r u_i ≠ 0 := by linarith
        simp only [hne0, ↓reduceIte]
        exact ⟨hFacet_extra1 r, ⟨hui_memP, h1⟩, hDir_extra1 r⟩
    let S_coord : Finset (Set (Fin d → ℝ)) := (Finset.univ.erase i).image F_coord
    have hS_coord_card : S_coord.card = d - 1 := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      · intro j₁ j₂ hEq
        have := congrArg (vectorSpan ℝ) hEq
        dsimp only [F_coord] at this
        rw [hDir_coord0 j₁, hDir_coord0 j₂] at this
        exact ker_proj_injective this
    have hF1_not : F_extra r₁ ∉ S_coord := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
      have hdir := congrArg (vectorSpan ℝ) hEq
      dsimp only [F_coord] at hdir
      rw [hDir_coord0 j, (hFe_mem r₁ hα1).2.2] at hdir
      exact hDir_coord_ne_extra j r₁ hdir
    have hF2_not : F_extra r₂ ∉ S_coord := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hEq⟩
      have hdir := congrArg (vectorSpan ℝ) hEq
      dsimp only [F_coord] at hdir
      rw [hDir_coord0 j, (hFe_mem r₂ hα2).2.2] at hdir
      exact hDir_coord_ne_extra j r₂ hdir
    have hF12_ne : F_extra r₁ ≠ F_extra r₂ := by
      intro hEq
      have hdir := congrArg (vectorSpan ℝ) hEq
      rw [(hFe_mem r₁ hα1).2.2, (hFe_mem r₂ hα2).2.2] at hdir
      exact hr12 (hDir_extra_inj hdir)
    let S_all : Finset (Set (Fin d → ℝ)) := insert (F_extra r₁) (insert (F_extra r₂) S_coord)
    have hS_all_card : S_all.card = d + 1 := by
      rw [Finset.card_insert_of_notMem (by simp [hF12_ne, hF1_not]),
        Finset.card_insert_of_notMem hF2_not, hS_coord_card]
      omega
    have hS_all_sub : (S_all : Set (Set (Fin d → ℝ))) ⊆ {F | IsFacet P F ∧ u_i ∈ F} := by
      intro F hF
      simp only [S_all, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hF
      rcases hF with rfl | rfl | hmem
      · exact ⟨(hFe_mem r₁ hα1).1, (hFe_mem r₁ hα1).2.1⟩
      · exact ⟨(hFe_mem r₂ hα2).1, (hFe_mem r₂ hα2).2.1⟩
      · rcases Finset.mem_image.mp hmem with ⟨j, hj, rfl⟩
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        exact ⟨hFacet_coord0 j, hui_memP, by simp [u_i, e_i, Pi.single_eq_of_ne hji]⟩
    have hfinP : {F | IsFacet P F ∧ u_i ∈ F}.Finite :=
      (finite_facets hP_poly).subset fun F hF => hF.1
    have hle := Set.ncard_le_ncard hS_all_sub hfinP
    rw [Set.ncard_coe_finset, hS_all_card, hui_simple.2, hP_dim] at hle
    omega
  -- Every support S_r has card ≥ 2 (cannot be 0 since g_r.linear ≠ 0; cannot be 1 since ker ≠ ker proj_i).
  have hSupp_card : ∀ r, 2 ≤ (Finset.univ.filter (fun i => (g r).linear (Pi.single i 1) ≠ 0)).card := by
    intro r
    let S_r := Finset.univ.filter (fun i : Fin d => (g r).linear (Pi.single i 1) ≠ 0)
    have hlin_sum : ∀ w : Fin d → ℝ, (g r).linear w = ∑ i ∈ S_r, (g r).linear (Pi.single i 1) * w i := by
      intro w
      have hw : w = ∑ i : Fin d, w i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      rw [← Finset.sum_subset (Finset.subset_univ S_r)]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      · intro i _ hiS
        have h0 : (g r).linear (Pi.single i 1) = 0 := by
          by_contra hne
          exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [map_smul, h0, smul_zero]
    by_contra hlt
    have hle1 : S_r.card ≤ 1 := by dsimp only [S_r]; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      apply hg_ne r
      exact LinearMap.ext fun w => by rw [LinearMap.zero_apply, hlin_sum w, h0, Finset.sum_empty]
    · obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp h1
      have hα_ne : (g r).linear (Pi.single i 1) ≠ 0 := by
        have hmem : i ∈ S_r := hiS ▸ Finset.mem_singleton_self i
        exact (Finset.mem_filter.mp hmem).2
      apply hDir_coord_ne_extra i r
      ext w
      simp only [LinearMap.mem_ker, LinearMap.proj_apply, hlin_sum w, hiS, Finset.sum_singleton]
      exact ⟨fun hw => by rw [hw, mul_zero],
        fun h0 => (mul_eq_zero.mp h0).resolve_left hα_ne⟩
  exact
    { q := q
      Φ := Φ
      Ψ := Ψ
      hΨ_inj := hΨ_inj
      hΨ_range := hΨ_range
      hΦΨ := hΦΨ
      hΨΦ := hΨΦ
      hΨ_K := hΨ_K
      hP_poly := hP_poly
      hP_dim := hP_dim
      hP_three := hP_three
      g := g
      hP_eq := hP_eq
      hy_range := hy_range
      hg_range := hg_range
      hg_zero := hg_zero
      hFacet_coord0 := hFacet_coord0
      hFacet_coord1 := hFacet_coord1
      hFacet_extra0 := hFacet_extra0
      hFacet_extra1 := hFacet_extra1
      hDir_coord0 := hDir_coord0
      hDir_coord1 := hDir_coord1
      hDir_extra0 := hDir_extra0
      hDir_extra1 := hDir_extra1
      hDir_coord_ne_extra := hDir_coord_ne_extra
      hDir_extra_inj := hDir_extra_inj
      hSupp_disj := hSupp_disj
      hSupp_card := hSupp_card }

end GeometricHelpers

/-! ## Part 3: Block Splitting, Illumination Bounds, and Global Uniformity -/

section ProductSplitting

/-- Product of `affineDim` over a finite Cartesian product of nonempty sets. -/
private lemma affineDim_univ_pi {r : ℕ} {m : Fin r → ℕ}
    {F : ∀ j : Fin r, Set (Fin (m j) → ℝ)} (hne : ∀ j, (F j).Nonempty) :
    affineDim (Set.pi Set.univ F) = ∑ j : Fin r, affineDim (F j) := by
  have hvec : vectorSpan ℝ (Set.pi Set.univ F) =
      Submodule.pi Set.univ (fun j => vectorSpan ℝ (F j)) := by
    have hne' := hne
    choose p hp using hne'
    have hp_mem : p ∈ Set.pi Set.univ F := fun j _ => hp j
    have hp_span : p ∈ affineSpan ℝ (Set.pi Set.univ F) := subset_affineSpan _ _ hp_mem
    ext v
    simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hv j
      have hadd : p + v ∈ (affineSpan ℝ (Set.pi Set.univ F) : Set _) :=
        add_mem_affineSpan_of_mem_vectorSpan hp_span hv
      rw [affineSpan_univ_pi hne] at hadd
      have hj := hadd j (Set.mem_univ j)
      simpa using sub_mem_vectorSpan_of_mem_affineSpan hj (subset_affineSpan ℝ (F j) (hp j))
    · intro hv
      have hadd : p + v ∈ (affineSpan ℝ (Set.pi Set.univ F) : Set _) := by
        rw [affineSpan_univ_pi hne]
        intro j _
        exact add_mem_affineSpan_of_mem_vectorSpan (subset_affineSpan ℝ (F j) (hp j)) (hv j)
      simpa using sub_mem_vectorSpan_of_mem_affineSpan hadd hp_span
  unfold affineDim
  rw [hvec]
  -- Submodule.pi Set.univ W is linearly equivalent to (j : Fin r) → W j.
  let e : Submodule.pi Set.univ (fun j => vectorSpan ℝ (F j)) ≃ₗ[ℝ]
      (∀ j : Fin r, vectorSpan ℝ (F j)) :=
    { toFun := fun v j => ⟨v.1 j, v.2 j (Set.mem_univ j)⟩
      invFun := fun v => ⟨fun j => (v j).1, fun j _ => (v j).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

/-- A finite Cartesian product of parallelotopes is a parallelotope. -/
private lemma isParallelotope_univ_pi {r : ℕ} {m : Fin r → ℕ}
    {F : ∀ j : Fin r, Set (Fin (m j) → ℝ)} (hPar : ∀ j, IsParallelotope (F j)) :
    IsParallelotope (Set.pi Set.univ F) := by
  classical
  have hne : ∀ j, (F j).Nonempty := by
    intro j
    rcases hPar j with ⟨e, _, he⟩
    rw [← he]
    exact ⟨e 0, 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hdim : affineDim (Set.pi Set.univ F) = ∑ j : Fin r, affineDim (F j) :=
    affineDim_univ_pi hne
  choose e he_inj he_img using hPar
  let σ : Fin (affineDim (Set.pi Set.univ F)) ≃ Σ j : Fin r, Fin (affineDim (F j)) :=
    Fintype.equivOfCardEq (by simp [hdim])
  let E_map : (Fin (affineDim (Set.pi Set.univ F)) → ℝ) →ᵃ[ℝ] ((j : Fin r) → Fin (m j) → ℝ) :=
    { toFun := fun u j => e j (fun t => u (σ.symm ⟨j, t⟩))
      linear :=
        { toFun := fun v j => (e j).linear (fun t => v (σ.symm ⟨j, t⟩))
          map_add' := fun v w => by
            ext j i
            change (e j).linear ((fun t => v (σ.symm ⟨j, t⟩)) + (fun t => w (σ.symm ⟨j, t⟩))) i = _
            rw [map_add]; rfl
          map_smul' := fun c v => by
            ext j i
            change (e j).linear (c • (fun t => v (σ.symm ⟨j, t⟩))) i = _
            rw [map_smul]; rfl }
      map_vadd' := fun u v => by
        ext j i
        change (e j) ((fun t => v (σ.symm ⟨j, t⟩)) + (fun t => u (σ.symm ⟨j, t⟩))) i =
          (e j).linear (fun t => v (σ.symm ⟨j, t⟩)) i + (e j) (fun t => u (σ.symm ⟨j, t⟩)) i
        simpa [vadd_eq_add] using congrFun ((e j).map_vadd (fun t => u (σ.symm ⟨j, t⟩))
          (fun t => v (σ.symm ⟨j, t⟩))) i }
  refine ⟨E_map, ?_, ?_⟩
  · intro u₁ u₂ hEq
    ext k
    have h1 := congrFun hEq (σ k).1
    have h2 := congrFun (he_inj (σ k).1 h1) (σ k).2
    simpa [E_map] using h2
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩ j _
      rw [← he_img j]
      exact ⟨fun t => u (σ.symm ⟨j, t⟩), fun t => hu (σ.symm ⟨j, t⟩), rfl⟩
    · intro hx
      have hex : ∀ j, ∃ u_j ∈ unitCube (affineDim (F j)), e j u_j = x j := by
        intro j
        have hmem := hx j (Set.mem_univ j)
        rwa [← he_img j] at hmem
      choose u hu_mem hu_eq using hex
      refine ⟨fun k => u (σ k).1 (σ k).2, fun k => hu_mem (σ k).1 (σ k).2, ?_⟩
      funext j
      simp only [E_map, AffineMap.coe_mk]
      rw [← hu_eq j]
      congr 1
      funext t
      change u (σ (σ.symm ⟨j, t⟩)).1 (σ (σ.symm ⟨j, t⟩)).2 = u j t
      rw [Equiv.apply_symm_apply]

/-- A full-dimensional polytope `B = {y ∈ [0, 1]^k | h y ∈ [0, 1]}` in `Fin k → ℝ` has at most
`k + 1` facet directions. -/
private lemma facetDirections_singleSlab_le {k : ℕ} (hk : 1 ≤ k)
    {h : (Fin k → ℝ) →ᵃ[ℝ] ℝ} (hh_ne : h.linear ≠ 0)
    {B : Set (Fin k → ℝ)} (hB_poly : IsPolytope B) (hB_dim : affineDim B = k)
    (hB_eq : B = {y | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ h y ∈ Set.Icc (0 : ℝ) 1}) :
    (facetDirections B).ncard ≤ k + 1 := by
  classical
  let D : Finset (Submodule ℝ (Fin k → ℝ)) :=
    insert (LinearMap.ker h.linear)
      (Finset.univ.image (fun i : Fin k => LinearMap.ker (LinearMap.proj i)))
  have hD_card : D.card ≤ k + 1 := by
    calc D.card ≤ (Finset.univ.image (fun i : Fin k => LinearMap.ker (LinearMap.proj i))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin k)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = k + 1 := by simp
  have hsub : facetDirections B ⊆ (D : Set (Submodule ℝ (Fin k → ℝ))) := by
    rintro W ⟨F, hF, rfl⟩
    -- F is a polytope of dimension k - 1; its intrinsic interior is nonempty and disjoint from interior B.
    have hF_poly : IsPolytope F := hF.isPolytope hB_poly
    have hF_body : IsConvexBody F := hF_poly.isConvexBody hF.2.1
    have hF_dim : affineDim F = k - 1 := by have := hF.2.2.2.2; omega
    -- Show F ⊆ union of the 2(k + 1) boundary hyperplanes.
    let H_h0 : AffineSubspace ℝ (Fin k → ℝ) :=
      { carrier := {y | h y = 0}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          show h (c • (p₁ - p₂) + p₃) = 0
          have h1 := h.map_vadd p₃ (c • (p₁ - p₂))
          have h2 := h.map_vadd p₂ (p₁ - p₂)
          simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
          rw [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
          have hlin0 : h.linear (p₁ - p₂) = 0 := by linarith
          rw [h1, hlin0, mul_zero, zero_add, hp₃] }
    let H_h1 : AffineSubspace ℝ (Fin k → ℝ) :=
      { carrier := {y | h y = 1}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          show h (c • (p₁ - p₂) + p₃) = 1
          have h1 := h.map_vadd p₃ (c • (p₁ - p₂))
          have h2 := h.map_vadd p₂ (p₁ - p₂)
          simp only [vadd_eq_add, map_smul, smul_eq_mul, sub_add_cancel] at h1 h2
          rw [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
          have hlin0 : h.linear (p₁ - p₂) = 0 := by linarith
          rw [h1, hlin0, mul_zero, zero_add, hp₃] }
    let H_c0 : Fin k → AffineSubspace ℝ (Fin k → ℝ) := fun i =>
      { carrier := {y | y i = 0}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
          rw [hp₁, hp₂, hp₃]; ring }
    let H_c1 : Fin k → AffineSubspace ℝ (Fin k → ℝ) := fun i =>
      { carrier := {y | y i = 1}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
          rw [hp₁, hp₂, hp₃]; ring }
    let H_list : Finset (AffineSubspace ℝ (Fin k → ℝ)) :=
      {H_h0, H_h1} ∪ Finset.univ.image H_c0 ∪ Finset.univ.image H_c1
    have hF_covered : ∀ y ∈ F, ∃ A ∈ H_list, y ∈ A := by
      intro y hyF
      have hyB : y ∈ B := hF.1 hyF
      have hy_not_int : y ∉ interior B := by
        intro hy_int
        rcases hF.2.2.2.1 with ⟨φ, hφ_nn, hF_eq⟩
        have hφy : φ y = 0 := (hF_eq ▸ hyF).2
        have hφ_ne : φ.linear ≠ 0 := by
          intro h0
          apply hF.2.2.1
          ext z
          refine ⟨fun hz => hF.1 hz, fun hzB => ?_⟩
          rw [hF_eq]
          have h1 := φ.map_vadd y (z - y)
          simp only [vadd_eq_add, sub_add_cancel, h0, LinearMap.zero_apply, zero_add, hφy] at h1
          exact ⟨hzB, h1⟩
        have hex : ∃ w, φ.linear w ≠ 0 := by
          by_contra hall; push Not at hall
          exact hφ_ne (LinearMap.ext hall)
        obtain ⟨w, hw⟩ := hex
        have hopen : IsOpen {t : ℝ | y + t • w ∈ interior B} :=
          isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
        rw [Metric.isOpen_iff] at hopen
        obtain ⟨δ, hδpos, hball⟩ := hopen 0 (by simpa using hy_int)
        let t : ℝ := if 0 < φ.linear w then -(δ / 2) else δ / 2
        have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          dsimp only [t]
          split_ifs
          · rw [abs_neg, abs_of_pos (half_pos hδpos)]; linarith
          · rw [abs_of_pos (half_pos hδpos)]; linarith
        have hytB : y + t • w ∈ B := interior_subset (hball ht_ball)
        have hφ_neg : φ (y + t • w) < 0 := by
          have h1 := φ.map_vadd y (t • w)
          simp only [vadd_eq_add, map_smul, smul_eq_mul, hφy, add_zero, add_comm (t • w) y] at h1
          rw [h1]
          dsimp only [t]
          split_ifs with hpos
          · nlinarith
          · have hneg : φ.linear w < 0 := lt_of_le_of_ne (not_lt.mp hpos) hw
            nlinarith
        linarith [hφ_nn _ hytB]
      -- If y had all strict inequalities, y would be in interior B.
      have hstrict_open : IsOpen {z : Fin k → ℝ | (∀ i, 0 < z i ∧ z i < 1) ∧ 0 < h z ∧ h z < 1} := by
        have h1 : IsOpen (⋂ i : Fin k, {z : Fin k → ℝ | 0 < z i ∧ z i < 1}) :=
          isOpen_iInter_of_finite fun i =>
            (isOpen_lt continuous_const (continuous_apply i)).inter
              (isOpen_lt (continuous_apply i) continuous_const)
        have h2 : IsOpen {z : Fin k → ℝ | 0 < h z ∧ h z < 1} :=
          (isOpen_lt continuous_const h.continuous_of_finiteDimensional).inter
            (isOpen_lt h.continuous_of_finiteDimensional continuous_const)
        convert h1.inter h2 using 1
        ext z; simp
      have hstrict_sub : {z : Fin k → ℝ | (∀ i, 0 < z i ∧ z i < 1) ∧ 0 < h z ∧ h z < 1} ⊆ B := by
        intro z hz; rw [hB_eq]
        exact ⟨fun i => ⟨le_of_lt (hz.1 i).1, le_of_lt (hz.1 i).2⟩,
          ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
      have hnot_strict : ¬ ((∀ i, 0 < y i ∧ y i < 1) ∧ 0 < h y ∧ h y < 1) :=
        fun hst => hy_not_int (interior_maximal hstrict_sub hstrict_open hst)
      have hy_Icc := hB_eq ▸ hyB
      by_cases hh0 : h y = 0
      · exact ⟨H_h0, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), hh0⟩
      · by_cases hh1 : h y = 1
        · exact ⟨H_h1, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp)), hh1⟩
        · have hh_st : 0 < h y ∧ h y < 1 :=
            ⟨lt_of_le_of_ne hy_Icc.2.1 (Ne.symm hh0), lt_of_le_of_ne hy_Icc.2.2 hh1⟩
          have hex_i : ∃ i, ¬ (0 < y i ∧ y i < 1) := by
            by_contra hall; push Not at hall
            exact hnot_strict ⟨hall, hh_st⟩
          obtain ⟨i, hi⟩ := hex_i
          by_cases hyi0 : y i = 0
          · exact ⟨H_c0 i, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)), hyi0⟩
          · have hyi1 : y i = 1 := by
              by_contra hyi1
              exact hi ⟨lt_of_le_of_ne (hy_Icc.1 i).1 (Ne.symm hyi0),
                lt_of_le_of_ne (hy_Icc.1 i).2 hyi1⟩
            exact ⟨H_c1 i, Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩), hyi1⟩
    -- Some A ∈ H_list must contain affineSpan ℝ F!
    have hex_A : ∃ A ∈ H_list, affineSpan ℝ F ≤ A := by
      by_contra hnot
      push Not at hnot
      -- Parametrize affineSpan ℝ F by Fin (affineDim F) → ℝ.
      obtain ⟨p₀, hp₀F⟩ := hF.2.1
      have hp₀_span : p₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hp₀F
      let B_F : Module.Basis (Fin (affineDim F)) ℝ (vectorSpan ℝ F) :=
        Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ F) rfl
      let L_F : (Fin (affineDim F) → ℝ) ≃ₗ[ℝ] vectorSpan ℝ F := B_F.equivFun.symm
      let eF : (Fin (affineDim F) → ℝ) →ᵃ[ℝ] (Fin k → ℝ) :=
        { toFun := fun u => p₀ + (L_F u : Fin k → ℝ)
          linear := (Submodule.subtype _).comp L_F.toLinearMap
          map_vadd' := fun u v => by
            simp only [vadd_eq_add, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
              LinearEquiv.coe_toLinearMap, map_add, Submodule.coe_add]
            abel }
      have heF_range : Set.range eF = (affineSpan ℝ F : Set (Fin k → ℝ)) := by
        ext z; constructor
        · rintro ⟨u, rfl⟩
          exact add_mem_affineSpan_of_mem_vectorSpan hp₀_span (L_F u).2
        · intro hz
          exact ⟨L_F.symm ⟨z - p₀, sub_mem_vectorSpan_of_mem_affineSpan hz hp₀_span⟩, by simp [eF]⟩
      -- Pull back intrinsicInterior ℝ F along eF to a nonempty open set U ⊆ (Fin (affineDim F) → ℝ).
      obtain ⟨z₀, hz₀⟩ := hF_body.intrinsicInterior_nonempty
      rcases hz₀ with ⟨⟨z₀', hz₀'_span⟩, hz₀_int, rfl⟩
      let U : Set (Fin (affineDim F) → ℝ) := eF ⁻¹' (intrinsicInterior ℝ F)
      have hU_ne : U.Nonempty := by
        have hmem : z₀' ∈ Set.range eF := heF_range.symm ▸ hz₀'_span
        rcases hmem with ⟨u₀, hu₀⟩
        exact ⟨u₀, by show eF u₀ ∈ intrinsicInterior ℝ F; rw [hu₀]; exact ⟨⟨z₀', hz₀'_span⟩, hz₀_int, rfl⟩⟩
      have hU_open : IsOpen U := by
        let eF_sub : (Fin (affineDim F) → ℝ) → affineSpan ℝ F :=
          fun u => ⟨eF u, SetLike.mem_coe.mp (heF_range ▸ ⟨u, rfl⟩)⟩
        have hcont : Continuous eF_sub :=
          Continuous.subtype_mk eF.continuous_of_finiteDimensional _
        have hpre : U = eF_sub ⁻¹' interior (((↑) : affineSpan ℝ F → Fin k → ℝ) ⁻¹' F) := by
          ext u
          simp only [U, Set.mem_preimage, intrinsicInterior, Set.mem_image, eF_sub]
          constructor
          · rintro ⟨w, hw, heq⟩
            have : w = ⟨eF u, SetLike.mem_coe.mp (heF_range ▸ ⟨u, rfl⟩)⟩ := Subtype.ext heq
            rwa [← this]
          · intro hu; exact ⟨⟨eF u, SetLike.mem_coe.mp (heF_range ▸ ⟨u, rfl⟩)⟩, hu, rfl⟩
        rw [hpre]
        exact isOpen_interior.preimage hcont
      let ℬ : Finset (AffineSubspace ℝ (Fin (affineDim F) → ℝ)) :=
        H_list.image (fun A => A.comap eF)
      have hproper : ∀ C ∈ ℬ, C ≠ ⊤ := by
        intro C hC htop
        rcases Finset.mem_image.mp hC with ⟨A, hA, rfl⟩
        apply hnot A hA
        intro z hz
        have hmem : z ∈ Set.range eF := heF_range.symm ▸ hz
        rcases hmem with ⟨u, rfl⟩
        have : u ∈ A.comap eF := by rw [htop]; trivial
        exact this
      obtain ⟨u, huU, hu_not⟩ := exists_mem_open_not_mem_finset_affineSubspace hU_open hU_ne ℬ hproper
      have heuF : eF u ∈ F := intrinsicInterior_subset huU
      obtain ⟨A, hA, heuA⟩ := hF_covered (eF u) heuF
      exact hu_not (A.comap eF) (Finset.mem_image.mpr ⟨A, hA, rfl⟩) heuA
    -- Now vectorSpan ℝ F ≤ A.direction, and both have finrank k - 1, so they are equal!
    obtain ⟨A, hA, hleA⟩ := hex_A
    have hdir_le : vectorSpan ℝ F ≤ A.direction := by
      have := AffineSubspace.direction_le hleA
      rwa [direction_affineSpan] at this
    -- Check each case of A ∈ H_list: its direction is in D and has finrank k - 1!
    have hdir_eq_and_mem : A.direction ∈ D ∧ Module.finrank ℝ A.direction = k - 1 := by
      have hker_dim : ∀ (ℓ : (Fin k → ℝ) →ₗ[ℝ] ℝ), ℓ ≠ 0 →
          Module.finrank ℝ (LinearMap.ker ℓ) = k - 1 := by
        intro ℓ hℓ
        have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
        have hpos : 0 < Module.finrank ℝ (LinearMap.range ℓ) := by
          have hex : ∃ v, ℓ v ≠ 0 := by
            by_contra hall; push Not at hall; exact hℓ (LinearMap.ext hall)
          obtain ⟨v, hv⟩ := hex
          haveI : Nontrivial (LinearMap.range ℓ) :=
            ⟨⟨⟨ℓ v, ⟨v, rfl⟩⟩, 0, fun h0 => hv (congrArg Subtype.val h0)⟩⟩
          exact Module.finrank_pos
        have hle1 : Module.finrank ℝ (LinearMap.range ℓ) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range ℓ)
        rw [Module.finrank_fin_fun] at hrn
        omega
      have hproj_ne : ∀ i : Fin k, (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i) ≠ 0 := by
        intro i h0; have := LinearMap.congr_fun h0 (Pi.single i 1); simp at this
      have hsub_dir : ∀ (φ : (Fin k → ℝ) →ᵃ[ℝ] ℝ) (c : ℝ)
          (A₀ : AffineSubspace ℝ (Fin k → ℝ)),
          (A₀ : Set (Fin k → ℝ)) = {y | φ y = c} →
          (A₀ : Set (Fin k → ℝ)).Nonempty →
          A₀.direction = LinearMap.ker φ.linear := by
        intro φ c A₀ hcar ⟨p₀, hp₀⟩
        ext v
        rw [LinearMap.mem_ker, ← AffineSubspace.vadd_mem_iff_mem_direction _ hp₀]
        change v + p₀ ∈ (A₀ : Set (Fin k → ℝ)) ↔ _
        rw [hcar]
        have hp₀c : φ p₀ = c := by have := hcar ▸ hp₀; exact this
        have h1 := φ.map_vadd p₀ v
        simp only [vadd_eq_add, hp₀c] at h1
        simp only [Set.mem_ofPred_eq, h1, add_eq_right]
      have hAne : (A : Set (Fin k → ℝ)).Nonempty :=
        hF.2.1.mono (le_trans (subset_affineSpan ℝ F) hleA)
      simp only [H_list, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and] at hA
      rcases hA with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · have hd := hsub_dir h 0 H_h0 rfl hAne
        rw [hd]
        exact ⟨Finset.mem_insert_self _ _, hker_dim h.linear hh_ne⟩
      · have hd := hsub_dir h 1 H_h1 rfl hAne
        rw [hd]
        exact ⟨Finset.mem_insert_self _ _, hker_dim h.linear hh_ne⟩
      · have hd := hsub_dir (LinearMap.proj i).toAffineMap 0 (H_c0 i) rfl hAne
        rw [hd]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
          hker_dim _ (hproj_ne i)⟩
      · have hd := hsub_dir (LinearMap.proj i).toAffineMap 1 (H_c1 i) rfl hAne
        rw [hd]
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
          hker_dim _ (hproj_ne i)⟩
    have hEq : vectorSpan ℝ F = A.direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hdir_eq_and_mem.2]; exact hF_dim)
    rw [hEq]
    exact Finset.mem_coe.mpr hdir_eq_and_mem.1
  calc (facetDirections B).ncard
      ≤ ((D : Set (Submodule ℝ (Fin k → ℝ)))).ncard := Set.ncard_le_ncard hsub D.finite_toSet
    _ = D.card := Set.ncard_coe_finset D
    _ ≤ k + 1 := hD_card

/-- Assemble the affine product decomposition of `K` from `LocalSplitCoords K`, recording the
extra properties needed for both Theorem 1.4 local (bounds) and Theorem 1.4 global (uniformity). -/
private structure BuiltProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (L : LocalSplitCoords K) where
  r : ℕ
  m : Fin r → ℕ
  F : ∀ j : Fin r, Set (Fin (m j) → ℝ)
  e : ((j : Fin r) → Fin (m j) → ℝ) →ᵃ[ℝ] E
  he_inj : Set.InjOn e (affineSpan ℝ (Set.pi Set.univ F))
  he_img : e '' Set.pi Set.univ F = K
  hF_sec : ∀ j, IsSectionOrSegment (F j)
  hF_bound : ∀ j, illuminationNumber (F j) ≤ 2 ^ (affineDim (F j)) ∧
    (illuminationNumber (F j) = 2 ^ (affineDim (F j)) ↔ IsParallelotope (F j))
  hF_global : (∀ y, IsVertex (L.Ψ ⁻¹' K) y → IsSimpleVertex (L.Ψ ⁻¹' K) y) →
    ∀ j, IsUniformSectionOrSegment (F j)

private noncomputable def buildProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Set E) (L : LocalSplitCoords K) :
    BuiltProduct K L := by
  classical
  let d := affineDim K
  let P : Set (Fin d → ℝ) := L.Ψ ⁻¹' K
  have hP_eq : P = {y | (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ r, L.g r y ∈ Set.Icc (0 : ℝ) 1} := L.hP_eq
  let α : Fin L.q → Fin d → ℝ := fun r i => (L.g r).linear (Pi.single i 1)
  let S : Fin L.q → Finset (Fin d) := fun r => Finset.univ.filter (fun i => α r i ≠ 0)
  have hg_eval : ∀ r (y : Fin d → ℝ), L.g r y = L.g r 0 + ∑ i ∈ S r, α r i * y i := by
    intro r y
    have h1 := (L.g r).map_vadd 0 y
    simp only [vadd_eq_add, add_zero] at h1
    rw [h1]
    have hy : y = ∑ i : Fin d, y i • (Pi.single i (1 : ℝ) : Fin d → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]
    have hsum : (∑ i : Fin d, (L.g r).linear (y i • Pi.single i 1)) =
        ∑ i ∈ S r, α r i * y i := by
      rw [← Finset.sum_subset (Finset.subset_univ (S r))]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      · intro i _ hiS
        have h0 : α r i = 0 := by
          by_contra hne; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [map_smul]; dsimp only [α] at h0; rw [h0, smul_zero]
    rw [hsum, add_comm]
  -- Unused coordinates U = {i | ∀ r, α r i = 0}.
  let U : Finset (Fin d) := Finset.univ.filter (fun i => ∀ r : Fin L.q, α r i = 0)
  let eU : Fin U.card ≃ U := Fintype.equivOfCardEq (by simp)
  -- For each r : Fin L.q, enumerate S r as eS r : Fin (S r).card ≃ S r.
  let sCard : Fin L.q → ℕ := fun r => (S r).card
  let eS : ∀ r : Fin L.q, Fin (sCard r) ≃ S r := fun r => Fintype.equivOfCardEq (by simp [sCard])
  have hsum_eS : ∀ (r : Fin L.q) (f : Fin d → ℝ),
      (∑ i ∈ S r, f i) = ∑ t : Fin (sCard r), f (eS r t).1 := fun r f => by
    rw [← Finset.sum_coe_sort (S r) f]
    exact (Equiv.sum_comp (eS r) (fun x : S r => f x.1)).symm
  -- Total factors: U.card segments + L.q hyperplane sections.
  let R := U.card + L.q
  let m : Fin R → ℕ := Fin.append (fun _ : Fin U.card => 1) (fun r : Fin L.q => sCard r + 1)
  -- Define positive weights a_r and RHS C_r for each block r : Fin L.q.
  let aBlock : ∀ r : Fin L.q, Fin (sCard r + 1) → ℝ := fun r =>
    Fin.snoc (fun t : Fin (sCard r) => |α r (eS r t).1|) 1
  let cBlock : Fin L.q → ℝ := fun r =>
    L.g r 0 + ∑ t : Fin (sCard r), if 0 < α r (eS r t).1 then α r (eS r t).1 else 0
  have haBlock_pos : ∀ r t, 0 < aBlock r t := by
    intro r t
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · simp [aBlock]
    · simp only [aBlock, Fin.snoc_castSucc]
      exact abs_pos.mpr (Finset.mem_filter.mp (eS r t').2).2
  let HBlock : ∀ r : Fin L.q, Set (Fin (sCard r + 1) → ℝ) :=
    fun r => hyperplaneSection (aBlock r) (cBlock r)
  let F : ∀ j : Fin R, Set (Fin (m j) → ℝ) :=
    Fin.addCases (motive := fun j => Set (Fin (m j) → ℝ))
      (fun k => cast (by simp [m]) (unitCube 1))
      (fun r => cast (by simp [m]) (HBlock r))
  -- Helper: un-reflect a coordinate w_t in block r back to y_{eS r t}.
  let unref : ∀ (r : Fin L.q) (t : Fin (sCard r)), ℝ → ℝ := fun r t w =>
    if 0 < α r (eS r t).1 then 1 - w else w
  let ref : ∀ (r : Fin L.q) (t : Fin (sCard r)), ℝ → ℝ := fun r t y =>
    if 0 < α r (eS r t).1 then 1 - y else y
  have href_unref : ∀ r t w, ref r t (unref r t w) = w := by
    intro r t w; dsimp only [ref, unref]; split_ifs <;> ring
  have hunref_ref : ∀ r t y, unref r t (ref r t y) = y := by
    intro r t y; dsimp only [ref, unref]; split_ifs <;> ring
  have hunref_Icc : ∀ r t w, w ∈ Set.Icc (0 : ℝ) 1 ↔ unref r t w ∈ Set.Icc (0 : ℝ) 1 := by
    intro r t w; dsimp only [unref]; split_ifs <;> constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  -- Key identity: for any w : Fin (sCard r + 1) → ℝ,
  -- ∑ t, aBlock r t * w t = cBlock r ↔ w (last) = L.g r 0 + ∑ t, α r (eS r t) * unref r t (w t.castSucc).
  have hhyper_iff : ∀ (r : Fin L.q) (w : Fin (sCard r + 1) → ℝ),
      ∑ t : Fin (sCard r + 1), aBlock r t * w t = cBlock r ↔
        w (Fin.last (sCard r)) = L.g r 0 +
          ∑ t : Fin (sCard r), α r (eS r t).1 * unref r t (w t.castSucc) := by
    intro r w
    rw [Fin.sum_univ_castSucc]
    simp only [aBlock, Fin.snoc_last, one_mul, Fin.snoc_castSucc]
    have hterm : ∀ t : Fin (sCard r),
        |α r (eS r t).1| * w t.castSucc + α r (eS r t).1 * unref r t (w t.castSucc) =
          if 0 < α r (eS r t).1 then α r (eS r t).1 else 0 := by
      intro t
      dsimp only [unref]
      split_ifs with hpos
      · rw [abs_of_pos hpos]; ring
      · have hneg : α r (eS r t).1 < 0 :=
          lt_of_le_of_ne (not_lt.mp hpos) (Finset.mem_filter.mp (eS r t).2).2
        rw [abs_of_neg hneg]; ring
    have hsum := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => hterm t
    rw [Finset.sum_add_distrib] at hsum
    dsimp only [cBlock]
    constructor <;> intro h <;> linarith
  -- Partition Fin d: every i : Fin d belongs to either U or a UNIQUE S r.
  have hpart : ∀ i : Fin d, i ∈ U ∨ ∃ r : Fin L.q, i ∈ S r := by
    intro i
    by_cases hall : ∀ r : Fin L.q, α r i = 0
    · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall⟩
    · right
      push Not at hall
      obtain ⟨r, hr⟩ := hall
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩⟩
  -- Map a tuple x : (j : Fin R) → Fin (m j) → ℝ into Fin d → ℝ!
  let getSeg : ((j : Fin R) → Fin (m j) → ℝ) → Fin U.card → ℝ := fun x k =>
    (cast (by simp [m]) (x (Fin.castAdd L.q k)) : Fin 1 → ℝ) 0
  let getBlk : ((j : Fin R) → Fin (m j) → ℝ) → ∀ r : Fin L.q, Fin (sCard r + 1) → ℝ := fun x r =>
    cast (by simp [m]) (x (Fin.natAdd U.card r))
  have hF_seg_iff : ∀ (x : (j : Fin R) → Fin (m j) → ℝ) (k : Fin U.card),
      x (Fin.castAdd L.q k) ∈ F (Fin.castAdd L.q k) ↔ getSeg x k ∈ Set.Icc (0 : ℝ) 1 := by
    intro x k
    dsimp only [F, getSeg]
    rw [Fin.addCases_left]
    have hcast : ∀ {n : ℕ} (h : n = 1) (v : Fin n → ℝ),
        v ∈ (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ)) ↔
          (cast (by rw [h]) v : Fin 1 → ℝ) 0 ∈ Set.Icc (0 : ℝ) 1 := by
      rintro _ rfl v
      simp [unitCube, Fin.forall_fin_one]
    exact hcast (by simp [m]) (x (Fin.castAdd L.q k))
  have hF_blk_iff : ∀ (x : (j : Fin R) → Fin (m j) → ℝ) (r : Fin L.q),
      x (Fin.natAdd U.card r) ∈ F (Fin.natAdd U.card r) ↔ getBlk x r ∈ HBlock r := by
    intro x r
    dsimp only [F, getBlk]
    rw [Fin.addCases_right]
    have hcast : ∀ {n : ℕ} (h : n = sCard r + 1) (v : Fin n → ℝ),
        v ∈ (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) ↔
          (cast (by rw [h]) v : Fin (sCard r + 1) → ℝ) ∈ HBlock r := by
      rintro _ rfl v; rfl
    exact hcast (by simp [m]) (x (Fin.natAdd U.card r))
  -- Build the affine map prodToP : ((j : Fin R) → Fin (m j) → ℝ) →ᵃ[ℝ] (Fin d → ℝ).
  let prodToP_fun : ((j : Fin R) → Fin (m j) → ℝ) → (Fin d → ℝ) := fun x i =>
    if hiU : i ∈ U then
      getSeg x (eU.symm ⟨i, hiU⟩)
    else
      let r := Classical.choose ((hpart i).resolve_left hiU)
      let hr : i ∈ S r := Classical.choose_spec ((hpart i).resolve_left hiU)
      unref r (eS r |>.symm ⟨i, hr⟩) (getBlk x r ((eS r |>.symm ⟨i, hr⟩).castSucc))
  let prodToP_lin : ((j : Fin R) → Fin (m j) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun v i =>
        if hiU : i ∈ U then
          getSeg v (eU.symm ⟨i, hiU⟩)
        else
          let r := Classical.choose ((hpart i).resolve_left hiU)
          let hr : i ∈ S r := Classical.choose_spec ((hpart i).resolve_left hiU)
          let t := (eS r).symm ⟨i, hr⟩
          if 0 < α r (eS r t).1 then -(getBlk v r t.castSucc) else getBlk v r t.castSucc
      map_add' := fun v w => by
        ext i
        have hseg_add : ∀ k, getSeg (v + w) k = getSeg v k + getSeg w k := by
          intro k; dsimp only [getSeg]
          have hc : ∀ {n : ℕ} (h : n = 1) (a b : Fin n → ℝ),
              (cast (by rw [h]) (a + b) : Fin 1 → ℝ) 0 =
                (cast (by rw [h]) a : Fin 1 → ℝ) 0 + (cast (by rw [h]) b : Fin 1 → ℝ) 0 := by
            rintro _ rfl a b; rfl
          exact hc (by simp [m]) _ _
        have hblk_add : ∀ r t, getBlk (v + w) r t = getBlk v r t + getBlk w r t := by
          intro r t; dsimp only [getBlk]
          have hc : ∀ {n : ℕ} (h : n = sCard r + 1) (a b : Fin n → ℝ),
              (cast (by rw [h]) (a + b) : Fin (sCard r + 1) → ℝ) t =
                (cast (by rw [h]) a : Fin (sCard r + 1) → ℝ) t +
                  (cast (by rw [h]) b : Fin (sCard r + 1) → ℝ) t := by
            rintro _ rfl a b; rfl
          exact hc (by simp [m]) _ _
        simp only [Pi.add_apply]
        split_ifs with hiU hpos
        · exact hseg_add _
        · rw [hblk_add]; ring
        · exact hblk_add _ _
      map_smul' := fun c v => by
        ext i
        have hseg_smul : ∀ k, getSeg (c • v) k = c * getSeg v k := by
          intro k; dsimp only [getSeg]
          have hc : ∀ {n : ℕ} (h : n = 1) (a : Fin n → ℝ),
              (cast (by rw [h]) (c • a) : Fin 1 → ℝ) 0 = c * (cast (by rw [h]) a : Fin 1 → ℝ) 0 := by
            rintro _ rfl a; rfl
          exact hc (by simp [m]) _
        have hblk_smul : ∀ r t, getBlk (c • v) r t = c * getBlk v r t := by
          intro r t; dsimp only [getBlk]
          have hc : ∀ {n : ℕ} (h : n = sCard r + 1) (a : Fin n → ℝ),
              (cast (by rw [h]) (c • a) : Fin (sCard r + 1) → ℝ) t =
                c * (cast (by rw [h]) a : Fin (sCard r + 1) → ℝ) t := by
            rintro _ rfl a; rfl
          exact hc (by simp [m]) _
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs with hiU hpos
        · exact hseg_smul _
        · rw [hblk_smul]; ring
        · exact hblk_smul _ _ }
  let prodToP : ((j : Fin R) → Fin (m j) → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
    { toFun := prodToP_fun
      linear := prodToP_lin
      map_vadd' := fun x v => by
        ext i
        have hseg_add : ∀ k, getSeg (v + x) k = getSeg v k + getSeg x k := by
          intro k; dsimp only [getSeg]
          have hc : ∀ {n : ℕ} (h : n = 1) (a b : Fin n → ℝ),
              (cast (by rw [h]) (a + b) : Fin 1 → ℝ) 0 =
                (cast (by rw [h]) a : Fin 1 → ℝ) 0 + (cast (by rw [h]) b : Fin 1 → ℝ) 0 := by
            rintro _ rfl a b; rfl
          exact hc (by simp [m]) _ _
        have hblk_add : ∀ r t, getBlk (v + x) r t = getBlk v r t + getBlk x r t := by
          intro r t; dsimp only [getBlk]
          have hc : ∀ {n : ℕ} (h : n = sCard r + 1) (a b : Fin n → ℝ),
              (cast (by rw [h]) (a + b) : Fin (sCard r + 1) → ℝ) t =
                (cast (by rw [h]) a : Fin (sCard r + 1) → ℝ) t +
                  (cast (by rw [h]) b : Fin (sCard r + 1) → ℝ) t := by
            rintro _ rfl a b; rfl
          exact hc (by simp [m]) _ _
        simp only [vadd_eq_add, Pi.add_apply, prodToP_fun, prodToP_lin, LinearMap.coe_mk,
          AddHom.coe_mk, unref]
        split_ifs with hiU hpos
        · exact hseg_add _
        · rw [hblk_add]; ring
        · exact hblk_add _ _ }
  -- Clean evaluation formulas for prodToP on U and on S r!
  have hprodToP_U : ∀ x (k : Fin U.card), prodToP x (eU k).1 = getSeg x k := by
    intro x k
    show prodToP_fun x (eU k).1 = getSeg x k
    dsimp only [prodToP_fun]
    rw [dif_pos (eU k).2]
    congr 1
    exact eU.symm_apply_apply k
  have hprodToP_S : ∀ x (r : Fin L.q) (t : Fin (sCard r)),
      prodToP x (eS r t).1 = unref r t (getBlk x r t.castSucc) := by
    intro x r t
    have hiS : (eS r t).1 ∈ S r := (eS r t).2
    have hiU : (eS r t).1 ∉ U := by
      intro hmem
      exact (Finset.mem_filter.mp hiS).2 ((Finset.mem_filter.mp hmem).2 r)
    show prodToP_fun x (eS r t).1 = _
    dsimp only [prodToP_fun]
    rw [dif_neg hiU]
    have hr_eq : Classical.choose ((hpart (eS r t).1).resolve_left hiU) = r := by
      have hspec := Classical.choose_spec ((hpart (eS r t).1).resolve_left hiU)
      exact L.hSupp_disj (eS r t).1 _ r (Finset.mem_filter.mp hspec).2 (Finset.mem_filter.mp hiS).2
    generalize_proofs h1 h2
    have h_heq : ∀ (r' : Fin L.q) (hr' : (eS r t).1 ∈ S r') (heq : r = r'),
        unref r' ((eS r').symm ⟨(eS r t).1, hr'⟩)
          (getBlk x r' ((eS r').symm ⟨(eS r t).1, hr'⟩).castSucc) =
          unref r t (getBlk x r t.castSucc) := by
      rintro r' hr' rfl
      have hts : (eS r).symm ⟨(eS r t).1, hr'⟩ = t := eS r |>.symm_apply_apply t
      rw [hts]
    exact h_heq _ h2 hr_eq.symm
  -- Inverse map P → Set.pi Set.univ F!
  let pToProd : (Fin d → ℝ) → ((j : Fin R) → Fin (m j) → ℝ) := fun y =>
    Fin.addCases (motive := fun j => Fin (m j) → ℝ)
      (fun k => cast (by simp [m]) (fun _ : Fin 1 => y (eU k).1))
      (fun r => cast (by simp [m])
        (Fin.snoc (α := fun _ => ℝ) (fun t : Fin (sCard r) => ref r t (y (eS r t).1)) (L.g r y)))
  have hgetSeg_pToProd : ∀ y k, getSeg (pToProd y) k = y (eU k).1 := by
    intro y k
    dsimp only [getSeg, pToProd]
    rw [Fin.addCases_left]
    have hc : ∀ {n : ℕ} (h : n = 1) (v : Fin 1 → ℝ),
        (cast (by rw [h]) (cast (by rw [h]) v : Fin n → ℝ) : Fin 1 → ℝ) 0 = v 0 := by
      rintro _ rfl v; rfl
    exact hc (by simp [m]) _
  have hgetBlk_pToProd : ∀ y r, getBlk (pToProd y) r =
      Fin.snoc (fun t : Fin (sCard r) => ref r t (y (eS r t).1)) (L.g r y) := by
    intro y r
    dsimp only [getBlk, pToProd]
    rw [Fin.addCases_right]
    have hc : ∀ {n : ℕ} (h : n = sCard r + 1) (v : Fin (sCard r + 1) → ℝ),
        (cast (by rw [h]) (cast (by rw [h]) v : Fin n → ℝ) : Fin (sCard r + 1) → ℝ) = v := by
      rintro _ rfl v; rfl
    exact hc (by simp [m]) _
  have hprodToP_pToProd : ∀ y, prodToP (pToProd y) = y := by
    intro y
    ext i
    rcases hpart i with hiU | ⟨r, hiS⟩
    · have := hprodToP_U (pToProd y) (eU.symm ⟨i, hiU⟩)
      rw [hgetSeg_pToProd] at this
      simpa using this
    · have := hprodToP_S (pToProd y) r ((eS r).symm ⟨i, hiS⟩)
      rw [hgetBlk_pToProd, Fin.snoc_castSucc, hunref_ref] at this
      simpa using this
  have hpToProd_mem : ∀ y ∈ P, pToProd y ∈ Set.pi Set.univ F := by
    intro y hyP j _
    refine Fin.addCases (fun k => ?_) (fun r => ?_) j
    · rw [hF_seg_iff, hgetSeg_pToProd]
      exact (hP_eq ▸ hyP).1 (eU k).1
    · rw [hF_blk_iff, hgetBlk_pToProd]
      refine ⟨fun t => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun t' => ?_) t
        · simp only [Fin.snoc_last]; exact (hP_eq ▸ hyP).2 r
        · simp only [Fin.snoc_castSucc]
          have hI := (hP_eq ▸ hyP).1 (eS r t').1
          exact (hunref_Icc r t' (ref r t' (y (eS r t').1))).mpr (by rwa [hunref_ref])
      · rw [hhyper_iff]
        simp only [Fin.snoc_last, Fin.snoc_castSucc, hunref_ref]
        rw [hg_eval r y, hsum_eS r (fun i => α r i * y i)]
  have hprodToP_mem : ∀ x ∈ Set.pi Set.univ F, prodToP x ∈ P := by
    intro x hx
    rw [hP_eq]
    refine ⟨fun i => ?_, fun r => ?_⟩
    · rcases hpart i with hiU | ⟨r, hiS⟩
      · have h1 := hprodToP_U x (eU.symm ⟨i, hiU⟩)
        have h1' : prodToP x i = getSeg x (eU.symm ⟨i, hiU⟩) := by
          simpa [Equiv.apply_symm_apply] using h1
        have h2 : getSeg x (eU.symm ⟨i, hiU⟩) ∈ Set.Icc (0 : ℝ) 1 :=
          (hF_seg_iff x _).mp (hx _ (Set.mem_univ _))
        rwa [h1']
      · have h1 := hprodToP_S x r ((eS r).symm ⟨i, hiS⟩)
        have h1' : prodToP x i = unref r ((eS r).symm ⟨i, hiS⟩) (getBlk x r ((eS r).symm ⟨i, hiS⟩).castSucc) := by
          simpa [Equiv.apply_symm_apply] using h1
        have h2 : getBlk x r ∈ HBlock r := (hF_blk_iff x r).mp (hx _ (Set.mem_univ _))
        have h3 := (hunref_Icc r ((eS r).symm ⟨i, hiS⟩)
          (getBlk x r ((eS r).symm ⟨i, hiS⟩).castSucc)).mp (h2.1 ((eS r).symm ⟨i, hiS⟩).castSucc)
        rwa [h1']
    · have h2 : getBlk x r ∈ HBlock r := (hF_blk_iff x r).mp (hx _ (Set.mem_univ _))
      have hlast : getBlk x r (Fin.last (sCard r)) = L.g r (prodToP x) := by
        rw [(hhyper_iff r (getBlk x r)).mp h2.2, hg_eval r (prodToP x),
          hsum_eS r (fun i => α r i * prodToP x i)]
        congr 1
        exact Finset.sum_congr rfl fun t _ => by rw [hprodToP_S x r t]
      rw [← hlast]
      exact h2.1 (Fin.last (sCard r))
  have hprodToP_img : prodToP '' Set.pi Set.univ F = P := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hprodToP_mem x hx
    · intro hy; exact ⟨pToProd y, hpToProd_mem y hy, hprodToP_pToProd y⟩
  -- Nonemptiness of each factor F j (from 0 ∈ P → pToProd 0 ∈ Set.pi Set.univ F).
  have h0P : (0 : Fin d → ℝ) ∈ P := by
    rw [hP_eq]
    exact ⟨fun _ => ⟨le_rfl, zero_le_one⟩,
      fun r => ⟨le_of_lt (L.hg_zero r).1, le_of_lt (L.hg_zero r).2⟩⟩
  have hF_ne : ∀ j, (F j).Nonempty :=
    fun j => ⟨pToProd 0 j, hpToProd_mem 0 h0P j (Set.mem_univ j)⟩
  -- Injectivity of prodToP on affineSpan ℝ (Set.pi Set.univ F)!
  have hprodToP_inj : Set.InjOn prodToP (affineSpan ℝ (Set.pi Set.univ F)) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hx₁' : x₁ ∈ (affineSpan ℝ (Set.pi Set.univ F) : Set _) := hx₁
    have hx₂' : x₂ ∈ (affineSpan ℝ (Set.pi Set.univ F) : Set _) := hx₂
    rw [affineSpan_univ_pi hF_ne] at hx₁' hx₂'
    funext j
    refine Fin.addCases (fun k => ?_) (fun r => ?_) j
    · -- Segment coordinate: determined by prodToP x (eU k).
      ext idx
      have h1 := hprodToP_U x₁ k
      have h2 := hprodToP_U x₂ k
      have hseg : getSeg x₁ k = getSeg x₂ k := by rw [← h1, ← h2, hEq]
      dsimp only [getSeg] at hseg
      have hc : ∀ {n : ℕ} (h : n = 1) (a b : Fin n → ℝ) (i : Fin n),
          (cast (by rw [h]) a : Fin 1 → ℝ) 0 = (cast (by rw [h]) b : Fin 1 → ℝ) 0 → a i = b i := by
        rintro _ rfl a b i hab
        have : i = 0 := Fin.eq_zero i
        subst this; exact hab
      exact hc (by simp [m]) _ _ idx hseg
    · -- Block coordinate: first sCard r coords agree from hprodToP_S; last coord agrees from hyperplane equation!
      ext idx
      have hblk_eq : getBlk x₁ r = getBlk x₂ r := by
        have hprev : ∀ t : Fin (sCard r), getBlk x₁ r t.castSucc = getBlk x₂ r t.castSucc := by
          intro t
          have h1 := hprodToP_S x₁ r t
          have h2 := hprodToP_S x₂ r t
          have h3 : unref r t (getBlk x₁ r t.castSucc) = unref r t (getBlk x₂ r t.castSucc) := by
            rw [← h1, ← h2, hEq]
          have := congrArg (ref r t) h3
          rwa [href_unref, href_unref] at this
        -- Both getBlk x₁ r and getBlk x₂ r lie in the affine hyperplane {w | ∑ aBlock r t * w t = cBlock r}!
        have hmem_hyp : ∀ x, x (Fin.natAdd U.card r) ∈ affineSpan ℝ (F (Fin.natAdd U.card r)) →
            ∑ t : Fin (sCard r + 1), aBlock r t * getBlk x r t = cBlock r := by
          intro x hx_sp
          let H_aff : AffineSubspace ℝ (Fin (sCard r + 1) → ℝ) :=
            { carrier := {w | ∑ t, aBlock r t * w t = cBlock r}
              smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by
                simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
                  Pi.sub_apply, smul_eq_mul] at hp₁ hp₂ hp₃ ⊢
                have : ∑ t, aBlock r t * (c * (p₁ t - p₂ t) + p₃ t) =
                    c * (∑ t, aBlock r t * p₁ t - ∑ t, aBlock r t * p₂ t) + ∑ t, aBlock r t * p₃ t := by
                  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
                    Finset.mul_sum]
                  congr 1
                  refine Finset.sum_congr rfl fun t _ => ?_; ring
                rw [this, hp₁, hp₂, hp₃]; ring }
          have hsub : HBlock r ⊆ (H_aff : Set _) := fun w hw => hw.2
          have hspan_le : affineSpan ℝ (HBlock r) ≤ H_aff := affineSpan_le.mpr hsub
          have hget_span : getBlk x r ∈ affineSpan ℝ (HBlock r) := by
            dsimp only [getBlk]
            have hcast : ∀ {n : ℕ} (h : n = sCard r + 1) (v : Fin n → ℝ),
                v ∈ affineSpan ℝ (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) →
                  (cast (by rw [h]) v : Fin (sCard r + 1) → ℝ) ∈ affineSpan ℝ (HBlock r) := by
              rintro _ rfl v hv; exact hv
            have hx' : x (Fin.natAdd U.card r) ∈
                affineSpan ℝ (cast (by simp [m]) (HBlock r) : Set (Fin (m (Fin.natAdd U.card r)) → ℝ)) := by
              simpa [F] using hx_sp
            exact hcast (by simp [m]) _ hx'
          exact hspan_le hget_span
        have hsum1 := hmem_hyp x₁ (hx₁' _ (Set.mem_univ _))
        have hsum2 := hmem_hyp x₂ (hx₂' _ (Set.mem_univ _))
        have hlast : getBlk x₁ r (Fin.last (sCard r)) = getBlk x₂ r (Fin.last (sCard r)) := by
          rw [(hhyper_iff r _).mp hsum1, (hhyper_iff r _).mp hsum2]
          congr 1
          exact Finset.sum_congr rfl fun t _ => by rw [hprev t]
        ext t
        refine Fin.lastCases hlast hprev t
      dsimp only [getBlk] at hblk_eq
      have hc : ∀ {n : ℕ} (h : n = sCard r + 1) (a b : Fin n → ℝ) (i : Fin n),
          (cast (by rw [h]) a : Fin (sCard r + 1) → ℝ) = (cast (by rw [h]) b : Fin (sCard r + 1) → ℝ) →
            a i = b i := by
        rintro _ rfl a b i hab; exact congrFun hab i
      exact hc (by simp [m]) _ _ idx hblk_eq
  -- Endpoint attainment for every HBlock r!
  have hHBlock_end : ∀ r : Fin L.q, AttainsEndpoints (HBlock r) := by
    intro r t
    refine Fin.lastCases ?_ (fun t' => ?_) t
    · -- Last coordinate is g r y; attains 0 and 1 by L.hg_range r.
      have h0 : (0 : ℝ) ∈ L.g r '' P := (L.hg_range r).symm ▸ ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ L.g r '' P := (L.hg_range r).symm ▸ ⟨zero_le_one, le_rfl⟩
      rcases h0 with ⟨y₀, hy₀, hgy₀⟩
      rcases h1 with ⟨y₁, hy₁, hgy₁⟩
      refine ⟨⟨getBlk (pToProd y₀) r, (hF_blk_iff _ r).mp (hpToProd_mem y₀ hy₀ _ (Set.mem_univ _)), ?_⟩,
        ⟨getBlk (pToProd y₁) r, (hF_blk_iff _ r).mp (hpToProd_mem y₁ hy₁ _ (Set.mem_univ _)), ?_⟩⟩
      · rw [hgetBlk_pToProd, Fin.snoc_last]; exact hgy₀
      · rw [hgetBlk_pToProd, Fin.snoc_last]; exact hgy₁
    · -- Coordinate t'.castSucc is ref r t' (y (eS r t').1); attains 0 and 1 by L.hy_range.
      have h0 : (0 : ℝ) ∈ (fun y : Fin d → ℝ => y (eS r t').1) '' P :=
        (L.hy_range _).symm ▸ ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ (fun y : Fin d → ℝ => y (eS r t').1) '' P :=
        (L.hy_range _).symm ▸ ⟨zero_le_one, le_rfl⟩
      rcases h0 with ⟨y₀, hy₀, hiy₀⟩
      rcases h1 with ⟨y₁, hy₁, hiy₁⟩
      dsimp only at hiy₀ hiy₁
      by_cases hpos : 0 < α r (eS r t').1
      · refine ⟨⟨getBlk (pToProd y₁) r, (hF_blk_iff _ r).mp (hpToProd_mem y₁ hy₁ _ (Set.mem_univ _)), ?_⟩,
          ⟨getBlk (pToProd y₀) r, (hF_blk_iff _ r).mp (hpToProd_mem y₀ hy₀ _ (Set.mem_univ _)), ?_⟩⟩
        · rw [hgetBlk_pToProd, Fin.snoc_castSucc]; simp [ref, hpos, hiy₁]
        · rw [hgetBlk_pToProd, Fin.snoc_castSucc]; simp [ref, hpos, hiy₀]
      · refine ⟨⟨getBlk (pToProd y₀) r, (hF_blk_iff _ r).mp (hpToProd_mem y₀ hy₀ _ (Set.mem_univ _)), ?_⟩,
          ⟨getBlk (pToProd y₁) r, (hF_blk_iff _ r).mp (hpToProd_mem y₁ hy₁ _ (Set.mem_univ _)), ?_⟩⟩
        · rw [hgetBlk_pToProd, Fin.snoc_castSucc]; simp [ref, hpos, hiy₀]
        · rw [hgetBlk_pToProd, Fin.snoc_castSucc]; simp [ref, hpos, hiy₁]
  -- Each factor satisfies IsSectionOrSegment!
  have hF_sec : ∀ j : Fin R, IsSectionOrSegment (F j) := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun r => ?_) j
    · left
      have hm1 : m (Fin.castAdd L.q k) = 1 := by simp [m]
      refine ⟨hm1, ?_⟩
      have hc : ∀ {n : ℕ} (h : n = 1),
          (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ)) = unitCube n := by
        rintro _ rfl; rfl
      simpa [F] using hc hm1
    · right
      have hmr : m (Fin.natAdd U.card r) = sCard r + 1 := by simp [m]
      have hsc : 2 ≤ sCard r := L.hSupp_card r
      have hc : ∀ {n : ℕ} (h : n = sCard r + 1),
          IsAdmissibleHyperplaneSection (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) := by
        rintro _ rfl
        exact ⟨by omega, aBlock r, cBlock r, haBlock_pos r, rfl, hHBlock_end r⟩
      simpa [F] using hc hmr
  -- Per-factor illumination bound & parallelotope characterization via Theorem 1.1!
  have hF_bound : ∀ j : Fin R, illuminationNumber (F j) ≤ 2 ^ (affineDim (F j)) ∧
      (illuminationNumber (F j) = 2 ^ (affineDim (F j)) ↔ IsParallelotope (F j)) := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun r => ?_) j
    · -- Segment unitCube 1.
      have hm1 : m (Fin.castAdd L.q k) = 1 := by simp [m]
      have hc : ∀ {n : ℕ} (h : n = 1),
          illuminationNumber (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ)) ≤
            2 ^ affineDim (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ)) ∧
          (illuminationNumber (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ)) =
            2 ^ affineDim (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ)) ↔
            IsParallelotope (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ))) := by
        rintro _ rfl
        simp only [cast_eq]
        rw [affineDim_unitCube, illuminationNumber_unitCube]
        exact ⟨le_rfl, ⟨fun _ => isParallelotope_unitCube 1, fun _ => rfl⟩⟩
      simpa [F] using hc hm1
    · -- Block HBlock r: affinely equivalent to B_r = {y : Fin (sCard r) → ℝ | y ∈ [0,1]^k ∧ h_r y ∈ [0,1]}!
      have hmr : m (Fin.natAdd U.card r) = sCard r + 1 := by simp [m]
      have hsc : 2 ≤ sCard r := L.hSupp_card r
      have hHBlock_bound : illuminationNumber (HBlock r) ≤ 2 ^ affineDim (HBlock r) ∧
          (illuminationNumber (HBlock r) = 2 ^ affineDim (HBlock r) ↔ IsParallelotope (HBlock r)) := by
        let h_r : (Fin (sCard r) → ℝ) →ᵃ[ℝ] ℝ :=
          { toFun := fun z => L.g r 0 + ∑ t : Fin (sCard r), α r (eS r t).1 * z t
            linear :=
              { toFun := fun z => ∑ t : Fin (sCard r), α r (eS r t).1 * z t
                map_add' := fun z₁ z₂ => by simp [mul_add, Finset.sum_add_distrib]
                map_smul' := fun c z => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun t _ => by ring }
            map_vadd' := fun z v => by
              simp only [vadd_eq_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, mul_add,
                Finset.sum_add_distrib]
              ring }
        let B_r : Set (Fin (sCard r) → ℝ) :=
          {z | (∀ t, z t ∈ Set.Icc (0 : ℝ) 1) ∧ h_r z ∈ Set.Icc (0 : ℝ) 1}
        -- B_r is the projection of P onto S r!
        let proj_r : (Fin d → ℝ) →ᵃ[ℝ] (Fin (sCard r) → ℝ) :=
          (LinearMap.pi fun t : Fin (sCard r) =>
            LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (eS r t).1).toAffineMap
        have hB_eq_proj : B_r = proj_r '' P := by
          ext z
          constructor
          · intro hz
            -- Lift z by placing 0 outside S r!
            let y : Fin d → ℝ := fun i =>
              if hi : i ∈ S r then z ((eS r).symm ⟨i, hi⟩) else 0
            have hyP : y ∈ P := by
              rw [hP_eq]
              refine ⟨fun i => ?_, fun r' => ?_⟩
              · dsimp only [y]; split_ifs with hi
                · exact hz.1 _
                · exact ⟨le_rfl, zero_le_one⟩
              · rw [hg_eval r' y]
                by_cases hrr' : r' = r
                · subst hrr'
                  rw [hsum_eS r' (fun i => α r' i * y i)]
                  have hsum : (∑ t : Fin (sCard r'), α r' (eS r' t).1 * y (eS r' t).1) =
                      ∑ t : Fin (sCard r'), α r' (eS r' t).1 * z t :=
                    Finset.sum_congr rfl fun t _ => by simp [y, (eS r' t).2]
                  rw [hsum]; exact hz.2
                · have hsum0 : ∑ i ∈ S r', α r' i * y i = 0 := by
                    refine Finset.sum_eq_zero fun i hi => ?_
                    have hnot : i ∉ S r := fun hmem =>
                      hrr' (L.hSupp_disj i r' r (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hmem).2)
                    simp [y, hnot]
                  rw [hsum0, add_zero]
                  exact ⟨le_of_lt (L.hg_zero r').1, le_of_lt (L.hg_zero r').2⟩
            refine ⟨y, hyP, ?_⟩
            ext t; simp [proj_r, y, (eS r t).2]
          · rintro ⟨y, hyP, rfl⟩
            refine ⟨fun t => (hP_eq ▸ hyP).1 (eS r t).1, ?_⟩
            have hval : h_r (proj_r y) = L.g r y := by
              rw [hg_eval r y, hsum_eS r (fun i => α r i * y i)]
              rfl
            rw [hval]; exact (hP_eq ▸ hyP).2 r
        have hB_poly : IsPolytope B_r := by
          rcases L.hP_poly with ⟨S_P, hS_P⟩
          refine ⟨S_P.image proj_r, ?_⟩
          have hP_hull : P = convexHull ℝ (S_P : Set (Fin d → ℝ)) := hS_P
          rw [hB_eq_proj, hP_hull, AffineMap.image_convexHull]
          simp [Finset.coe_image]
        -- B_r contains [0, ε]^(sCard r) for small ε > 0, so affineDim B_r = sCard r.
        have hB_dim : affineDim B_r = sCard r := by
          have h0B : (0 : Fin (sCard r) → ℝ) ∈ B_r :=
            ⟨fun _ => ⟨le_rfl, zero_le_one⟩,
              by simpa [h_r] using ⟨le_of_lt (L.hg_zero r).1, le_of_lt (L.hg_zero r).2⟩⟩
          have hspan_top : vectorSpan ℝ B_r = ⊤ := by
            rw [eq_top_iff]
            intro v _
            have hv : v = ∑ t : Fin (sCard r), v t • (Pi.single t (1 : ℝ) : Fin (sCard r) → ℝ) := by
              ext t; simp [Finset.sum_apply, Pi.single_apply]
            rw [hv]
            refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
            let ε : ℝ := min (1 / 2) (min (L.g r 0) (1 - L.g r 0) / (|α r (eS r t).1| + 1))
            have hε_pos : 0 < ε :=
              lt_min (by norm_num) (div_pos (lt_min (L.hg_zero r).1 (sub_pos.mpr (L.hg_zero r).2)) (by positivity))
            have hεB : ε • (Pi.single t (1 : ℝ) : Fin (sCard r) → ℝ) ∈ B_r := by
              refine ⟨fun s => ?_, ?_⟩
              · by_cases hst : s = t
                · subst hst
                  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Set.mem_Icc]
                  exact ⟨le_of_lt hε_pos, le_trans (min_le_left _ _) (by norm_num)⟩
                · simp [Pi.single_eq_of_ne hst]
              · have hval : h_r (ε • Pi.single t 1) = L.g r 0 + α r (eS r t).1 * ε := by
                  dsimp only [h_r, AffineMap.coe_mk]
                  congr 1
                  rw [Finset.sum_eq_single t (fun s _ hst => by simp [Pi.single_eq_of_ne hst])
                    (fun h => absurd (Finset.mem_univ t) h)]
                  simp
                have hstep : |α r (eS r t).1 * ε| ≤ min (L.g r 0) (1 - L.g r 0) := by
                  rw [abs_mul, abs_of_pos hε_pos]
                  have hle : ε ≤ min (L.g r 0) (1 - L.g r 0) / (|α r (eS r t).1| + 1) := min_le_right _ _
                  have hden : (|α r (eS r t).1| + 1 : ℝ) ≠ 0 := by positivity
                  have h1 : |α r (eS r t).1| * ε ≤ (|α r (eS r t).1| + 1) *
                      (min (L.g r 0) (1 - L.g r 0) / (|α r (eS r t).1| + 1)) := by
                    nlinarith [hε_pos, abs_nonneg (α r (eS r t).1)]
                  rwa [mul_div_cancel₀ _ hden] at h1
                have hm1 := (abs_le.mp (le_trans hstep (min_le_left _ _)))
                have hm2 := (abs_le.mp (le_trans hstep (min_le_right _ _)))
                rw [hval]; exact ⟨by linarith, by linarith⟩
            have hmem : ε • (Pi.single t (1 : ℝ)) - 0 ∈ vectorSpan ℝ B_r :=
              vsub_mem_vectorSpan ℝ hεB h0B
            rw [sub_zero] at hmem
            have := (vectorSpan ℝ B_r).smul_mem ε⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hε_pos), one_smul] at this
          unfold affineDim
          rw [hspan_top, finrank_top, Module.finrank_fin_fun]
        have hh_r_ne : h_r.linear ≠ 0 := by
          intro h0
          let t0 : Fin (sCard r) := ⟨0, by omega⟩
          have := LinearMap.congr_fun h0 (Pi.single t0 1)
          simp only [h_r, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at this
          rw [Finset.sum_eq_single t0 (fun s _ hst => by simp [Pi.single_eq_of_ne hst])
            (fun h => absurd (Finset.mem_univ t0) h)] at this
          simp only [Pi.single_eq_same, mul_one] at this
          exact (Finset.mem_filter.mp (eS r t0).2).2 this
        have hB_dirs : (facetDirections B_r).ncard ≤ affineDim B_r + 2 := by
          rw [hB_dim]
          exact le_trans (facetDirections_singleSlab_le (by omega) hh_r_ne hB_poly hB_dim rfl) (by omega)
        have h11 := theorem_1_1_proof B_r hB_poly (by omega) hB_dirs
        -- Now transfer from B_r to HBlock r along the injective affine map z ↦ (ref z, h_r z)!
        let emb_r : (Fin (sCard r) → ℝ) →ᵃ[ℝ] (Fin (sCard r + 1) → ℝ) :=
          { toFun := fun z => Fin.snoc (fun t => ref r t (z t)) (h_r z)
            linear :=
              { toFun := fun v => Fin.snoc
                  (fun t => if 0 < α r (eS r t).1 then -v t else v t) (h_r.linear v)
                map_add' := fun v w => by
                  ext t
                  refine Fin.lastCases ?_ (fun t' => ?_) t
                  · simp [map_add]
                  · simp only [Fin.snoc_castSucc, Pi.add_apply]
                    split_ifs <;> ring
                map_smul' := fun c v => by
                  ext t
                  refine Fin.lastCases ?_ (fun t' => ?_) t
                  · simp [map_smul]
                  · simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                    split_ifs <;> ring }
            map_vadd' := fun z v => by
              ext t
              refine Fin.lastCases ?_ (fun t' => ?_) t
              · simp only [vadd_eq_add, Fin.snoc_last, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
                have := h_r.map_vadd z v
                simpa [vadd_eq_add] using this
              · simp only [vadd_eq_add, Fin.snoc_castSucc, Pi.add_apply, LinearMap.coe_mk,
                  AddHom.coe_mk, ref]
                split_ifs <;> ring }
        have hemb_inj : Function.Injective emb_r := by
          intro z₁ z₂ hEq
          ext t
          have h1 := congrFun hEq t.castSucc
          simp only [emb_r, AffineMap.coe_mk, Fin.snoc_castSucc] at h1
          have := congrArg (unref r t) h1
          rwa [hunref_ref, hunref_ref] at this
        have hemb_img : emb_r '' B_r = HBlock r := by
          ext w
          constructor
          · rintro ⟨z, hz, rfl⟩
            refine ⟨fun t => ?_, ?_⟩
            · refine Fin.lastCases ?_ (fun t' => ?_) t
              · simp only [emb_r, AffineMap.coe_mk, Fin.snoc_last]; exact hz.2
              · simp only [emb_r, AffineMap.coe_mk, Fin.snoc_castSucc]
                exact (hunref_Icc r t' _).mpr (by rw [hunref_ref]; exact hz.1 t')
            · rw [hhyper_iff]
              simp only [emb_r, AffineMap.coe_mk, Fin.snoc_last, Fin.snoc_castSucc, hunref_ref, h_r]
          · intro hw
            let z : Fin (sCard r) → ℝ := fun t => unref r t (w t.castSucc)
            have hzB : z ∈ B_r := by
              refine ⟨fun t => (hunref_Icc r t _).mp (hw.1 t.castSucc), ?_⟩
              have hlast := (hhyper_iff r w).mp hw.2
              show L.g r 0 + ∑ t, α r (eS r t).1 * z t ∈ Set.Icc (0 : ℝ) 1
              rw [← hlast]
              exact hw.1 (Fin.last (sCard r))
            refine ⟨z, hzB, ?_⟩
            ext t
            refine Fin.lastCases ?_ (fun t' => ?_) t
            · simp only [emb_r, AffineMap.coe_mk, Fin.snoc_last]
              exact ((hhyper_iff r w).mp hw.2).symm
            · simp only [emb_r, AffineMap.coe_mk, Fin.snoc_castSucc, z, href_unref]
        have hdim_eq : affineDim (HBlock r) = affineDim B_r := by
          rw [← hemb_img, affineDim_image_of_injOn emb_r hemb_inj.injOn]
        have hill_eq : illuminationNumber (HBlock r) = illuminationNumber B_r := by
          rw [← hemb_img, illuminationNumber_image_of_injOn emb_r hemb_inj.injOn]
        have hpar_iff : IsParallelotope (HBlock r) ↔ IsParallelotope B_r := by
          rw [← hemb_img]
          exact isParallelotope_image_of_injOn emb_r hemb_inj.injOn
        rw [hdim_eq, hill_eq, hpar_iff]
        exact h11
      have hc : ∀ {n : ℕ} (h : n = sCard r + 1),
          illuminationNumber (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) ≤
            2 ^ affineDim (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) ∧
          (illuminationNumber (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) =
            2 ^ affineDim (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) ↔
            IsParallelotope (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ))) := by
        rintro _ rfl; exact hHBlock_bound
      simpa [F] using hc hmr
  -- Global simplicity → every block is a uniform simple section!
  have hF_global : (∀ y, IsVertex P y → IsSimpleVertex P y) →
      ∀ j : Fin R, IsUniformSectionOrSegment (F j) := by
    intro hP_simple j
    refine Fin.addCases (fun k => ?_) (fun r => ?_) j
    · left
      have hm1 : m (Fin.castAdd L.q k) = 1 := by simp [m]
      refine ⟨hm1, ?_⟩
      have hc : ∀ {n : ℕ} (h : n = 1),
          (cast (by rw [h]) (unitCube 1) : Set (Fin n → ℝ)) = unitCube n := by
        rintro _ rfl; rfl
      simpa [F] using hc hm1
    · right
      have hmr : m (Fin.natAdd U.card r) = sCard r + 1 := by simp [m]
      have hsc : 2 ≤ sCard r := L.hSupp_card r
      -- Helper: lifting any vertex w of HBlock r (with 0s outside S r) gives a vertex y_lift w of P!
      let yLift : (Fin (sCard r + 1) → ℝ) → (Fin d → ℝ) := fun w i =>
        if hi : i ∈ S r then unref r ((eS r).symm ⟨i, hi⟩) (w ((eS r).symm ⟨i, hi⟩).castSucc) else 0
      have hyLift_mem : ∀ w ∈ HBlock r, yLift w ∈ P := by
        intro w hw
        rw [hP_eq]
        refine ⟨fun i => ?_, fun r' => ?_⟩
        · dsimp only [yLift]; split_ifs with hi
          · exact (hunref_Icc r _ _).mp (hw.1 _)
          · exact ⟨le_rfl, zero_le_one⟩
        · rw [hg_eval r' (yLift w)]
          by_cases hrr' : r' = r
          · subst hrr'
            rw [hsum_eS r' (fun i => α r' i * yLift w i)]
            have hsum : (∑ t : Fin (sCard r'), α r' (eS r' t).1 * yLift w (eS r' t).1) =
                ∑ t : Fin (sCard r'), α r' (eS r' t).1 * unref r' t (w t.castSucc) :=
              Finset.sum_congr rfl fun t _ => by simp [yLift, (eS r' t).2]
            rw [hsum, ← (hhyper_iff r' w).mp hw.2]
            exact hw.1 (Fin.last (sCard r'))
          · have hsum0 : ∑ i ∈ S r', α r' i * yLift w i = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hnot : i ∉ S r := fun hmem =>
                hrr' (L.hSupp_disj i r' r (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hmem).2)
              simp [yLift, hnot]
            rw [hsum0, add_zero]
            exact ⟨le_of_lt (L.hg_zero r').1, le_of_lt (L.hg_zero r').2⟩
      have hyLift_g : ∀ w ∈ HBlock r, L.g r (yLift w) = w (Fin.last (sCard r)) := by
        intro w hw
        rw [hg_eval r (yLift w), hsum_eS r (fun i => α r i * yLift w i)]
        have hsum : (∑ t : Fin (sCard r), α r (eS r t).1 * yLift w (eS r t).1) =
            ∑ t : Fin (sCard r), α r (eS r t).1 * unref r t (w t.castSucc) :=
          Finset.sum_congr rfl fun t _ => by simp [yLift, (eS r t).2]
        rw [hsum]
        exact ((hhyper_iff r w).mp hw.2).symm
      have hyLift_vert : ∀ w, IsVertex (HBlock r) w → IsVertex P (yLift w) := by
        intro w hw
        refine ⟨hyLift_mem w hw.1, ?_⟩
        rintro y₁ hy₁ y₂ hy₂ ⟨a, b, ha, hb, hab, heq⟩
        -- Project y₁ and y₂ to HBlock r via getBlk (pToProd y₁) r and getBlk (pToProd y₂) r!
        let w₁ := getBlk (pToProd y₁) r
        let w₂ := getBlk (pToProd y₂) r
        have hw₁ : w₁ ∈ HBlock r := (hF_blk_iff _ r).mp (hpToProd_mem y₁ hy₁ _ (Set.mem_univ _))
        have hw₂ : w₂ ∈ HBlock r := (hF_blk_iff _ r).mp (hpToProd_mem y₂ hy₂ _ (Set.mem_univ _))
        have hw_comb : a • w₁ + b • w₂ = w := by
          ext t
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · simp only [w₁, w₂, hgetBlk_pToProd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Fin.snoc_last]
            have hg_comb : L.g r (a • y₁ + b • y₂) = a * L.g r y₁ + b * L.g r y₂ :=
              affineMap_convex_comb (L.g r) y₁ y₂ hab
            rw [← hg_comb, heq, hyLift_g w hw.1]
          · simp only [w₁, w₂, hgetBlk_pToProd, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Fin.snoc_castSucc, ref]
            have hi := congrFun heq (eS r t').1
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yLift, (eS r t').2, ↓reduceDIte,
              Subtype.coe_eta, Equiv.symm_apply_apply, unref] at hi
            split_ifs at hi ⊢ <;> linarith
        have hw_eq := hw.2 hw₁ hw₂ ⟨a, b, ha, hb, hab, hw_comb⟩
        ext i
        by_cases hi : i ∈ S r
        · have ht := congrFun hw_eq ((eS r).symm ⟨i, hi⟩).castSucc
          simp only [w₁, hgetBlk_pToProd, Fin.snoc_castSucc] at ht
          have := congrArg (unref r ((eS r).symm ⟨i, hi⟩)) ht
          rw [hunref_ref] at this
          simpa [yLift, hi] using this
        · have hi0 := congrFun heq i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, yLift, hi, ↓reduceDIte] at hi0
          have hy1_nn := ((hP_eq ▸ hy₁).1 i).1
          have hy2_nn := ((hP_eq ▸ hy₂).1 i).1
          simp only [yLift, hi, ↓reduceDIte]
          nlinarith
      -- Property 1: No binary point on HBlock r!
      have hNoBin : ∀ v : Fin (sCard r + 1) → Bool, cubeCornerWeight (aBlock r) v ≠ cBlock r := by
        intro v hvc
        let w : Fin (sCard r + 1) → ℝ := cornerVec v
        have hw_mem : w ∈ HBlock r := ⟨cornerVec_mem_unitCube v, hvc⟩
        have hw_vert : IsVertex (HBlock r) w := by
          refine ⟨hw_mem, ?_⟩
          intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩
          ext t
          have ht := congrFun heq t
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, cornerVec] at ht ⊢
          have hx1 := hx₁.1 t; have hx2 := hx₂.1 t
          cases hv : v t <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
            nlinarith [hx1.1, hx1.2, hx2.1, hx2.2]
        let y := yLift w
        have hy_simple : IsSimpleVertex P y := hP_simple y (hyLift_vert w hw_vert)
        -- Count d + 1 distinct facets of P containing y:
        -- 1 facet for each i ∉ S r ({z i = 0}), 1 for each i ∈ S r ({z i = 0} or {z i = 1}),
        -- and 1 for g r ({g r z = 0} or {g r z = 1})!
        let F_i : Fin d → Set (Fin d → ℝ) := fun i =>
          if y i = 0 then {z ∈ P | z i = 0} else {z ∈ P | z i = 1}
        let F_g : Set (Fin d → ℝ) :=
          if L.g r y = 0 then {z ∈ P | L.g r z = 0} else {z ∈ P | L.g r z = 1}
        have hFi_spec : ∀ i : Fin d, IsFacet P (F_i i) ∧ y ∈ F_i i ∧
            vectorSpan ℝ (F_i i) = LinearMap.ker (LinearMap.proj i) := by
          intro i
          have hy01 : y i = 0 ∨ y i = 1 := by
            dsimp only [y, yLift]
            split_ifs with hi
            · dsimp only [unref, w, cornerVec]
              cases v ((eS r).symm ⟨i, hi⟩).castSucc <;> split_ifs <;> simp
            · left; rfl
          dsimp only [F_i]
          rcases hy01 with h0 | h1
          · simp only [h0, ↓reduceIte]; exact ⟨L.hFacet_coord0 i, ⟨hy_simple.1.1, h0⟩, L.hDir_coord0 i⟩
          · have hne0 : y i ≠ 0 := by linarith
            simp only [hne0, ↓reduceIte]; exact ⟨L.hFacet_coord1 i, ⟨hy_simple.1.1, h1⟩, L.hDir_coord1 i⟩
        have hFg_spec : IsFacet P F_g ∧ y ∈ F_g ∧ vectorSpan ℝ F_g = LinearMap.ker (L.g r).linear := by
          have hg01 : L.g r y = 0 ∨ L.g r y = 1 := by
            rw [hyLift_g w hw_mem]
            dsimp only [w, cornerVec]
            cases v (Fin.last (sCard r)) <;> simp
          dsimp only [F_g]
          rcases hg01 with h0 | h1
          · simp only [h0, ↓reduceIte]; exact ⟨L.hFacet_extra0 r, ⟨hy_simple.1.1, h0⟩, L.hDir_extra0 r⟩
          · have hne0 : L.g r y ≠ 0 := by linarith
            simp only [hne0, ↓reduceIte]; exact ⟨L.hFacet_extra1 r, ⟨hy_simple.1.1, h1⟩, L.hDir_extra1 r⟩
        let S_facets : Finset (Set (Fin d → ℝ)) := insert F_g (Finset.univ.image F_i)
        have hFg_not : F_g ∉ Finset.univ.image F_i := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨i, _, hEq⟩
          have hdir := congrArg (vectorSpan ℝ) hEq
          rw [(hFi_spec i).2.2, hFg_spec.2.2] at hdir
          exact L.hDir_coord_ne_extra i r hdir
        have hS_card : S_facets.card = d + 1 := by
          rw [Finset.card_insert_of_notMem hFg_not, Finset.card_image_of_injective]
          · simp
          · intro i₁ i₂ hEq
            have hdir := congrArg (vectorSpan ℝ) hEq
            rw [(hFi_spec i₁).2.2, (hFi_spec i₂).2.2] at hdir
            exact ker_proj_injective hdir
        have hS_sub : (S_facets : Set (Set (Fin d → ℝ))) ⊆ {S | IsFacet P S ∧ y ∈ S} := by
          intro S hS
          simp only [S_facets, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
            Finset.mem_image, Finset.mem_univ, true_and] at hS
          rcases hS with rfl | ⟨i, rfl⟩
          · exact ⟨hFg_spec.1, hFg_spec.2.1⟩
          · exact ⟨(hFi_spec i).1, (hFi_spec i).2.1⟩
        have hle := Set.ncard_le_ncard hS_sub ((finite_facets L.hP_poly).subset fun _ h => h.1)
        rw [Set.ncard_coe_finset, hS_card, hy_simple.2, L.hP_dim] at hle
        omega
      -- Property 2: Constant-crossing property along every coordinate t of HBlock r!
      have hConstCross : ∀ (t : Fin (sCard r + 1)) (u₁ u₂ : Fin (sCard r + 1) → Bool),
          IsCrossingEdge (aBlock r) (cBlock r) u₁ (Function.update u₁ t true) →
          IsCrossingEdge (aBlock r) (cBlock r) u₂ (Function.update u₂ t true) →
          cubeCornerWeight (aBlock r) u₁ = cubeCornerWeight (aBlock r) u₂ := by
        intro t u₁ u₂ hc₁ hc₂
        -- Build the intersection vertex p(u, t) ∈ HBlock r for any crossing edge along t!
        have hmk_vert : ∀ u, IsCrossingEdge (aBlock r) (cBlock r) u (Function.update u t true) →
            ∃ p : Fin (sCard r + 1) → ℝ, IsVertex (HBlock r) p ∧
              p t = (cBlock r - cubeCornerWeight (aBlock r) u) / aBlock r t ∧
              0 < p t ∧ p t < 1 := by
          intro u ⟨⟨t', ht'_f, hupd⟩, hlt, hgt⟩
          have ht'_eq : t' = t := by
            by_contra hne
            have h1 : Function.update u t' true t' = true := by simp
            have h2 : Function.update u t true t' = u t' := Function.update_of_ne hne _ _
            rw [hupd] at h2; rw [h1, ht'_f] at h2; exact Bool.false_ne_true h2.symm
          subst ht'_eq
          have hgt' : cBlock r < cubeCornerWeight (aBlock r) u + aBlock r t' := by
            rwa [cubeCornerWeight_update_true _ u ht'_f] at hgt
          let s : ℝ := (cBlock r - cubeCornerWeight (aBlock r) u) / aBlock r t'
          have hs0 : 0 < s := div_pos (by linarith) (haBlock_pos r t')
          have hs1 : s < 1 := (div_lt_one (haBlock_pos r t')).mpr (by linarith)
          let p : Fin (sCard r + 1) → ℝ := Function.update (cornerVec u) t' s
          have hp_mem : p ∈ HBlock r := by
            refine ⟨fun i => ?_, ?_⟩
            · by_cases hi : i = t'
              · subst hi; simp [p, le_of_lt hs0, le_of_lt hs1]
              · simp [p, Function.update, hi, cornerVec_mem_unitCube u i]
            · have hpt : ∀ i : Fin (sCard r + 1),
                  aBlock r i * p i = aBlock r i * (if u i then 1 else 0) +
                    (if i = t' then aBlock r t' * s else 0) := by
                intro i; by_cases hi : i = t'
                · subst hi; simp [p, ht'_f]
                · simp [p, Function.update, hi, cornerVec]
              simp_rw [hpt, Finset.sum_add_distrib]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              change cubeCornerWeight (aBlock r) u + aBlock r t' * s = cBlock r
              dsimp only [s]
              rw [mul_div_cancel₀ _ (ne_of_gt (haBlock_pos r t'))]
              ring
          have hp_vert : IsVertex (HBlock r) p := by
            refine ⟨hp_mem, ?_⟩
            intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩
            have hother : ∀ i ≠ t', x₁ i = p i ∧ x₂ i = p i := by
              intro i hi
              have hci := congrFun heq i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hci
              have hpi : p i = cornerVec u i := by simp [p, hi]
              rw [hpi] at hci ⊢
              dsimp only [cornerVec] at hci ⊢
              have hx1 := hx₁.1 i; have hx2 := hx₂.1 i
              cases hu : u i <;> simp only [hu, Bool.false_eq_true, ↓reduceIte] at hci ⊢ <;>
                exact ⟨by nlinarith [hx1.1, hx1.2, hx2.1, hx2.2],
                  by nlinarith [hx1.1, hx1.2, hx2.1, hx2.2]⟩
            have hsame : ∀ x ∈ HBlock r, (∀ i ≠ t', x i = p i) → x = p := by
              intro x hx hEq_o
              ext i
              by_cases hi : i = t'
              · rw [hi]
                have hdiff : ∑ j : Fin (sCard r + 1), aBlock r j * (x j - p j) = 0 := by
                  simp_rw [mul_sub, Finset.sum_sub_distrib, hx.2, hp_mem.2, sub_self]
                rw [Finset.sum_eq_single t' (fun j _ hjt => by rw [hEq_o j hjt, sub_self, mul_zero])
                  (fun h => absurd (Finset.mem_univ t') h)] at hdiff
                have : x t' - p t' = 0 := (mul_eq_zero.mp hdiff).resolve_left (ne_of_gt (haBlock_pos r t'))
                linarith
              · exact hEq_o i hi
            exact hsame x₁ hx₁ (fun i hi => (hother i hi).1)
          exact ⟨p, hp_vert, by simp [p, s], by simp [p]; exact hs0, by simp [p]; exact hs1⟩
        obtain ⟨p₁, hp₁_v, hp₁_val, hp₁_0, hp₁_1⟩ := hmk_vert u₁ hc₁
        obtain ⟨p₂, hp₂_v, hp₂_val, hp₂_0, hp₂_1⟩ := hmk_vert u₂ hc₂
        -- Show p₁ t = p₂ t by threeLevel_unique_intermediate on P!
        have hp_eq : p₁ t = p₂ t := by
          let y₁ := yLift p₁
          let y₂ := yLift p₂
          have hy₁ : IsVertex P y₁ := hyLift_vert p₁ hp₁_v
          have hy₂ : IsVertex P y₂ := hyLift_vert p₂ hp₂_v
          revert hp₁_0 hp₁_1 hp₂_0 hp₂_1
          refine Fin.lastCases ?_ (fun t' => ?_) t
          · intro hp₁_0 hp₁_1 hp₂_0 hp₂_1
            have h1 : L.g r y₁ = p₁ (Fin.last (sCard r)) := hyLift_g p₁ hp₁_v.1
            have h2 : L.g r y₂ = p₂ (Fin.last (sCard r)) := hyLift_g p₂ hp₂_v.1
            have := threeLevel_unique_intermediate L.hP_poly L.hP_three (L.hg_range r)
              (L.hFacet_extra0 r) hy₁ hy₂ (by rw [h1]; exact ⟨hp₁_0, hp₁_1⟩)
              (by rw [h2]; exact ⟨hp₂_0, hp₂_1⟩)
            linarith
          · intro hp₁_0 hp₁_1 hp₂_0 hp₂_1
            let i := (eS r t').1
            have hy1_i : y₁ i = unref r t' (p₁ t'.castSucc) := by
              simp [y₁, yLift, i, (eS r t').2]
            have hy2_i : y₂ i = unref r t' (p₂ t'.castSucc) := by
              simp [y₂, yLift, i, (eS r t').2]
            have hproj_range : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).toAffineMap '' P =
                Set.Icc (0 : ℝ) 1 := L.hy_range i
            have hst1 : 0 < y₁ i ∧ y₁ i < 1 := by
              rw [hy1_i]; dsimp only [unref]; split_ifs <;> exact ⟨by linarith, by linarith⟩
            have hst2 : 0 < y₂ i ∧ y₂ i < 1 := by
              rw [hy2_i]; dsimp only [unref]; split_ifs <;> exact ⟨by linarith, by linarith⟩
            have heq_y := threeLevel_unique_intermediate L.hP_poly L.hP_three hproj_range
              (L.hFacet_coord0 i) hy₁ hy₂ hst1 hst2
            change y₁ i = y₂ i at heq_y
            rw [hy1_i, hy2_i] at heq_y
            have := congrArg (ref r t') heq_y
            rwa [href_unref, href_unref] at this
        rw [hp₁_val, hp₂_val] at hp_eq
        have := (div_left_inj₀ (ne_of_gt (haBlock_pos r t))).mp hp_eq
        linarith
      have hUnif : IsUniformSimpleSection (HBlock r) :=
        uniform_of_threeLevel_simple_section (by omega) (aBlock r) (haBlock_pos r) (cBlock r)
          (hHBlock_end r) hNoBin hConstCross
      have hc : ∀ {n : ℕ} (h : n = sCard r + 1),
          IsUniformSimpleSection (cast (by rw [h]) (HBlock r) : Set (Fin n → ℝ)) := by
        rintro _ rfl; exact hUnif
      simpa [F] using hc hmr
  exact
    { r := R
      m := m
      F := F
      e := L.Ψ.comp prodToP
      he_inj := fun x₁ hx₁ x₂ hx₂ hEq => hprodToP_inj hx₁ hx₂ (L.hΨ_inj hEq)
      he_img := by
        rw [AffineMap.coe_comp, Set.image_comp, hprodToP_img, L.hΨ_K]
      hF_sec := hF_sec
      hF_bound := hF_bound
      hF_global := hF_global }

/-- Proof of Theorem 1.4 (`\label{simple}`), local simplicity splitting. -/
theorem theorem_1_4_local_proof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hLocal : ∃ v, IsSimpleVertex K v ∧ ∀ u, IsEdgeNeighbor K v u → IsSimpleVertex K u) :
    IsAffineProductOf IsSectionOrSegment K ∧
      illuminationNumber K ≤ 2 ^ (affineDim K) ∧
      (illuminationNumber K = 2 ^ (affineDim K) ↔ IsParallelotope K) := by
  classical
  obtain ⟨v, hv, hNeigh⟩ := hLocal
  let L := buildLocalSplitCoords K hPoly hd hThree hMates v hv hNeigh
  let BP := buildProduct K L
  have hProd : IsAffineProductOf IsSectionOrSegment K :=
    ⟨BP.r, BP.m, BP.F, BP.hF_sec, BP.e, BP.he_inj, BP.he_img⟩
  have hF_ne : ∀ j, (BP.F j).Nonempty := by
    intro j
    rcases BP.hF_sec j with ⟨_, hEq⟩ | ⟨hm, a, c, _, hEq, hEnd⟩
    · rw [hEq]; exact ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩⟩
    · obtain ⟨x, hx, _⟩ := (hEnd ⟨0, by omega⟩).1
      exact ⟨x, hx⟩
  have hK_dim : affineDim K = ∑ j : Fin BP.r, affineDim (BP.F j) := by
    have h1 := affineDim_image_of_injOn BP.e BP.he_inj
    rw [BP.he_img] at h1
    rw [h1, affineDim_univ_pi hF_ne]
  have hK_ill : illuminationNumber K = ∏ j : Fin BP.r, illuminationNumber (BP.F j) := by
    have h1 := illuminationNumber_image_of_injOn BP.e BP.he_inj
    rw [BP.he_img] at h1
    rw [h1, theorem_1_3_products_proof BP.m BP.F BP.hF_sec]
  have hle : illuminationNumber K ≤ 2 ^ (affineDim K) := by
    rw [hK_ill, hK_dim, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' fun j _ => (BP.hF_bound j).1
  refine ⟨hProd, hle, ?_⟩
  constructor
  · intro hEq
    rw [hK_ill, hK_dim, ← Finset.prod_pow_eq_pow_sum] at hEq
    -- Every factor must attain equality (since every factor is ≤ 2^(affineDim F j) and > 0).
    have hfactor_eq : ∀ j : Fin BP.r, illuminationNumber (BP.F j) = 2 ^ affineDim (BP.F j) := by
      intro j
      by_contra hne
      have hlt : illuminationNumber (BP.F j) < 2 ^ affineDim (BP.F j) :=
        lt_of_le_of_ne (BP.hF_bound j).1 hne
      have hprod_lt : (∏ k : Fin BP.r, illuminationNumber (BP.F k)) <
          ∏ k : Fin BP.r, 2 ^ affineDim (BP.F k) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase _ (fun k => 2 ^ affineDim (BP.F k)) (Finset.mem_univ j)]
        have hrest_le : (∏ k ∈ Finset.univ.erase j, illuminationNumber (BP.F k)) ≤
            ∏ k ∈ Finset.univ.erase j, 2 ^ affineDim (BP.F k) :=
          Finset.prod_le_prod' fun k _ => (BP.hF_bound k).1
        have hrest_pos : 0 < ∏ k ∈ Finset.univ.erase j, 2 ^ affineDim (BP.F k) :=
          Finset.prod_pos fun _ _ => pow_pos (by norm_num) _
        calc illuminationNumber (BP.F j) * ∏ k ∈ Finset.univ.erase j, illuminationNumber (BP.F k)
            ≤ illuminationNumber (BP.F j) * ∏ k ∈ Finset.univ.erase j, 2 ^ affineDim (BP.F k) :=
              Nat.mul_le_mul_left _ hrest_le
          _ < 2 ^ affineDim (BP.F j) * ∏ k ∈ Finset.univ.erase j, 2 ^ affineDim (BP.F k) :=
              Nat.mul_lt_mul_of_pos_right hlt hrest_pos
      omega
    have hPar_pi : IsParallelotope (Set.pi Set.univ BP.F) :=
      isParallelotope_univ_pi fun j => (BP.hF_bound j).2.mp (hfactor_eq j)
    rw [← BP.he_img]
    exact (isParallelotope_image_of_injOn BP.e BP.he_inj).mpr hPar_pi
  · intro hPar
    exact illuminationNumber_of_isParallelotope hPar

/-- Proof of Theorem 1.4 (`\label{simple}`), global simplicity. -/
theorem theorem_1_4_global_proof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Set E) (hPoly : IsPolytope K) (hd : 1 ≤ affineDim K)
    (hThree : IsThreeLevel K) (hMates : HasParallelMates K)
    (hSimple : ∀ v, IsVertex K v → IsSimpleVertex K v) :
    IsAffineProductOf IsUniformSectionOrSegment K := by
  -- K is nonempty, so it has at least one vertex v.
  have hKne : K.Nonempty := nonempty_of_one_le_affineDim hd
  have hVne : (Set.extremePoints ℝ K).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hPoly.eq_convexHull_extremePoints, hemp, convexHull_empty] at hKne
    exact Set.not_nonempty_empty hKne
  obtain ⟨v, hv⟩ := hVne
  let L := buildLocalSplitCoords K hPoly hd hThree hMates v (hSimple v hv)
    (fun u hu => hSimple u hu.2.1)
  let BP := buildProduct K L
  have hK_sub_range : K ⊆ Set.range L.Ψ := by rw [L.hΨ_range]; exact subset_affineSpan ℝ K
  have hP_simple : ∀ y, IsVertex (L.Ψ ⁻¹' K) y → IsSimpleVertex (L.Ψ ⁻¹' K) y := by
    intro y hy
    rw [pullback_isSimpleVertex L.hΨ_inj L.hΦΨ L.hΨΦ L.hΨ_K hK_sub_range]
    exact hSimple (L.Ψ y) ((pullback_isVertex L.hΨ_inj hK_sub_range).mp hy)
  exact ⟨BP.r, BP.m, BP.F, BP.hF_global hP_simple, BP.e, BP.he_inj, BP.he_img⟩

end ProductSplitting

end SlabsIllumination
