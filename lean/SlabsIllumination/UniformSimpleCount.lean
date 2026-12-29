-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabsIllumination.HyperplaneSection

/-!
# Section 4 (Uniform Simple Count): Exact Illumination Number of `∑ x_i = k + θ`
-/

@[expose] public section

namespace SlabsIllumination

private lemma cons_tail_eq {m : ℕ} (w : Fin (m + 1) → Bool) :
    Fin.cons (w 0) (Fin.tail w) = w := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp [Fin.tail]

private lemma tail_cons {m : ℕ} (b : Bool) (u : Fin m → Bool) :
    Fin.tail (Fin.cons b u : Fin (m + 1) → Bool) = u := by
  funext j
  simp [Fin.tail]

private lemma update_zero_cons {m : ℕ} (b b' : Bool) (u : Fin m → Bool) :
    Function.update (Fin.cons b u : Fin (m + 1) → Bool) 0 b' =
      (Fin.cons b' u : Fin (m + 1) → Bool) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simp [Function.update, Fin.succ_ne_zero]

private lemma update_succ_cons {m : ℕ} (b b' : Bool) (u : Fin m → Bool) (j : Fin m) :
    Function.update (Fin.cons b u : Fin (m + 1) → Bool) j.succ b' =
      (Fin.cons b (Function.update u j b') : Fin (m + 1) → Bool) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [Function.update, (Fin.succ_ne_zero j).symm]
  · intro k
    by_cases hkj : k = j
    · subst hkj
      simp
    · have hne : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
      simp [Function.update, hne, hkj]

private def hammingWeight {m : ℕ} (w : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if w i = true then 1 else 0

private lemma hammingWeight_eq_card_filter {m : ℕ} (w : Fin m → Bool) :
    hammingWeight w = (Finset.univ.filter (fun i => w i = true)).card := by
  rw [hammingWeight, Finset.card_filter]

private lemma cubeCornerWeight_ones {m : ℕ} (v : Fin m → Bool) :
    cubeCornerWeight (fun _ : Fin m => (1 : ℝ)) v = (hammingWeight v : ℝ) := by
  unfold cubeCornerWeight hammingWeight
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i <;> simp

private lemma hammingWeight_cons_false {m : ℕ} (u : Fin m → Bool) :
    hammingWeight (Fin.cons false u) = hammingWeight u := by
  unfold hammingWeight
  rw [Fin.sum_univ_succ]
  simp

private lemma hammingWeight_cons_true {m : ℕ} (u : Fin m → Bool) :
    hammingWeight (Fin.cons true u) = 1 + hammingWeight u := by
  unfold hammingWeight
  rw [Fin.sum_univ_succ]
  simp

private lemma hammingWeight_update_true {m : ℕ} (u : Fin m → Bool) {i : Fin m}
    (hi : u i = false) :
    hammingWeight (Function.update u i true) = hammingWeight u + 1 := by
  unfold hammingWeight
  have h1 : ∀ j : Fin m,
      (if Function.update u i true j = true then (1 : ℕ) else 0) =
        (if u j = true then 1 else 0) + (if j = i then 1 else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [hi]
    · simp [Function.update, hji]
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  simp

private lemma card_level (m r : ℕ) :
    (Finset.univ.filter (fun w : Fin m → Bool => hammingWeight w = r)).card = Nat.choose m r := by
  have hpc : (Finset.powersetCard r (Finset.univ : Finset (Fin m))).card = Nat.choose m r := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpc]
  refine Finset.card_bij
    (fun (w : Fin m → Bool) _ => Finset.univ.filter (fun i => w i = true)) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [← hammingWeight_eq_card_filter, hw.2]
  · intro w₁ _ w₂ _ h
    funext i
    have hi : i ∈ Finset.univ.filter (fun j => w₁ j = true) ↔
        i ∈ Finset.univ.filter (fun j => w₂ j = true) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hammingWeight_eq_card_filter]
      have hfeq : Finset.univ.filter (fun i : Fin m => decide (i ∈ s) = true) = s := by
        ext i
        simp
      rw [hfeq, hs.2]
    · ext i
      simp

private lemma succ_mul_choose_succ (m k : ℕ) :
    (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      by_cases hkm : k + 1 ≤ m
      · have h1 := ih (k + 1)
        have h2 := ih k
        rw [Nat.choose_succ_succ m (k + 1), Nat.choose_succ_succ m k]
        have hsub : m + 1 - (k + 1) = m - k := by omega
        rw [hsub, mul_add, mul_add, h1, ← h2, ← add_mul, ← add_mul]
        congr 1
        omega
      · have hlt : m + 1 < k + 1 + 1 := by omega
        have hsub : m + 1 - (k + 1) = 0 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, hsub]
        simp

-- Explicit symmetric chain decomposition (de Bruijn-Tengbergen-Kruyswijk) on `Fin m → Bool`.

private def scdHeight : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, w =>
    match w 0 with
    | false => scdHeight (Fin.tail w) + 1
    | true => scdHeight (Fin.tail w) - 1

private def scdDepth : ∀ {m : ℕ}, (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, w =>
    match w 0 with
    | false => scdDepth (Fin.tail w)
    | true =>
      if scdHeight (Fin.tail w) = 0 then scdDepth (Fin.tail w) + 1 else scdDepth (Fin.tail w)

private def scdNext : ∀ {m : ℕ}, (Fin m → Bool) → Option (Fin m → Bool)
  | 0, _ => none
  | _ + 1, w =>
    match w 0 with
    | false =>
      match scdNext (Fin.tail w) with
      | some u' => some (Fin.cons false u')
      | none => some (Fin.cons true (Fin.tail w))
    | true =>
      if 1 < scdHeight (Fin.tail w) then
        (scdNext (Fin.tail w)).map (Fin.cons true)
      else
        none

private def scdPrev : ∀ {m : ℕ}, (Fin m → Bool) → Option (Fin m → Bool)
  | 0, _ => none
  | _ + 1, w =>
    match w 0 with
    | false => (scdPrev (Fin.tail w)).map (Fin.cons false)
    | true =>
      if scdHeight (Fin.tail w) = 0 then
        some (Fin.cons false (Fin.tail w))
      else
        (scdPrev (Fin.tail w)).map (Fin.cons true)

private lemma scdHeight_cons_false {m : ℕ} (u : Fin m → Bool) :
    scdHeight (Fin.cons false u) = scdHeight u + 1 := by
  simp [scdHeight, tail_cons]

private lemma scdHeight_cons_true {m : ℕ} (u : Fin m → Bool) :
    scdHeight (Fin.cons true u) = scdHeight u - 1 := by
  simp [scdHeight, tail_cons]

private lemma scdDepth_cons_false {m : ℕ} (u : Fin m → Bool) :
    scdDepth (Fin.cons false u) = scdDepth u := by
  simp [scdDepth, tail_cons]

private lemma scdDepth_cons_true {m : ℕ} (u : Fin m → Bool) :
    scdDepth (Fin.cons true u) =
      if scdHeight u = 0 then scdDepth u + 1 else scdDepth u := by
  simp [scdDepth, tail_cons]

private lemma scdNext_cons_false {m : ℕ} (u : Fin m → Bool) :
    scdNext (Fin.cons false u) =
      match scdNext u with
      | some u' => some (Fin.cons false u')
      | none => some (Fin.cons true u) := by
  simp [scdNext, tail_cons]

private lemma scdNext_cons_true {m : ℕ} (u : Fin m → Bool) :
    scdNext (Fin.cons true u) =
      if 1 < scdHeight u then (scdNext u).map (Fin.cons true) else none := by
  simp [scdNext, tail_cons]

private lemma scdPrev_cons_false {m : ℕ} (u : Fin m → Bool) :
    scdPrev (Fin.cons false u) = (scdPrev u).map (Fin.cons false) := by
  simp [scdPrev, tail_cons]

private lemma scdPrev_cons_true {m : ℕ} (u : Fin m → Bool) :
    scdPrev (Fin.cons true u) =
      if scdHeight u = 0 then some (Fin.cons false u)
      else (scdPrev u).map (Fin.cons true) := by
  simp [scdPrev, tail_cons]

private lemma scd_symmetry : ∀ {m : ℕ} (w : Fin m → Bool),
    2 * hammingWeight w + scdHeight w = m + scdDepth w
  | 0, _ => by simp [hammingWeight, scdHeight, scdDepth]
  | _ + 1, w => by
    obtain ⟨b, u, rfl⟩ : ∃ b u, w = Fin.cons b u := ⟨w 0, Fin.tail w, (cons_tail_eq w).symm⟩
    have ih := scd_symmetry u
    cases b
    · rw [hammingWeight_cons_false, scdHeight_cons_false, scdDepth_cons_false]
      omega
    · rw [hammingWeight_cons_true, scdHeight_cons_true, scdDepth_cons_true]
      split_ifs <;> omega

private lemma scdNext_isSome_iff : ∀ {m : ℕ} (w : Fin m → Bool),
    (scdNext w).isSome ↔ 0 < scdHeight w
  | 0, _ => by simp [scdNext, scdHeight]
  | _ + 1, w => by
    obtain ⟨b, u, rfl⟩ : ∃ b u, w = Fin.cons b u := ⟨w 0, Fin.tail w, (cons_tail_eq w).symm⟩
    have ih := scdNext_isSome_iff u
    cases b
    · rw [scdNext_cons_false, scdHeight_cons_false]
      cases scdNext u <;> simp
    · rw [scdNext_cons_true, scdHeight_cons_true]
      by_cases h1 : 1 < scdHeight u
      · rw [if_pos h1]
        cases hnext : scdNext u with
        | none =>
          rw [hnext] at ih
          simp at ih
          omega
        | some u' =>
          have hpos : 0 < scdHeight u - 1 := by omega
          simp [hpos]
      · rw [if_neg h1]
        have hzero : scdHeight u - 1 = 0 := by omega
        simp [hzero]

private lemma scdPrev_isSome_iff : ∀ {m : ℕ} (w : Fin m → Bool),
    (scdPrev w).isSome ↔ 0 < scdDepth w
  | 0, _ => by simp [scdPrev, scdDepth]
  | _ + 1, w => by
    obtain ⟨b, u, rfl⟩ : ∃ b u, w = Fin.cons b u := ⟨w 0, Fin.tail w, (cons_tail_eq w).symm⟩
    have ih := scdPrev_isSome_iff u
    cases b
    · rw [scdPrev_cons_false, scdDepth_cons_false]
      cases hprev : scdPrev u with
      | none =>
        rw [hprev] at ih
        simp at ih
        simp [ih]
      | some _ =>
        rw [hprev] at ih
        simp at ih
        simp [ih]
    · rw [scdPrev_cons_true, scdDepth_cons_true]
      by_cases hh : scdHeight u = 0
      · rw [if_pos hh, if_pos hh]
        simp
      · rw [if_neg hh, if_neg hh]
        cases hprev : scdPrev u with
        | none =>
          rw [hprev] at ih
          simp at ih
          simp [ih]
        | some _ =>
          rw [hprev] at ih
          simp at ih
          simp [ih]

private lemma scdNext_spec : ∀ {m : ℕ} {w w' : Fin m → Bool},
    scdNext w = some w' →
      (∃ i : Fin m, w i = false ∧ w' = Function.update w i true) ∧
      scdHeight w' + 1 = scdHeight w
  | 0, _, _, h => by simp [scdNext] at h
  | _ + 1, w, w', h => by
    obtain ⟨b, u, rfl⟩ : ∃ b u, w = Fin.cons b u := ⟨w 0, Fin.tail w, (cons_tail_eq w).symm⟩
    cases b
    · rw [scdNext_cons_false] at h
      cases hnext : scdNext u with
      | none =>
        rw [hnext] at h
        simp only [Option.some.injEq] at h
        subst h
        have hh0 : scdHeight u = 0 := by
          have := scdNext_isSome_iff u
          rw [hnext] at this
          simp at this
          omega
        refine ⟨⟨0, by simp, (update_zero_cons false true u).symm⟩, ?_⟩
        rw [scdHeight_cons_true, scdHeight_cons_false]
        omega
      | some u' =>
        rw [hnext] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨⟨i, hi, hu'⟩, hht⟩ := scdNext_spec hnext
        refine ⟨⟨i.succ, by simp [hi], ?_⟩, ?_⟩
        · rw [hu', update_succ_cons]
        · rw [scdHeight_cons_false, scdHeight_cons_false]
          omega
    · rw [scdNext_cons_true] at h
      by_cases h1 : 1 < scdHeight u
      · rw [if_pos h1] at h
        cases hnext : scdNext u with
        | none =>
          rw [hnext] at h
          simp at h
        | some u' =>
          rw [hnext] at h
          simp at h
          subst h
          obtain ⟨⟨i, hi, hu'⟩, hht⟩ := scdNext_spec hnext
          refine ⟨⟨i.succ, by simp [hi], ?_⟩, ?_⟩
          · rw [hu', update_succ_cons]
          · rw [scdHeight_cons_true, scdHeight_cons_true]
            omega
      · rw [if_neg h1] at h
        simp at h

private lemma scdPrev_scdNext : ∀ {m : ℕ} {w w' : Fin m → Bool},
    scdNext w = some w' → scdPrev w' = some w
  | 0, _, _, h => by simp [scdNext] at h
  | _ + 1, w, w', h => by
    obtain ⟨b, u, rfl⟩ : ∃ b u, w = Fin.cons b u := ⟨w 0, Fin.tail w, (cons_tail_eq w).symm⟩
    cases b
    · rw [scdNext_cons_false] at h
      cases hnext : scdNext u with
      | none =>
        rw [hnext] at h
        simp only [Option.some.injEq] at h
        subst h
        have hh0 : scdHeight u = 0 := by
          have := scdNext_isSome_iff u
          rw [hnext] at this
          simp at this
          omega
        simp [scdPrev_cons_true, hh0]
      | some u' =>
        rw [hnext] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [scdPrev_cons_false, scdPrev_scdNext hnext]
    · rw [scdNext_cons_true] at h
      by_cases h1 : 1 < scdHeight u
      · rw [if_pos h1] at h
        cases hnext : scdNext u with
        | none =>
          rw [hnext] at h
          simp at h
        | some u' =>
          rw [hnext] at h
          simp at h
          subst h
          have hht := (scdNext_spec hnext).2
          have hne0 : scdHeight u' ≠ 0 := by omega
          simp [scdPrev_cons_true, hne0, scdPrev_scdNext hnext]
      · rw [if_neg h1] at h
        simp at h

private lemma scdNext_scdPrev : ∀ {m : ℕ} {w' w : Fin m → Bool},
    scdPrev w' = some w → scdNext w = some w'
  | 0, _, _, h => by simp [scdPrev] at h
  | _ + 1, w', w, h => by
    obtain ⟨b, u', rfl⟩ : ∃ b u', w' = Fin.cons b u' := ⟨w' 0, Fin.tail w', (cons_tail_eq w').symm⟩
    cases b
    · rw [scdPrev_cons_false] at h
      cases hprev : scdPrev u' with
      | none =>
        rw [hprev] at h
        simp at h
      | some u =>
        rw [hprev] at h
        simp at h
        subst h
        simp [scdNext_cons_false, scdNext_scdPrev hprev]
    · rw [scdPrev_cons_true] at h
      by_cases hh : scdHeight u' = 0
      · rw [if_pos hh] at h
        simp only [Option.some.injEq] at h
        subst h
        have hnone : scdNext u' = none := by
          cases hnext : scdNext u' with
          | none => rfl
          | some _ =>
            have := scdNext_isSome_iff u'
            rw [hnext] at this
            simp at this
            omega
        simp [scdNext_cons_false, hnone]
      · rw [if_neg hh] at h
        cases hprev : scdPrev u' with
        | none =>
          rw [hprev] at h
          simp at h
        | some u =>
          rw [hprev] at h
          simp at h
          subst h
          have hnext : scdNext u = some u' := scdNext_scdPrev hprev
          have hht := (scdNext_spec hnext).2
          have h1 : 1 < scdHeight u := by omega
          simp [scdNext_cons_true, h1, hnext]

private lemma attainsEndpoints_uniform {m k : ℕ} {θ : ℝ}
    (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    AttainsEndpoints (hyperplaneSection (fun _ : Fin m => (1 : ℝ)) ((k : ℝ) + θ)) := by
  intro i
  have herase_card : (Finset.univ.erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  constructor
  · have hle : k + 1 ≤ (Finset.univ.erase i).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hjT⟩ := hTne
    let S := T.erase j
    have hji : j ≠ i := (Finset.mem_erase.mp (hTsub hjT)).1
    have hij : i ≠ j := hji.symm
    have hjS : j ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
    have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hTsub (Finset.mem_erase.mp h).2)).1 rfl
    have hScard : S.card = k := by
      rw [Finset.card_erase_of_mem hjT, hTcard]
      omega
    let x : Fin m → ℝ := fun t => if t = j then θ else if t ∈ S then 1 else 0
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro t
      dsimp only [x]
      split_ifs <;> constructor <;> linarith
    · have hpt : ∀ t : Fin m,
          (1 : ℝ) * x t = (if t = j then θ else 0) + (if t ∈ S then (1 : ℝ) else 0) := by
        intro t
        dsimp only [x]
        by_cases htj : t = j
        · subst htj
          simp [hjS]
        · by_cases htS : t ∈ S <;> simp [htj, htS]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hsum1 : (∑ t : Fin m, if t = j then θ else 0) = θ := by simp
      have hsum2 : (∑ t : Fin m, if t ∈ S then (1 : ℝ) else 0) = (k : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hScard]
      rw [hsum1, hsum2, add_comm]
    · dsimp only [x]
      simp [hij, hiS]
  · have hle : k ≤ (Finset.univ.erase i).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j, hjT⟩ := hTne
    let S := T.erase j
    have hji : j ≠ i := (Finset.mem_erase.mp (hTsub hjT)).1
    have hij : i ≠ j := hji.symm
    have hjS : j ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
    have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hTsub (Finset.mem_erase.mp h).2)).1 rfl
    have hScard : S.card = k - 1 := by
      rw [Finset.card_erase_of_mem hjT, hTcard]
    let x : Fin m → ℝ := fun t =>
      if t = j then θ else if t = i then 1 else if t ∈ S then 1 else 0
    refine ⟨x, ⟨?_, ?_⟩, ?_⟩
    · intro t
      dsimp only [x]
      split_ifs <;> constructor <;> linarith
    · have hpt : ∀ t : Fin m,
          (1 : ℝ) * x t =
            (if t = j then θ else 0) + (if t = i then (1 : ℝ) else 0) +
              (if t ∈ S then (1 : ℝ) else 0) := by
        intro t
        dsimp only [x]
        by_cases htj : t = j
        · subst htj
          simp [hji, hjS]
        · by_cases hti : t = i
          · subst hti
            simp [hij, hiS]
          · by_cases htS : t ∈ S <;> simp [htj, hti, htS]
      simp_rw [hpt, Finset.sum_add_distrib]
      have hsum1 : (∑ t : Fin m, if t = j then θ else 0) = θ := by simp
      have hsum2 : (∑ t : Fin m, if t = i then (1 : ℝ) else 0) = 1 := by simp
      have hsum3 : (∑ t : Fin m, if t ∈ S then (1 : ℝ) else 0) = ((k - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hScard]
      have hkcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]
        ring
      rw [hsum1, hsum2, hsum3]
      linarith
    · dsimp only [x]
      simp [hij]

private lemma isCrossingEdge_uniform_iff {m k : ℕ} {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (u v : Fin m → Bool) :
    IsCrossingEdge (fun _ : Fin m => (1 : ℝ)) ((k : ℝ) + θ) u v ↔
      (∃ i : Fin m, u i = false ∧ v = Function.update u i true) ∧
        hammingWeight u = k ∧ hammingWeight v = k + 1 := by
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hu, hv⟩
    rw [cubeCornerWeight_ones] at hu hv
    have hw : hammingWeight (Function.update u i true) = hammingWeight u + 1 :=
      hammingWeight_update_true u hi
    rw [hw] at hv
    have hu' : hammingWeight u < k + 1 := by
      have : (hammingWeight u : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp this
    have hv' : k < hammingWeight u + 1 := by
      have : (k : ℝ) < ((hammingWeight u + 1 : ℕ) : ℝ) := by linarith
      exact Nat.cast_lt.mp this
    exact ⟨⟨i, hi, rfl⟩, by omega, by omega⟩
  · rintro ⟨⟨i, hi, rfl⟩, hu, hv⟩
    refine ⟨⟨i, hi, rfl⟩, ?_, ?_⟩
    · rw [cubeCornerWeight_ones, hu]
      linarith
    · rw [cubeCornerWeight_ones, hv]
      push_cast
      linarith

/-- Exact illumination number of a uniform simple hyperplane section
`{x ∈ [0, 1]^m | ∑ x_i = k + θ}` (`m ≥ 3`, `1 ≤ k ≤ m - 2`, `0 < θ < 1`):
equals `min (m.choose k) (m.choose (k + 1))`. -/
theorem theorem_1_4_uniform_count_proof
    {m k : ℕ} {θ : ℝ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 2)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    illuminationNumber (hyperplaneSection (fun _ : Fin m => (1 : ℝ)) ((k : ℝ) + θ)) =
      min (Nat.choose m k) (Nat.choose m (k + 1)) := by
  let a : Fin m → ℝ := fun _ => 1
  let c : ℝ := (k : ℝ) + θ
  have hEnd : AttainsEndpoints (hyperplaneSection a c) :=
    attainsEndpoints_uniform hm hk1 hk2 hθ0 hθ1
  have h13 := (theorem_1_3_proof (by omega) a (fun _ => one_pos) c hEnd).1
  have hbin : binaryPointsOn a c = ∅ := by
    ext v
    simp only [binaryPointsOn, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    change cubeCornerWeight (fun _ : Fin m => (1 : ℝ)) v ≠ (k : ℝ) + θ
    rw [cubeCornerWeight_ones]
    intro heq
    have h1 : (k : ℝ) < (hammingWeight v : ℝ) := by linarith
    have h2 : (hammingWeight v : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1' : k < hammingWeight v := Nat.cast_lt.mp h1
    have h2' : hammingWeight v < k + 1 := Nat.cast_lt.mp h2
    omega
  rw [h13, hbin, Set.ncard_empty, zero_add]
  let S : Set ℕ := {n : ℕ | ∃ M, IsCrossingMatching a c M ∧ M.card = n}
  have hSne : S.Nonempty := ⟨0, ∅, by simp [IsCrossingMatching], rfl⟩
  have hbound : ∀ n ∈ S, n ≤ min (Nat.choose m k) (Nat.choose m (k + 1)) := by
    rintro n ⟨M, hM, rfl⟩
    refine le_min ?_ ?_
    · rw [← card_level m k]
      refine Finset.card_le_card_of_injOn Prod.fst
        (fun e he => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            ((isCrossingEdge_uniform_iff hθ0 hθ1 e.1 e.2).mp
              (hM.1 e (Finset.mem_coe.mp he))).2.1⟩)
        (fun e₁ he₁ e₂ he₂ heq => by
          by_contra hne
          exact (hM.2 e₁ (Finset.mem_coe.mp he₁) e₂ (Finset.mem_coe.mp he₂) hne).1 heq)
    · rw [← card_level m (k + 1)]
      refine Finset.card_le_card_of_injOn Prod.snd
        (fun e he => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,
            ((isCrossingEdge_uniform_iff hθ0 hθ1 e.1 e.2).mp
              (hM.1 e (Finset.mem_coe.mp he))).2.2⟩)
        (fun e₁ he₁ e₂ he₂ heq => by
          by_contra hne
          exact (hM.2 e₁ (Finset.mem_coe.mp he₁) e₂ (Finset.mem_coe.mp he₂) hne).2.2.2 heq)
  have hSbdd : BddAbove S := ⟨min (Nat.choose m k) (Nat.choose m (k + 1)), hbound⟩
  change sSup S = min (Nat.choose m k) (Nat.choose m (k + 1))
  refine le_antisymm (csSup_le hSne hbound) ?_
  by_cases h2k : 2 * k < m
  · have hchoose_le : Nat.choose m k ≤ Nat.choose m (k + 1) := by
      have h1 := succ_mul_choose_succ m k
      have h2 : (k + 1) * Nat.choose m k ≤ (m - k) * Nat.choose m k :=
        Nat.mul_le_mul_right _ (by omega)
      rw [← h1] at h2
      exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos k)
    rw [min_eq_left hchoose_le]
    let L : Finset (Fin m → Bool) := Finset.univ.filter (fun w => hammingWeight w = k)
    let f : (Fin m → Bool) → (Fin m → Bool) := fun w => (scdNext w).getD w
    have hf_next : ∀ w ∈ L, scdNext w = some (f w) := by
      intro w hw
      have hwt : hammingWeight w = k := (Finset.mem_filter.mp hw).2
      have hsym := scd_symmetry w
      have hht : 0 < scdHeight w := by omega
      have hsome : (scdNext w).isSome = true := (scdNext_isSome_iff w).mpr hht
      cases h : scdNext w with
      | none =>
        rw [h] at hsome
        simp at hsome
      | some w' =>
        simp [f, h]
    let M : Finset ((Fin m → Bool) × (Fin m → Bool)) := L.image (fun w => (w, f w))
    have hM : IsCrossingMatching a c M := by
      constructor
      · intro e he
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
        have hwt : hammingWeight w = k := (Finset.mem_filter.mp hw).2
        obtain ⟨⟨i, hi, hfw⟩, _⟩ := scdNext_spec (hf_next w hw)
        have hwt' : hammingWeight (f w) = k + 1 := by
          rw [hfw, hammingWeight_update_true w hi, hwt]
        exact (isCrossingEdge_uniform_iff hθ0 hθ1 w (f w)).mpr ⟨⟨i, hi, hfw⟩, hwt, hwt'⟩
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp he₂
        have hw12 : w₁ ≠ w₂ := fun h => hne (by subst h; rfl)
        have hwt₁ : hammingWeight w₁ = k := (Finset.mem_filter.mp hw₁).2
        have hwt₂ : hammingWeight w₂ = k := (Finset.mem_filter.mp hw₂).2
        obtain ⟨⟨i₁, hi₁, hfw₁⟩, _⟩ := scdNext_spec (hf_next w₁ hw₁)
        obtain ⟨⟨i₂, hi₂, hfw₂⟩, _⟩ := scdNext_spec (hf_next w₂ hw₂)
        have hwt₁' : hammingWeight (f w₁) = k + 1 := by
          rw [hfw₁, hammingWeight_update_true w₁ hi₁, hwt₁]
        have hwt₂' : hammingWeight (f w₂) = k + 1 := by
          rw [hfw₂, hammingWeight_update_true w₂ hi₂, hwt₂]
        refine ⟨hw12, ?_, ?_, ?_⟩
        · intro heq
          have : hammingWeight w₁ = hammingWeight (f w₂) := congrArg hammingWeight heq
          omega
        · intro heq
          have : hammingWeight (f w₁) = hammingWeight w₂ := congrArg hammingWeight heq
          omega
        · intro heq
          dsimp only at heq
          have hp₁ := scdPrev_scdNext (hf_next w₁ hw₁)
          have hp₂ := scdPrev_scdNext (hf_next w₂ hw₂)
          rw [heq] at hp₁
          exact hw12 (Option.some.inj (hp₁.symm.trans hp₂))
    have hMcard : M.card = Nat.choose m k := by
      dsimp only [M]
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      exact card_level m k
    exact le_csSup hSbdd ⟨M, hM, hMcard⟩
  · have hchoose_le : Nat.choose m (k + 1) ≤ Nat.choose m k := by
      have h1 := succ_mul_choose_succ m k
      have h2 : (m - k) * Nat.choose m k ≤ (k + 1) * Nat.choose m k :=
        Nat.mul_le_mul_right _ (by omega)
      rw [← h1] at h2
      exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos k)
    rw [min_eq_right hchoose_le]
    let R : Finset (Fin m → Bool) := Finset.univ.filter (fun w => hammingWeight w = k + 1)
    let g : (Fin m → Bool) → (Fin m → Bool) := fun w' => (scdPrev w').getD w'
    have hg_prev : ∀ w' ∈ R, scdPrev w' = some (g w') := by
      intro w' hw'
      have hwt' : hammingWeight w' = k + 1 := (Finset.mem_filter.mp hw').2
      have hsym := scd_symmetry w'
      have hdp : 0 < scdDepth w' := by omega
      have hsome : (scdPrev w').isSome = true := (scdPrev_isSome_iff w').mpr hdp
      cases h : scdPrev w' with
      | none =>
        rw [h] at hsome
        simp at hsome
      | some w =>
        simp [g, h]
    let M : Finset ((Fin m → Bool) × (Fin m → Bool)) := R.image (fun w' => (g w', w'))
    have hM : IsCrossingMatching a c M := by
      constructor
      · intro e he
        obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp he
        have hwt' : hammingWeight w' = k + 1 := (Finset.mem_filter.mp hw').2
        have hnext : scdNext (g w') = some w' := scdNext_scdPrev (hg_prev w' hw')
        obtain ⟨⟨i, hi, hgw'⟩, _⟩ := scdNext_spec hnext
        have hwt : hammingWeight (g w') = k := by
          have := hammingWeight_update_true (g w') hi
          rw [← hgw', hwt'] at this
          omega
        exact (isCrossingEdge_uniform_iff hθ0 hθ1 (g w') w').mpr ⟨⟨i, hi, hgw'⟩, hwt, hwt'⟩
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨w₁', hw₁', rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨w₂', hw₂', rfl⟩ := Finset.mem_image.mp he₂
        have hw12 : w₁' ≠ w₂' := fun h => hne (by subst h; rfl)
        have hwt₁' : hammingWeight w₁' = k + 1 := (Finset.mem_filter.mp hw₁').2
        have hwt₂' : hammingWeight w₂' = k + 1 := (Finset.mem_filter.mp hw₂').2
        have hnext₁ : scdNext (g w₁') = some w₁' := scdNext_scdPrev (hg_prev w₁' hw₁')
        have hnext₂ : scdNext (g w₂') = some w₂' := scdNext_scdPrev (hg_prev w₂' hw₂')
        obtain ⟨⟨i₁, hi₁, hgw₁'⟩, _⟩ := scdNext_spec hnext₁
        obtain ⟨⟨i₂, hi₂, hgw₂'⟩, _⟩ := scdNext_spec hnext₂
        have hwt₁ : hammingWeight (g w₁') = k := by
          have := hammingWeight_update_true (g w₁') hi₁
          rw [← hgw₁', hwt₁'] at this
          omega
        have hwt₂ : hammingWeight (g w₂') = k := by
          have := hammingWeight_update_true (g w₂') hi₂
          rw [← hgw₂', hwt₂'] at this
          omega
        refine ⟨?_, ?_, ?_, hw12⟩
        · intro heq
          dsimp only at heq
          rw [heq] at hnext₁
          exact hw12 (Option.some.inj (hnext₁.symm.trans hnext₂))
        · intro heq
          have : hammingWeight (g w₁') = hammingWeight w₂' := congrArg hammingWeight heq
          omega
        · intro heq
          have : hammingWeight w₁' = hammingWeight (g w₂') := congrArg hammingWeight heq
          omega
    have hMcard : M.card = Nat.choose m (k + 1) := by
      dsimp only [M]
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      exact card_level m (k + 1)
    exact le_csSup hSbdd ⟨M, hM, hMcard⟩

end SlabsIllumination
