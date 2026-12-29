-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Tactic.Linarith

/-! # Integral totals on the atoms of a family of tight cuts -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Strong

def Whole (x : ℝ) : Prop := ∃ z : ℤ, x = z

theorem Whole.nat (n : ℕ) : Whole n := ⟨n, by simp⟩

theorem Whole.zero : Whole 0 := ⟨0, by simp⟩

theorem Whole.one : Whole 1 := ⟨1, by simp⟩

theorem Whole.add {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x + y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m + n, by simp⟩

theorem Whole.sub {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x - y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m - n, by simp⟩

theorem Whole.sum {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, Whole (f i)) : Whole (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Whole.zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Whole.not_between {x : ℝ} (hx : Whole x) (h₀ : 0 < x) (h₁ : x < 1) : False := by
  obtain ⟨z, rfl⟩ := hx
  have h : 0 < z := by exact_mod_cast h₀
  have h' : z < 1 := by exact_mod_cast h₁
  omega

variable {V : Type} [Fintype V] [DecidableEq V]

def meetAll : List (Finset V) → Finset V
  | [] => univ
  | S :: P => S ∩ meetAll P

/-- Intersection closure can fail for pairs covering the ground set. In that case
inclusion-exclusion reduces the number of factors without needing closure. -/
theorem whole_meet (f : V → ℝ) (F : Finset (Finset V))
    (hall : Whole (∑ v, f v))
    (hint : ∀ S ∈ F, Whole (∑ v ∈ S, f v))
    (hstep : ∀ S ∈ F, ∀ T ∈ F, S ∪ T = univ ∨ S ∩ T ∈ F)
    (P : List (Finset V)) (hp : ∀ S ∈ P, S ∈ F) :
    Whole (∑ v ∈ meetAll P, f v) := by
  suffices ∀ n : ℕ, ∀ Q : List (Finset V), Q.length ≤ n → (∀ S ∈ Q, S ∈ F) →
      Whole (∑ v ∈ meetAll Q, f v) from this P.length P le_rfl hp
  intro n
  induction n with
  | zero =>
    intro Q h _
    have : Q = [] := by simpa using h
    subst Q
    exact hall
  | succ n ih =>
    rintro (_ | ⟨S, _ | ⟨T, Q⟩⟩) h hQ
    · exact hall
    · simpa [meetAll] using hint S (hQ S (by simp))
    simp only [List.length_cons] at h
    simp only [List.forall_mem_cons] at hQ
    obtain ⟨hs, ht, hq⟩ := hQ
    rcases hstep S hs T ht with hfull | hmerge
    · have ha := ih (S :: Q) (by simp; omega) (List.forall_mem_cons.mpr ⟨hs, hq⟩)
      have hb := ih (T :: Q) (by simp; omega) (List.forall_mem_cons.mpr ⟨ht, hq⟩)
      have hc := ih Q (by omega) hq
      have hu : meetAll (S :: Q) ∪ meetAll (T :: Q) = meetAll Q := by
        simp [meetAll, ← union_inter_distrib_right, hfull]
      have hi : meetAll (S :: Q) ∩ meetAll (T :: Q) = meetAll (S :: T :: Q) := by
        ext v
        simp [meetAll]
      have he := sum_union_inter (s₁ := meetAll (S :: Q)) (s₂ := meetAll (T :: Q)) (f := f)
      rw [hu, hi] at he
      rw [show (∑ v ∈ meetAll (S :: T :: Q), f v) =
          (∑ v ∈ meetAll (S :: Q), f v) + (∑ v ∈ meetAll (T :: Q), f v) -
          (∑ v ∈ meetAll Q, f v) by linarith]
      exact (ha.add hb).sub hc
    · simpa only [meetAll, inter_assoc] using
        ih ((S ∩ T) :: Q) (by simp; omega) (List.forall_mem_cons.mpr ⟨hmerge, hq⟩)

/-- The membership pattern of a vertex in the family. -/
def color (F : Finset (Finset V)) (v : V) := F.filter fun S => v ∈ S

def fiber {A : Type} [DecidableEq A] (c : V → A) (a : A) : Finset V :=
  univ.filter fun v => c v = a

omit [DecidableEq V] in
@[simp] theorem mem_fiber {A : Type} [DecidableEq A] (c : V → A) (a : A) (v : V) :
    v ∈ fiber c a ↔ c v = a := by simp [fiber]

/-- Prescribe positive and negative membership tests. -/
def region (P : List (Finset V)) (N : Finset (Finset V)) : Finset V :=
  meetAll P \ N.biUnion id

theorem mem_meet (v : V) (P : List (Finset V)) :
    v ∈ meetAll P ↔ ∀ S ∈ P, v ∈ S := by
  induction P with
  | nil => simp [meetAll]
  | cons _ _ ih => simp [meetAll, ih]

theorem whole_fiber (f : V → ℝ) (F : Finset (Finset V))
    (hall : Whole (∑ v, f v))
    (hint : ∀ S ∈ F, Whole (∑ v ∈ S, f v))
    (hstep : ∀ S ∈ F, ∀ T ∈ F, S ∪ T = univ ∨ S ∩ T ∈ F)
    (a : Finset (Finset V)) : Whole (∑ v ∈ fiber (color F) a, f v) := by
  have hr : ∀ N ⊆ F, ∀ P : List (Finset V), (∀ S ∈ P, S ∈ F) →
      Whole (∑ v ∈ region P N, f v) := by
    intro N
    induction N using Finset.induction_on with
    | empty =>
      intro _ P hp
      simpa [region] using whole_meet f F hall hint hstep P hp
    | @insert S N _ ih =>
      intro hn P hp
      obtain ⟨hs, hn'⟩ := insert_subset_iff.mp hn
      have hsub : region (S :: P) N ⊆ region P N := by
        intro v hv
        simp only [region, meetAll, mem_sdiff, mem_inter] at *
        exact ⟨hv.1.2, hv.2⟩
      have hd : region P (insert S N) = region P N \ region (S :: P) N := by
        ext v
        simp only [region, meetAll, biUnion_insert, id_eq, mem_sdiff, mem_inter, mem_union]
        tauto
      rw [hd, sum_sdiff_eq_sub hsub]
      exact (ih hn' P hp).sub (ih hn' (S :: P) (List.forall_mem_cons.mpr ⟨hs, hp⟩))
  by_cases ha : a ⊆ F
  · have he : fiber (color F) a = region a.toList (F \ a) := by
      ext v
      simp only [mem_fiber, color, Finset.ext_iff, mem_filter, region, mem_sdiff,
        mem_meet, mem_toList, mem_biUnion, id_eq]
      constructor
      · intro h
        exact ⟨fun S hs => ((h S).mpr hs).2,
          fun ⟨S, ⟨hs, hna⟩, hv⟩ => hna ((h S).mp ⟨hs, hv⟩)⟩
      · rintro ⟨hp, hn⟩ S
        exact ⟨fun ⟨hs, hv⟩ => by_contra fun h => hn ⟨S, ⟨hs, h⟩, hv⟩,
          fun hs => ⟨ha hs, hp S hs⟩⟩
    rw [he]
    exact hr _ sdiff_subset _ (by simpa using show ∀ S ∈ a, S ∈ F from fun _ h => ha h)
  · have he : fiber (color F) a = ∅ := by
      apply eq_empty_of_forall_notMem
      intro v hv
      exact ha ((mem_fiber _ _ _).mp hv ▸ filter_subset _ _ : a ⊆ F)
    rw [he, sum_empty]
    exact Whole.zero

end Strong
end Networks
