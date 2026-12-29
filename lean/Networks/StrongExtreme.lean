-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.StrongPoly

/-! # Extreme points are usable rounded orientations -/
@[expose] public section

noncomputable section
open Finset Filter Topology
namespace Networks
namespace Strong

private theorem stay_le {x d u : ℝ} (hx : x ≤ u) (hd : x = u → d = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t * d ≤ u := by
  rcases hx.eq_or_lt with h | h
  · simp [hd h, h]
  · have ht : Tendsto (fun t : ℝ => x + t * d) (𝓝 0) (𝓝 x) := by
      simpa using (show Continuous (fun t : ℝ => x + t * d) by fun_prop).tendsto 0
    exact ht.eventually_le_const h

private theorem stay_interval {x d l u : ℝ} (hx : x ∈ Set.Icc l u)
    (hd : x = l ∨ x = u → d = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t * d ∈ Set.Icc l u := by
  have hu := stay_le hx.2 (fun h => hd (Or.inr h))
  have hl : ∀ᶠ t : ℝ in 𝓝 0, l ≤ x + t * d := by
    rcases hx.1.eq_or_lt with h | h
    · simp [hd (Or.inl h.symm), h]
    · have ht : Tendsto (fun t : ℝ => x + t * d) (𝓝 0) (𝓝 x) := by
        simpa using (show Continuous (fun t : ℝ => x + t * d) by fun_prop).tendsto 0
      exact ht.eventually_const_le h
  exact hl.and hu

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Net V E)
    (b : V → ℝ) (p : E → ℝ)

/-- Small steps in either direction preserve every inequality, since the
constraints with no slack have zero change and there are finitely many. -/
theorem stay_poly (x : E → ℝ) (hx : x ∈ poly G b p) (d : E → ℝ)
    (ho : ∀ e, e ∉ fractional x → d e = 0)
    (hz : ∀ S, Tight G x S → flow G d S = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ poly G b p := by
  have hbox : ∀ᶠ t : ℝ in 𝓝 0, ∀ e, (x + t • d) e ∈ Set.Icc (0 : ℝ) 1 := by
    refine eventually_all.mpr fun e => stay_interval (hx.1 e) ?_
    intro h
    apply ho
    rw [mem_fractional]
    tauto
  have hfreeze : ∀ t : ℝ, ∀ e, e ∉ fractional p → (x + t • d) e = p e := by
    intro t e he
    have hxp := hx.2.1 e he
    have he' : e ∉ fractional x := by simpa only [mem_fractional, hxp] using he
    simp [ho e he', hxp]
  have hbound : ∀ᶠ t : ℝ in 𝓝 0, ∀ v, mass G (x + t • d) {v} ∈
      Set.Icc (floorVec b v : ℝ) (⌈b v⌉₊ : ℝ) := by
    refine eventually_all.mpr fun v => ?_
    simp only [mass_shift]
    refine stay_interval (hx.2.2.1 v) fun h => hz _ (Or.inr (Or.inl ⟨v, rfl, ?_⟩))
    rw [mass_singleton] at h
    rcases h with h | h <;> rw [h] <;> exact Whole.nat _
  have hcuts : ∀ᶠ t : ℝ in 𝓝 0, ∀ S, Proper S →
      mass G (x + t • d) S + 1 ≤ (G.capacity S : ℝ) := by
    refine eventually_all.mpr fun S => ?_
    by_cases hS : Proper S
    · simp only [hS, true_implies, mass_shift, add_right_comm (mass G x S) _ (1 : ℝ)]
      exact stay_le (hx.2.2.2 S hS) (fun h => hz S (Or.inr (Or.inr ⟨hS, h⟩)))
    · simp [hS]
  filter_upwards [hbox, hbound, hcuts] with t ht hb hc
  exact ⟨ht, hfreeze t, hb, hc⟩

theorem extreme_integral
    (hsub : ∀ S T, G.capacity (S ∪ T) + G.capacity (S ∩ T) ≤ G.capacity S + G.capacity T)
    (x : E → ℝ) (hx : x ∈ (poly G b p).extremePoints ℝ) :
    ∀ e, x e = 0 ∨ x e = 1 := by
  obtain ⟨hm, hex⟩ := (convex_poly G b p).mem_extremePoints_iff_forall_add_sub.mp hx
  intro e
  by_contra! he
  obtain ⟨d, hd, ho, hz⟩ := tight_motion G b p x hm hsub ⟨e, (mem_fractional ..).mpr he⟩
  have hs := stay_poly G b p x hm d ho hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hplus : x + (r / 2) • d ∈ poly G b p := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have hminus : x - (r / 2) • d ∈ poly G b p := by
    rw [sub_eq_add_neg, ← neg_smul]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  exact (smul_ne_zero (by linarith : r / 2 ≠ 0) hd) (hex _ hplus hminus)

def shares (o : E → Bool) (e : E) : ℝ := if o e then 1 else 0

omit [Fintype V] in
theorem shares_total (o : E → Bool) (v : V) :
    G.total (shares o) v = (G.indeg o v : ℝ) := by
  simp only [Net.total, Net.indeg, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  cases h : o e <;> simp [Net.share, shares, Net.head, h]

theorem integral_orientation (x : E → ℝ) (hx : x ∈ poly G b p)
    (hi : ∀ e, x e = 0 ∨ x e = 1) :
    ∃ o, Net.Respects o p ∧ G.Usable (G.indeg o) ∧
      (∀ v, G.indeg o v = floorVec b v ∨ G.indeg o v = ⌈b v⌉₊) ∧ x = shares o := by
  classical
  let o : E → Bool := fun e => decide (x e = 1)
  have he : x = shares o := by
    funext e
    rcases hi e with h | h <;> simp [shares, o, h]
  have hm : ∀ S, mass G x S = ((∑ v ∈ S, G.indeg o v : ℕ) : ℝ) := by
    intro S
    rw [he]
    simp [mass, shares_total]
  refine ⟨o, ?_, ?_, ?_, he⟩
  · intro e
    constructor
    · intro hp
      have h := hx.2.1 e (by simp [hp])
      simp [o, h, hp]
    · intro hp
      have h := hx.2.1 e (by simp [hp])
      simp [o, h, hp]
  · intro S hS
    have h := hx.2.2.2 S hS
    rw [hm] at h
    exact_mod_cast (show ((∑ v ∈ S, G.indeg o v : ℕ) : ℝ) < G.capacity S by linarith)
  · intro v
    have h := hx.2.2.1 v
    rw [hm, sum_singleton, Set.mem_Icc] at h
    have hl : floorVec b v ≤ G.indeg o v := by exact_mod_cast h.1
    have hu : G.indeg o v ≤ ⌈b v⌉₊ := by exact_mod_cast h.2
    have hgap : ⌈b v⌉₊ ≤ floorVec b v + 1 := Nat.ceil_le_floor_add_one _
    omega

end Strong
end Networks
