-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Common
public import Networks.Condensation

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

/-- Switch the designated endpoint, retaining the same share coordinates. -/
def opposite : Net V E := ⟨G.right,G.left⟩

def degree (v : V) : ℕ :=
  G.indeg (fun _ => true) v + G.indeg (fun _ => false) v

def remainder (b : V → ℝ) (v : V) : ℝ := G.degree v - b v

theorem total_add_opposite (x : E → ℝ) (v : V) :
    G.total x v + G.opposite.total x v = (G.degree v : ℝ) := by
  unfold degree indeg total
  rw [Nat.cast_add,← sum_boole,← sum_boole,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  by_cases hl : G.left e = v <;> by_cases hr : G.right e = v <;>
    simp [share,head,opposite,hl,hr] <;> ring

theorem opposite_body (b : V → ℝ) : G.opposite.body (G.remainder b) = G.body b := by
  ext x
  simp only [body, Set.mem_setOf_eq, and_congr_right_iff]
  intro _
  rw [funext_iff, funext_iff]
  exact forall_congr' fun v => by
    unfold remainder
    constructor <;> intro h <;> linarith [G.total_add_opposite x v]

theorem opposite_valid (hv : G.Valid b) : G.opposite.Valid (G.remainder b) := by
  refine ⟨hv.1, hv.2.1, fun e => (hv.2.2.1 e).symm, ?_, ?_⟩
  · intro S hS
    obtain ⟨e,he,hn⟩ := hv.2.2.2.1 S hS
    exact ⟨e,he,fun h => hn h.symm⟩
  rw [G.opposite_body]
  exact hv.2.2.2.2

theorem opposite_triple (ht : G.TripleCut) : G.opposite.TripleCut := by
  intro S hS
  apply (ht S hS).trans
  apply card_le_card
  intro e he
  exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp he).2 h.symm⟩

theorem frac_remainder (hv : G.Valid b) (v : V) (h : 0 < frac b v) :
    frac (G.remainder b) v = 1 - frac b v := by
  have h' := frac_lt_one b v
  have hn := G.opposite.demands_nonneg (G.opposite_valid hv) v
  have hi : floorVec b v < G.degree v := by
    unfold frac at h
    unfold remainder at hn
    exact_mod_cast (show (floorVec b v : ℝ) < (G.degree v : ℝ) by linarith)
  have he : ((G.degree v - (floorVec b v + 1) : ℕ) : ℝ) =
      G.degree v - (floorVec b v + 1 : ℝ) := by
    rw [Nat.cast_sub hi, Nat.cast_succ]
  have hf : floorVec (G.remainder b) v = G.degree v - (floorVec b v + 1) := by
    apply (Nat.floor_eq_iff hn).mpr
    rw [he]
    unfold frac at h h'
    unfold remainder
    constructor <;> linarith
  unfold frac
  rw [hf,he]
  unfold remainder
  ring

end Net
end Networks
