-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Repair
public import Networks.Contract
public import Networks.Statements
public import Networks.Chain

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

private theorem repair_induction (n : ℕ) :
    ∀ {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
      (H : Net W F) (a : W → ℝ), Fintype.card W = n → H.Valid a →
      ∀ c d : W → ℕ, (∑ v, c v) = Fintype.card F → (∑ v, d v) = Fintype.card F →
      H.Usable c → (∑ v, max ((d v : ℝ) - a v) 0) < 2 →
      (∀ x ∈ H.body a, H.Realizes c x ∨ H.Realizes d x) →
      Hadwiger (H.body a) H.dim := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W F _ _ _ _ H a hcard hv c d hc hd hu he hs
    by_cases hsmall : Fintype.card W ≤ 4
    · exact hv.four hsmall
    by_cases ht : H.TripleCut
    · exact H.repair_reduced hv ht c d hu he hs
    by_cases hw : ∃ x ∈ H.body a, H.Realizes d x
    · refine hv.reduce_two_cut_demands (by omega) ht c d hc hd hu he hs hw ?_
      intro W' F' _ _ _ _ H' a' h'
      exact ih _ (h'.trans_eq hcard) H' a' rfl
    exact hv.single_demand c hu fun x hx =>
      (hs x hx).resolve_right fun hy => hw ⟨x,hx,hy⟩

theorem repair_points (hv : G.Valid b) (c d : V → ℕ)
    (hc : ∑ v, c v = Fintype.card E) (hd : ∑ v, d v = Fintype.card E)
    (hu : G.Usable c) (he : (∑ v, max ((d v : ℝ) - b v) 0) < 2)
    (hs : ∀ x ∈ G.body b, G.Realizes c x ∨ G.Realizes d x) :
    Hadwiger (G.body b) G.dim :=
  repair_induction _ G b rfl hv c d hc hd hu he hs

/-- Proposition 4.3. It suffices that the two demands cover the vertices. -/
theorem repair (hv : G.Valid b) (c d : V → ℕ)
    (hc : ∑ v, c v = Fintype.card E) (hd : ∑ v, d v = Fintype.card E)
    (hu : G.Usable c) (he : (∑ v, max ((d v : ℝ) - b v) 0) < 2)
    (hs : ∀ x, IsVertex (G.body b) x → G.Realizes c x ∨ G.Realizes d x) :
    Hadwiger (G.body b) G.dim := by
  refine G.repair_points hv c d hc hd hu he ?_
  intro x hx
  obtain ⟨y,hy,hfr⟩ := G.exists_extremePoint_preserving_frozen b hx
  have lift : ∀ e, G.Realizes e y → G.Realizes e x := by
    rintro e ⟨u,h,u'⟩
    exact ⟨u,h,fun i => ⟨fun h0 => (u' i).1 ((hfr i).1 h0),
      fun h1 => (u' i).2 ((hfr i).2 h1)⟩⟩
  exact (hs y hy).imp (lift c) (lift d)

/-- Theorem 4.4. Both equality exceptions follow from the disconnected
terminal hypotheses. Empty end sets are permitted. -/
theorem extensions_result (b : V → ℝ) (k : ℕ) (A B : Finset V) (x y : V) :
    G.ExtensionsClaim b k A B x y := by
  intro hv hk hD hAB hx hy hxy hcard ha hb hda hdb
  obtain ⟨c,d,hc,hd,hcov,hu,-,he⟩ := extensions hv (G.cut_lower hv)
    (fun _ hp => G.allowed_lower hp) G.hall hk hD hAB hx hy hxy hcard ha hb hda hdb
  exact G.repair_points hv c d hc hd hu he hcov

/-- The second alternative of Theorem 1.1. -/
theorem Valid.few {G : Net V E} (hv : G.Valid b) (hf : Few b) :
    Hadwiger (G.body b) G.dim := by
  obtain ⟨k,hk,-⟩ := G.exists_k hv
  by_cases hsmall : k ≤ 1 ∨ (terminals b).card ≤ k + 1
  · exact hv.one_rounding hk hsmall
  obtain ⟨A,B,x,y,hD,hAB,hx,hy,hxy,hA,h₁,h₂⟩ := exists_strict_demand_partition
    (terminals b) (frac b) (fun v hv' => ⟨(mem_filter.mp hv').2, frac_lt_one b v⟩)
    k ((G.sum_frac_terminals hv).trans hk) (by omega) (by omega) hf
  exact G.extensions_result b k A B x y hv hk hD hAB hx hy hxy hA h₁.le h₂.le
    (fun h => (h₁.ne h).elim) (fun h => (h₂.ne h).elim)

end Net
end Networks
