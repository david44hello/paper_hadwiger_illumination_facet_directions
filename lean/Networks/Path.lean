-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Directed path selection, Lemma 4.2
Count allowed paths across the successive cuts of a directed acyclic graph.

For a predecessor-closed set S containing the source and missing the sink,
let A be the total multiplicity on its outgoing frontier. The budget B is
two to the power (number of edges with tail in S minus number of vertices in S).
Once 2A ≤ B, this inequality persists. Until then, the frontier has size
three and carries a light edge missing the sink, impossible at the final cut.

If every first edge goes to a single vertex or to the sink, we can omit a
fixed first edge to that vertex. Another first edge must have positive weight.
This starts the same count at 2A ≤ B even in the exceptional case.
-/

@[expose] public section

noncomputable section
open Finset

namespace Networks

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

namespace PathSelection

variable {G : Net V E} {a b : V} {D : Finset E}

private def incoming (G : Net V E) (v : V) := univ.filter fun e => G.right e = v
private def outgoing (G : Net V E) (v : V) := univ.filter fun e => G.left e = v

/-- Edge sets of directed paths using only edges in D. -/
private inductive Route (G : Net V E) (a : V) (D : Finset E) : V → Finset E → Prop
  | nil : Route G a D a ∅
  | snoc {e : E} {P : Finset E} : Route G a D (G.left e) P → e ∈ D →
      Route G a D (G.right e) (insert e P)

open scoped Classical in
private def routes (G : Net V E) (a : V) (D : Finset E) (v : V) : Finset (Finset E) :=
  univ.filter (Route G a D v)

omit [Fintype V] [DecidableEq V] in
private lemma mem_routes {P : Finset E} {v : V} :
    P ∈ routes G a D v ↔ Route G a D v P := by simp [routes]

omit [DecidableEq V] [Fintype E] in
private lemma Route.earlier {f : V ≃ Fin (Fintype.card V)}
    (htop : ∀ e, f (G.left e) < f (G.right e))
    {v : V} {P : Finset E} (h : Route G a D v P) :
    ∀ e ∈ P, f (G.left e) < f v := by
  induction h with
  | nil => simp
  | @snoc e P _ _ ih =>
    intro d hd
    rcases mem_insert.mp hd with rfl | hmem
    · exact htop _
    exact (ih _ hmem).trans (htop e)

omit [Fintype E] in
private lemma Route.flow {f : V ≃ Fin (Fintype.card V)}
    (htop : ∀ e, f (G.left e) < f (G.right e))
    {v : V} {P : Finset E} (h : Route G a D v P) (x : V) :
    (∑ e ∈ P, ((if G.left e = x then (1 : ℝ) else 0) -
      (if G.right e = x then 1 else 0))) =
    (if a = x then 1 else 0) - (if v = x then 1 else 0) := by
  induction h with
  | nil => simp
  | @snoc e P hp _ ih =>
    have hn : e ∉ P := fun he => lt_irrefl _ (hp.earlier htop e he)
    rw [sum_insert hn, ih]
    ring

private def mult (G : Net V E) (a : V) (D : Finset E) (e : E) : ℕ :=
  if e ∈ D then (routes G a D (G.left e)).card else 0

omit [Fintype V] [DecidableEq V] in
private lemma mult_source (hsrc : ∀ e, G.right e ≠ a) (D : Finset E)
    {e : E} (he : G.left e = a) :
    mult G a D e = if e ∈ D then 1 else 0 := by
  have hr : routes G a D a = {∅} := by
    ext P
    rw [mem_routes, mem_singleton]
    constructor
    · intro hp
      suffices ∀ v Q, Route G a D v Q → v = a → Q = ∅ from this _ _ hp rfl
      intro v Q h hv
      cases h with
      | nil => rfl
      | snoc => exact (hsrc _ hv).elim
    · rintro rfl
      exact Route.nil
  simp [mult, he, hr]

omit [Fintype V] in
private lemma count_routes (D : Finset E) {v : V} (hv : v ≠ a) :
    (routes G a D v).card ≤ ∑ e ∈ incoming G v, mult G a D e := by
  let last (e : E) : Finset (Finset E) :=
    if e ∈ D then (routes G a D (G.left e)).image (insert e) else ∅
  have hlast : routes G a D v ⊆ (incoming G v).biUnion last := by
    intro P hp
    obtain hp' := mem_routes.mp hp
    cases hp' with
    | nil => contradiction
    | @snoc e Q hQ he =>
      refine mem_biUnion.mpr ⟨e, by simp [incoming], ?_⟩
      simp only [last, he, ↓reduceIte]
      exact mem_image.mpr ⟨Q, mem_routes.mpr hQ, rfl⟩
  refine (card_le_card hlast).trans (card_biUnion_le.trans (sum_le_sum fun e _ => ?_))
  by_cases he : e ∈ D
  · simpa only [last, mult, he, ↓reduceIte] using
      (card_image_le (s := routes G a D (G.left e)) (f := (insert e : Finset E → Finset E)))
  · simp [last, mult, he]

/-- A removed first edge can be replaced by any other first edge, possibly
going directly to the sink. -/
private def Safe (G : Net V E) (a b : V) (D : Finset E) : Prop :=
  ∀ d, d ∉ D → G.left d = a ∧
    ∀ e ∈ outgoing G a, e ≠ d → e ∈ D ∧ (G.right e = G.right d ∨ G.right e = b)

omit [Fintype V] [DecidableEq E] in
private lemma another_first (G : Net V E) (a : V) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e ∧ w e < 1)
    (hw₁ : 1 ≤ ∑ e ∈ outgoing G a, w e)
    {d : E} (hd : G.left d = a) :
    ∃ e ∈ outgoing G a, e ≠ d ∧ 0 < w e := by
  by_contra! h
  have heq : (∑ e ∈ outgoing G a, w e) = w d := by
    apply sum_eq_single_of_mem d (by simp [outgoing, hd])
    exact fun e he hne => le_antisymm (h e he hne) (hw e).1
  exact (hw d).2.not_ge (heq ▸ hw₁)

private lemma positive (hsafe : Safe G a b D) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e ∧ w e < 1) (hw₁ : 1 ≤ ∑ e ∈ outgoing G a, w e)
    (hwcut : ∀ S : Finset V, a ∈ S → b ∉ S →
        0 < (∑ e : E with G.left e ∈ S ∧ G.right e ∉ S, w e) -
            (∑ e : E with G.left e ∉ S ∧ G.right e ∈ S, w e)) :
    ∃ P ∈ routes G a D b, ∀ e ∈ P, 0 < w e := by
  classical
  let S := univ.filter fun v => ∃ P ∈ routes G a D v, ∀ e ∈ P, 0 < w e
  have ha : a ∈ S :=
    mem_filter.mpr ⟨mem_univ _, ∅, mem_routes.mpr Route.nil, by simp⟩
  have extend : ∀ e, G.left e ∈ S → e ∈ D → 0 < w e → G.right e ∈ S := by
    intro e he hd hwe
    obtain ⟨P, hp, hpos⟩ := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _, insert e P,
      mem_routes.mpr (.snoc (mem_routes.mp hp) hd), ?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hwe
    exact hpos t ht
  suffices hb : b ∈ S from (mem_filter.mp hb).2
  by_contra hb
  have hwout : 0 < ∑ e : E with G.left e ∈ S ∧ G.right e ∉ S, w e :=
    lt_of_le_of_lt (sum_nonneg (fun e _ => (hw e).1)) (sub_pos.mp (hwcut S ha hb))
  have hex : ∃ d ∈ univ.filter (fun e => G.left e ∈ S ∧ G.right e ∉ S), 0 < w d := by
    by_contra! h
    exact hwout.not_ge (sum_nonpos h)
  obtain ⟨d, hd, hwd⟩ := hex
  obtain ⟨hleft, hright⟩ := (mem_filter.mp hd).2
  have hdrop : d ∉ D := fun h => hright (extend d hleft h hwd)
  obtain ⟨hda, hrep⟩ := hsafe d hdrop
  obtain ⟨e, he, hne, hwe⟩ := another_first G a w hw hw₁ hda
  obtain ⟨hD, hdest⟩ := hrep e he hne
  have hreach := extend e (by rw [(mem_filter.mp he).2]; exact ha) hD hwe
  rcases hdest with h | h
  · exact hright (h ▸ hreach)
  · exact hb (h ▸ hreach)

private lemma scaled_pow {r A B : ℕ} (hr : 1 ≤ r)
    (h : A * r ≤ B * 2 ^ (r - 1)) (q : ℕ) (hq : r ≤ q) :
    A * q ≤ B * 2 ^ (q - 1) := by
  induction q, hq using Nat.le_induction with
  | base => exact h
  | succ q hq ih =>
    have ha : A * 1 ≤ A * q := Nat.mul_le_mul_left _ (hr.trans hq)
    rw [Nat.mul_one] at ha
    rw [show q + 1 - 1 = q - 1 + 1 by omega, pow_succ, ← mul_assoc, Nat.mul_succ]
    omega

omit [Fintype E] [DecidableEq E] in
private lemma sum_bound {F : Finset E} {m : E → ℕ} {u : ℕ}
    (h : ∀ e ∈ F, m e ≤ u) : ∑ e ∈ F, m e ≤ F.card * u := by
  simpa using sum_le_sum h

omit [Fintype E] in
private lemma small_entry {F : Finset E} {m : E → ℕ} {u : ℕ}
    (h : ∀ e ∈ F, m e ≤ u) {e : E} (he : e ∈ F) (hm : m e ≤ 1) :
    ∑ d ∈ F, m d ≤ (F.card - 1) * u + 1 := by
  have ht := sum_bound (F := F.erase e) (m := m)
    (fun d hd => h d (mem_of_mem_erase hd))
  rw [card_erase_of_mem he] at ht
  rw [← sum_erase_add _ _ he]
  exact Nat.add_le_add ht hm

/-- The second alternative tracks a three-edge frontier with a light edge
missing the sink. At the initial step this edge can also avoid the next vertex. -/
private def Bound (G : Net V E) (b : V) (m : E → ℕ) (F : Finset E) (B : ℕ) : Prop :=
  2 * (∑ e ∈ F, m e) ≤ B ∨
  (F.card = 3 ∧ ∃ u : ℕ, 1 ≤ u ∧ B = 4 * u ∧ (∀ e ∈ F, m e ≤ u) ∧
    ∀ v : V, ∃ e ∈ F, m e ≤ 1 ∧ G.right e ≠ b ∧ (u = 1 → G.right e ≠ v))

private lemma broad_step {q u R I : ℕ} (hq : 3 ≤ q) (hu : 1 ≤ u)
    (hall : R + I ≤ 2 * u + 1) (hi : u = 1 → I ≤ 2) :
    2 * (R + q * I) ≤ 4 * u * 2 ^ (q - 1) := by
  have hq' : 4 * q ≤ 3 * 2 ^ (q - 1) :=
    scaled_pow (r := 3) (by decide) (by decide) q hq
  by_cases h : u = 1
  · subst u
    have ht := Nat.mul_le_mul_left (q - 1) (hi rfl)
    rw [Nat.sub_mul, Nat.one_mul] at ht
    omega
  have hu' : 2 ≤ u := by omega
  have h₁ : 2 * (R + q * I) ≤ 2 * q * (2 * u + 1) := by
    have hr : 1 * R ≤ q * R := Nat.mul_le_mul_right _ (by omega)
    nlinarith only [hr, Nat.mul_le_mul_left q hall]
  refine h₁.trans ?_
  nlinarith only [Nat.mul_le_mul_right u hq', Nat.mul_le_mul_left q hu']

private lemma ordinary_step {q R I B : ℕ} (hq : 1 ≤ q) (h : 2 * (R + I) ≤ B) :
    2 * (R + q * I) ≤ B * 2 ^ (q - 1) := by
  have hq' : 1 * q ≤ 1 * 2 ^ (q - 1) :=
    scaled_pow (r := 1) (by decide) (by decide) q hq
  simp only [one_mul] at hq'
  have hr : 1 * R ≤ q * R := Nat.mul_le_mul_right R hq
  nlinarith only [hr, Nat.mul_le_mul_left q h, Nat.mul_le_mul_left B hq']

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Replace the incoming edges I by the outgoing edges O, keeping R unchanged. -/
private lemma transfer {v : V} {m : E → ℕ} {R I O : Finset E} {B : ℕ}
    (hRI : Disjoint R I) (hRO : Disjoint R O)
    (hdeg : 3 ≤ I.card + O.card) (hnew : 3 ≤ (R ∪ O).card)
    (hj₁ : 1 ≤ I.card) (hq : 1 ≤ O.card)
    (hI : ∀ e ∈ I, G.right e = v)
    (hO : ∀ e ∈ O, m e ≤ ∑ d ∈ I, m d)
    (hold : Bound G b m (R ∪ I) B) :
    Bound G b m (R ∪ O) (B * 2 ^ (O.card - 1)) := by
  have finish (h : 2 * ((∑ e ∈ R, m e) + O.card * ∑ e ∈ I, m e) ≤
      B * 2 ^ (O.card - 1)) : Bound G b m (R ∪ O) (B * 2 ^ (O.card - 1)) := by
    left
    rw [sum_union hRO]
    exact (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (sum_bound hO) _)).trans h
  rcases hold with good | ⟨hsize, u, hu, rfl, hm, hlight⟩
  · rw [sum_union hRI] at good
    exact finish (ordinary_step hq good)
  obtain ⟨d, hd, hd₁, hdb, hdv⟩ := hlight v
  have hsum := small_entry hm hd hd₁
  rw [sum_union hRI, hsize, show 3 - 1 = 2 by decide] at hsum
  rw [card_union_of_disjoint hRI] at hsize
  rw [card_union_of_disjoint hRO] at hnew
  have hmI : ∀ e ∈ I, m e ≤ u := fun e he => hm e (mem_union_right _ he)
  have hsumI := sum_bound hmI
  by_cases hlarge : 3 ≤ O.card
  · apply finish
    apply broad_step hlarge hu hsum
    intro hu'
    have hdr : d ∈ R := (mem_union.mp hd).resolve_right fun h => hdv hu' (hI _ h)
    have hr := card_pos.mpr (show R.Nonempty from ⟨d, hdr⟩)
    rw [hu', Nat.mul_one] at hsumI
    omega
  have htwo : O.card = 2 := by omega
  have stop (h : (∑ e ∈ I, m e) ≤ 2 * u - 1) :
      Bound G b m (R ∪ O) (4 * u * 2 ^ (O.card - 1)) := by
    apply finish
    rw [htwo, show (2 : ℕ) ^ (2 - 1) = 2 by decide]
    omega
  by_cases hsmall : I.card = 1
  · apply stop
    rw [hsmall, one_mul] at hsumI
    omega
  have hj : I.card = 2 := by omega
  rw [hj] at hsumI
  -- Two incoming and two outgoing edges. If the light edge stays, double
  -- the upper bound u. If it enters, the incoming sum is at most u + 1.
  rcases mem_union.mp hd with hdr | hdi
  · right
    rw [card_union_of_disjoint hRO, htwo, show (2 : ℕ) ^ (2 - 1) = 2 by decide]
    refine ⟨by omega, 2 * u, by omega, by omega, ?_, ?_⟩
    · intro e he
      rcases mem_union.mp he with he | he
      · have := hm e (mem_union_left _ he)
        omega
      exact (hO e he).trans hsumI
    · exact fun _ => ⟨d, mem_union_left _ hdr, hd₁, hdb, fun h => by omega⟩
  · apply stop
    have h := small_entry hmI hdi hd₁
    rw [hj, show 2 - 1 = 1 by decide, one_mul] at h
    have hne : u ≠ 1 := fun heq => hdv heq (hI d hdi)
    omega

omit [Fintype V] in
private lemma initial (hsrc : ∀ e, G.right e ≠ a) (b : V)
    (hr : 3 ≤ (outgoing G a).card) :
    ∃ D : Finset E, Safe G a b D ∧
      Bound G b (mult G a D) (outgoing G a) (2 ^ ((outgoing G a).card - 1)) := by
  have hm : ∀ D : Finset E, ∀ e ∈ outgoing G a, mult G a D e ≤ 1 := by
    intro D e he
    rw [mult_source hsrc D (mem_filter.mp he).2]
    split <;> omega
  have hsafe : Safe G a b univ := fun d hd => (hd (mem_univ _)).elim
  by_cases hbig : 4 ≤ (outgoing G a).card
  · refine ⟨univ, hsafe, Or.inl ?_⟩
    have hs := sum_bound (hm univ)
    have ht : 2 * (outgoing G a).card ≤ 1 * 2 ^ ((outgoing G a).card - 1) :=
      scaled_pow (r := 4) (by decide) (by decide) _ hbig
    omega
  have hthree : (outgoing G a).card = 3 := by omega
  by_cases hd : ∃ d ∈ outgoing G a,
      ∀ e ∈ outgoing G a, G.right e = G.right d ∨ G.right e = b
  · obtain ⟨d, hd, hdest⟩ := hd
    let D := univ.erase d
    refine ⟨D, ?_, Or.inl ?_⟩
    · intro t ht
      have htd : t = d := by simpa [D] using ht
      subst t
      exact ⟨(mem_filter.mp hd).2, fun e he hne =>
        ⟨mem_erase.mpr ⟨hne, mem_univ _⟩, hdest e he⟩⟩
    · have hs := sum_bound (F := (outgoing G a).erase d) (m := mult G a D)
        (fun e he => hm D e (mem_of_mem_erase he))
      rw [card_erase_of_mem hd, hthree] at hs
      have hz : mult G a D d = 0 := by
        rw [mult_source hsrc D (mem_filter.mp hd).2]
        simp [D]
      rw [← sum_erase_add _ _ hd, hz, hthree]
      omega
  refine ⟨univ, hsafe, Or.inr ⟨hthree, 1, le_rfl, by rw [hthree]; decide, hm univ, ?_⟩⟩
  intro v
  by_contra! h
  have hdest (e) (he : e ∈ outgoing G a) : G.right e = v ∨ G.right e = b := by
    by_cases heb : G.right e = b
    · exact Or.inr heb
    exact Or.inl (h e he (hm univ _ he) heb).2
  apply hd
  by_cases hv : ∃ d ∈ outgoing G a, G.right d = v
  · obtain ⟨d, hmem, rfl⟩ := hv
    exact ⟨d, hmem, hdest⟩
  obtain ⟨d, hmem⟩ := card_pos.mp (show 0 < (outgoing G a).card by omega)
  exact ⟨d, hmem, fun e he =>
    Or.inr ((hdest e he).resolve_left fun h => hv ⟨e, he, h⟩)⟩

private def Cuts (G : Net V E) : Prop :=
  ∀ S : Finset V, Proper S →
    3 ≤ (univ.filter fun e => ¬ (G.left e ∈ S ↔ G.right e ∈ S)).card

private def Closed (G : Net V E) (S : Finset V) : Prop :=
  ∀ e, G.right e ∈ S → G.left e ∈ S

private def front (G : Net V E) (S : Finset V) : Finset E :=
  univ.filter fun e => G.left e ∈ S ∧ G.right e ∉ S

private def processed (G : Net V E) (S : Finset V) : Finset E :=
  univ.filter fun e => G.left e ∈ S

omit [DecidableEq E] in
private lemma front_size (hcut : Cuts G) {S : Finset V} (hS : Closed G S)
    (ha : a ∈ S) (hb : b ∉ S) : 3 ≤ (front G S).card := by
  have hp : Proper S := ⟨⟨a, ha⟩, fun h => hb (h.symm ▸ mem_univ b)⟩
  refine (hcut S hp).trans (card_le_card ?_)
  intro e he
  have hx := (mem_filter.mp he).2
  exact mem_filter.mpr ⟨mem_univ _, by
    have := hS e
    tauto⟩

private lemma degree (hcut : Cuts G) {v : V} (hne : v ≠ a) :
    3 ≤ (incoming G v).card + (outgoing G v).card := by
  have hp : Proper ({v} : Finset V) := by
    refine ⟨singleton_nonempty _, fun h => hne ?_⟩
    exact (mem_singleton.mp (h.symm ▸ mem_univ a)).symm
  refine (hcut _ hp).trans ((card_le_card ?_).trans (card_union_le _ _))
  intro e he
  have hx := (mem_filter.mp he).2
  simp only [mem_singleton] at hx
  simp only [mem_union, incoming, outgoing, mem_filter, mem_univ, true_and]
  tauto

omit [Fintype V] [DecidableEq E] in
private lemma front_singleton (hsrc : ∀ e, G.right e ≠ a) :
    front G {a} = outgoing G a := by
  ext e
  simp [front, outgoing, hsrc]

omit [Fintype V] in
private lemma split_front (hloop : G.Loopless) {T : Finset V} {v : V}
    (hv : v ∉ T) (hT : Closed G T) (hS : Closed G (insert v T)) :
    ∃ R : Finset E, Disjoint R (incoming G v) ∧ Disjoint R (outgoing G v) ∧
      front G T = R ∪ incoming G v ∧ front G (insert v T) = R ∪ outgoing G v := by
  let R := (front G T).filter fun e => G.right e ≠ v
  refine ⟨R, disjoint_left.mpr ?_, disjoint_left.mpr ?_, ?_, ?_⟩
  · intro e he hi
    exact (mem_filter.mp he).2 (mem_filter.mp hi).2
  · intro e he ho
    have ht := (mem_filter.mp (mem_filter.mp he).1).2.1
    exact hv ((mem_filter.mp ho).2 ▸ ht)
  · ext e
    by_cases he : G.right e = v
    · have hl : G.left e ∈ insert v T := hS e (by simp [he])
      have hl' := (mem_insert.mp hl).resolve_left (fun h => hloop e (h.trans he.symm))
      simp [R, incoming, front, he, hv, hl']
    simp [R, incoming, he]
  · ext e
    by_cases he : G.left e = v
    · have hn : G.right e ∉ T := fun h => hv (he ▸ hT e h)
      have hne : G.right e ≠ v := fun h => hloop e (he.trans h.symm)
      simp [R, outgoing, front, he, hn, hne]
    simp [R, outgoing, front, he, and_comm, and_left_comm]

omit [Fintype V] in
private lemma processed_card (G : Net V E) {T : Finset V} {v : V} (hv : v ∉ T) :
    (processed G (insert v T)).card = (processed G T).card + (outgoing G v).card := by
  have heq : processed G (insert v T) = processed G T ∪ outgoing G v := by
    ext e
    simp [processed, outgoing, or_comm]
  rw [heq, card_union_of_disjoint]
  exact disjoint_left.mpr fun e he ho => hv ((mem_filter.mp ho).2 ▸ (mem_filter.mp he).2)

private def Controlled (G : Net V E) (a b : V) (D : Finset E) (S : Finset V) : Prop :=
  S.card + 1 ≤ (processed G S).card ∧
    Bound G b (mult G a D) (front G S) (2 ^ ((processed G S).card - S.card))

private lemma controlled_step (hcut : Cuts G) (hloop : G.Loopless)
    {T : Finset V} {v : V} (hv : v ∉ T)
    (ha : a ∈ T) (hb : b ∉ insert v T)
    (hin : ∃ e, G.right e = v) (hout : ∃ e, G.left e = v)
    (hT : Closed G T) (hS : Closed G (insert v T)) (hc : Controlled G a b D T) :
    Controlled G a b D (insert v T) := by
  have hva : v ≠ a := fun h => hv (h.symm ▸ ha)
  have hj : 1 ≤ (incoming G v).card := by
    obtain ⟨e, he⟩ := hin
    exact card_pos.mpr ⟨e, by simp [incoming, he]⟩
  have hq : 1 ≤ (outgoing G v).card := by
    obtain ⟨e, he⟩ := hout
    exact card_pos.mpr ⟨e, by simp [outgoing, he]⟩
  obtain ⟨R, hRI, hRO, hF, hF'⟩ := split_front hloop hv hT hS
  have hnew := front_size hcut hS (mem_insert_of_mem ha) hb
  rw [hF'] at hnew
  obtain ⟨hcard, hold⟩ := hc
  rw [hF] at hold
  unfold Controlled
  rw [processed_card G hv, card_insert_of_notMem hv, hF',
      show (processed G T).card + (outgoing G v).card - (T.card + 1) =
        (processed G T).card - T.card + ((outgoing G v).card - 1) by omega, pow_add]
  refine ⟨by omega, transfer hRI hRO (degree hcut hva) hnew hj hq
    (fun _ he => (mem_filter.mp he).2) ?_ hold⟩
  intro e he
  unfold mult
  rw [(mem_filter.mp he).2]
  split
  · exact count_routes D hva
  · exact Nat.zero_le _

omit [Fintype E] [DecidableEq E] in
private lemma peel {f : V ≃ Fin (Fintype.card V)}
    (htop : ∀ e, f (G.left e) < f (G.right e)) (hsrc : ∀ e, G.right e ≠ a)
    {S : Finset V} (ha : a ∈ S) (hS : Closed G S) (hne : S ≠ {a}) :
    ∃ v ∈ S, v ≠ a ∧ Closed G (S.erase v) := by
  have hn : (S.erase a).Nonempty := by
    by_contra h
    apply hne
    ext x
    rw [mem_singleton]
    exact ⟨fun hx => by
      by_contra hxa
      exact h ⟨x, mem_erase.mpr ⟨hxa, hx⟩⟩, fun he => he.symm ▸ ha⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image (S.erase a) f hn
  refine ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1, ?_⟩
  intro e he
  have hr := (mem_erase.mp he).2
  refine mem_erase.mpr ⟨?_, hS e hr⟩
  intro hl
  have hle := hmax (G.right e) (mem_erase.mpr ⟨hsrc e, hr⟩)
  rw [← hl] at hle
  exact (htop e).not_ge hle

private lemma control {f : V ≃ Fin (Fintype.card V)}
    (htop : ∀ e, f (G.left e) < f (G.right e)) (hsrc : ∀ e, G.right e ≠ a)
    (hin : ∀ v, v ≠ a → ∃ e, G.right e = v) (hout : ∀ v, v ≠ b → ∃ e, G.left e = v)
    (hcut : Cuts G) (hinit : Controlled G a b D {a})
    (S : Finset V) (ha : a ∈ S) (hb : b ∉ S) (hS : Closed G S) :
    Controlled G a b D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases heq : S = {a}
    · exact heq.symm ▸ hinit
    obtain ⟨v, hv, hva, hT⟩ := peel htop hsrc ha hS heq
    have hvb : v ≠ b := fun h => hb (h ▸ hv)
    have ha' := mem_erase.mpr ⟨hva.symm, ha⟩
    have hb' : b ∉ S.erase v := fun h => hb (mem_of_mem_erase h)
    have hprev := ih (S.erase v) (erase_ssubset hv) ha' hb' hT
    have hloop : G.Loopless := fun e h => (htop e).ne (congrArg f h)
    have hstep := controlled_step hcut hloop (notMem_erase v S) ha'
      (by rw [insert_erase hv]; exact hb : b ∉ insert v (S.erase v))
      (hin v hva) (hout v hvb) hT (by rw [insert_erase hv]; exact hS) hprev
    rwa [insert_erase hv] at hstep

private lemma start (hab : a ≠ b) (hsrc : ∀ e, G.right e ≠ a) (hcut : Cuts G) :
    ∃ D : Finset E, Safe G a b D ∧ Controlled G a b D {a} := by
  have hc : Closed G {a} := fun e he => (hsrc e (mem_singleton.mp he)).elim
  have hr := front_size hcut hc (mem_singleton_self a)
    (show b ∉ ({a} : Finset V) from fun h => hab (mem_singleton.mp h).symm)
  rw [front_singleton hsrc] at hr
  obtain ⟨D, hs, hi⟩ := initial hsrc b hr
  have hprocessed : processed G {a} = outgoing G a := by
    ext e
    simp [processed, outgoing]
  refine ⟨D, hs, ?_⟩
  unfold Controlled
  rw [hprocessed, front_singleton hsrc, card_singleton]
  exact ⟨by omega, hi⟩

private lemma finish_count (hab : a ≠ b) (hsnk : ∀ e, G.left e ≠ b)
    (hc : Controlled G a b D (univ.erase b)) :
    (routes G a D b).card ≤ 2 ^ (Fintype.card E - Fintype.card V) := by
  have hprocessed : processed G (univ.erase b) = univ := by
    ext e
    simp [processed, hsnk]
  have hf : front G (univ.erase b) = incoming G b := by
    ext e
    simp [front, incoming, hsnk]
  obtain ⟨hcard, hbound⟩ := hc
  rw [hprocessed, card_erase_of_mem (mem_univ b), card_univ, card_univ] at hcard
  rw [hprocessed, hf, card_erase_of_mem (mem_univ b), card_univ, card_univ] at hbound
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨b⟩
  rcases hbound with h | ⟨_, u, _, _, _, hlight⟩
  · rw [show Fintype.card E - (Fintype.card V - 1) =
        Fintype.card E - Fintype.card V + 1 by omega, pow_succ] at h
    have := count_routes (G := G) D hab.symm
    omega
  · obtain ⟨e, he, _, hne, _⟩ := hlight b
    exact (hne (mem_filter.mp he).2).elim

end PathSelection

open PathSelection in
/-- Lemma 4.2. A list of directed source-sink paths, fixed before the weights
are given. Each path has unit net outflow at the source, unit net inflow at
the sink, and zero net flow elsewhere. Every admissible weighting is positive
along some path on the list. Edge labels distinguish parallel edges. -/
theorem Net.path_selection (G : Net V E) (a b : V) (f : V ≃ Fin (Fintype.card V))
    (hab : a ≠ b) (htop : ∀ e, f (G.left e) < f (G.right e))
    (hsrc : ∀ e, G.right e ≠ a) (hsnk : ∀ e, G.left e ≠ b)
    (hin : ∀ v, v ≠ a → ∃ e, G.right e = v)
    (hout : ∀ v, v ≠ b → ∃ e, G.left e = v)
    (hcut : ∀ S : Finset V, Proper S →
      3 ≤ (univ.filter fun e => ¬ (G.left e ∈ S ↔ G.right e ∈ S)).card) :
    ∃ L : Finset (Finset E), L.card ≤ 2 ^ (Fintype.card E - Fintype.card V) ∧
      (∀ P ∈ L, ∀ v : V,
        (∑ e ∈ P, ((if G.left e = v then (1 : ℝ) else 0) -
          (if G.right e = v then 1 else 0))) =
        (if a = v then 1 else 0) - (if b = v then 1 else 0)) ∧
      ∀ w : E → ℝ, (∀ e, 0 ≤ w e ∧ w e < 1) →
        1 ≤ (∑ e : E with G.left e = a, w e) →
        (∀ S : Finset V, a ∈ S → b ∉ S →
          0 < (∑ e : E with G.left e ∈ S ∧ G.right e ∉ S, w e) -
              (∑ e : E with G.left e ∉ S ∧ G.right e ∈ S, w e)) →
        ∃ P ∈ L, ∀ e ∈ P, 0 < w e := by
  obtain ⟨D, hs, hi⟩ := start hab hsrc hcut
  have hclosed : Closed G (univ.erase b) := fun e _ =>
    mem_erase.mpr ⟨hsnk e, mem_univ _⟩
  have hc := control htop hsrc hin hout hcut hi (univ.erase b)
    (mem_erase.mpr ⟨hab, mem_univ _⟩) (notMem_erase _ _) hclosed
  refine ⟨routes G a D b, finish_count hab hsnk hc, ?_, positive hs⟩
  exact fun P hp v => (mem_routes.mp hp).flow htop v

end Networks
