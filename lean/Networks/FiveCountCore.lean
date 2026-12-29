-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.FourCount
public import Mathlib.Data.Fintype.BigOperators

/-! # Exposing four edges of a complete five-vertex subgraph -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net.CompleteFive

open Four
set_option autoImplicit false

variable {V E : Type} [DecidableEq V] {G : Net V E}

/-- Number of heads at a vertex from a specified set of edges. -/
def score (G : Net V E) (S : Finset E) (o : E → Bool) (v : V) : ℕ :=
  ∑ e ∈ S, if G.head o e = v then 1 else 0

lemma score_congr {S : Finset E} {o p : E → Bool} (h : ∀ e ∈ S, o e = p e) :
    score G S o = score G S p := by
  funext v
  exact sum_congr rfl fun e he => by rw [head, head, h e he]

lemma score_union [DecidableEq E] {S T : Finset E} (h : Disjoint S T)
    (o : E → Bool) (v : V) :
    score G (S ∪ T) o v = score G S o v + score G T o v :=
  sum_union h

/-- A family agrees on every edge outside the specified set. -/
def FixedOff (S : Finset E) (L : Finset (E → Bool)) : Prop :=
  ∀ o ∈ L, ∀ p ∈ L, ∀ e ∉ S, o e = p e

abbrev Word := Bool × Bool × Bool × Bool

def weight (w : Word) := bit w.1 + bit w.2.1 + bit w.2.2.1 + bit w.2.2.2

def layer (k : ℕ) : Finset Word := univ.filter fun w => weight w = k

lemma layer_card (k : ℕ) : (layer k).card ≤ 6 := by
  by_cases hk : k ≤ 4
  · have h : ∀ i : Fin 5, (layer i.val).card ≤ 6 := by decide
    exact h ⟨k, by omega⟩
  · have h : ∀ w, weight w ≤ 4 := by decide
    have he : layer k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      exact hk ((mem_filter.mp hw).2 ▸ h w)
    simp [he]

lemma layer_small {k : ℕ} (hk : k < 2) :
    (∑ w ∈ layer k, if w.1 then 2 else 4 : ℕ) ≤ 14 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide

variable [DecidableEq E] {r a x y z : V}

/-- Four labelled edges from the exposed vertex to the remaining clique. -/
structure Spokes (G : Net V E) (r a x y z : V) where
  ea : E
  ex : E
  ey : E
  ez : E
  la : Link G r a ea
  lx : Link G r x ex
  ly : Link G r y ey
  lz : Link G r z ez
  na : r ≠ a
  nx : r ≠ x
  ny : r ≠ y
  nz : r ≠ z
  ha : ea ∉ ({ex, ey, ez} : Finset E)
  hx : ex ∉ ({ey, ez} : Finset E)
  hy : ey ∉ ({ez} : Finset E)

namespace Spokes
variable (S : Spokes G r a x y z) (K : Clique G a x y z)

def edges : Finset E := {S.ea, S.ex, S.ey, S.ez}

def word (o : E → Bool) : Word :=
  (towards G r o S.ea, towards G r o S.ex, towards G r o S.ey, towards G r o S.ez)

omit [DecidableEq V] in
lemma card_edges : S.edges.card = 4 := by
  simp [edges, S.ha, S.hx, S.hy]

lemma agree {o p : E → Bool} (h : S.word o = S.word p) :
    ∀ e ∈ S.edges, o e = p e := by
  simp only [word, Prod.mk.injEq] at h
  intro e he
  simp only [edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact S.la.towards_inj S.na h.1
  · exact S.lx.towards_inj S.nx h.2.1
  · exact S.ly.towards_inj S.ny h.2.2.1
  · exact S.lz.towards_inj S.nz h.2.2.2

lemma score_root (o : E → Bool) : score G S.edges o r = weight (S.word o) := by
  simp only [score, edges, sum_insert S.ha, sum_insert S.hx, sum_insert S.hy,
    sum_singleton, S.la.contribution S.na, S.lx.contribution S.nx, S.ly.contribution S.ny,
    S.lz.contribution S.nz, ite_true, weight, word, add_assoc]

include K in
lemma score_first (o : E → Bool) : score G S.edges o a = bit (!(S.word o).1) := by
  simp only [score, edges, sum_insert S.ha, sum_insert S.hx, sum_insert S.hy,
    sum_singleton, S.la.contribution S.na, S.lx.contribution S.nx, S.ly.contribution S.ny,
    S.lz.contribution S.nz, S.na, K.nax.symm, K.nay.symm, K.naz.symm, ite_true, ite_false,
    word, add_zero]

omit [DecidableEq V] in
include S in
lemma core_avoids (e : E) (he : e ∈ K.core) :
    G.left e ≠ r ∧ G.right e ≠ r := by
  have := S.na
  have := S.nx
  have := S.ny
  have := S.nz
  have := K.lax
  have := K.lay
  have := K.lxy
  have := K.laz
  have := K.lxz
  have := K.lyz
  simp only [Clique.core, mem_insert, mem_singleton] at he
  grind [Link]

omit [DecidableEq V] in
lemma disjoint : Disjoint K.core S.edges := by
  apply disjoint_left.mpr
  intro e he hs
  obtain ⟨hl, hr⟩ := S.core_avoids K e he
  have := S.la
  have := S.lx
  have := S.ly
  have := S.lz
  simp only [edges, mem_insert, mem_singleton] at hs
  grind [Link]

lemma total_root (o : E → Bool) :
    score G (K.core ∪ S.edges) o r = weight (S.word o) := by
  rw [score_union (S.disjoint K), S.score_root]
  have h : score G K.core o r = 0 := by
    apply sum_eq_zero
    intro e he
    obtain ⟨hl, hr⟩ := S.core_avoids K e he
    cases ho : o e <;> simp [head, ho, hl, hr]
  rw [h, zero_add]

end Spokes

variable [Fintype E]

/-- At fixed outside bits the K₄ admits four completions. If all three
incident edges point to a specified vertex, only two remain. -/
lemma four_bound (K : Clique G a x y z) {L : Finset (E → Bool)} {c : V → ℕ}
    (hd : ∀ o ∈ L, G.indeg o = c) (hf : FixedOff K.core L) :
    L.card ≤ 4 ∧ ((∀ o ∈ L, 3 ≤ score G K.core o a) → L.card ≤ 2) := by
  rcases L.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · simp [h]
  have hr (o) (ho : o ∈ L) : K.rest o = K.rest p := by
    funext e
    exact hf o ho p hp e (mem_compl.mp e.property)
  have inj : Set.InjOn K.tri ↑L := by
    intro o ho q hq he
    exact K.tri_injective ((hd o ho).trans (hd q hq).symm) ((hr o ho).trans (hr q hq).symm) he
  constructor
  · have maps : Set.MapsTo K.tri ↑L ↑(K.possible c (K.rest p)) :=
      fun o ho => K.tri_mem (hd o ho) (hr o ho)
    exact (card_le_card_of_injOn _ maps inj).trans (triangles_card _ _ _).1
  · intro high
    have small : (univ.filter fun t : Tri => 2 ≤ scoreA t).card ≤ 2 := by decide
    refine le_trans (card_le_card_of_injOn K.tri ?_ inj) small
    intro o ho
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hs : G.indeg o a = K.outside (K.rest o) a + score G K.core o a := K.split_indeg o a
    have ha := (K.scores o).1
    have hb : bit (towards G a o K.az) ≤ 1 := (by decide : ∀ b, bit b ≤ 1) _
    have := high o ho
    omega

namespace Spokes
variable (S : Spokes G r a x y z) (K : Clique G a x y z)

/-- Group by the four edges to the exposed vertex. A demand below two
there and above two at its first neighbor saves at least two completions. -/
lemma bounds {L : Finset (E → Bool)} {c d : V → ℕ}
    (hd : ∀ o ∈ L, G.indeg o = c)
    (hf : FixedOff (K.core ∪ S.edges) L)
    (hs : ∀ o ∈ L, score G (K.core ∪ S.edges) o = d) :
    L.card ≤ 24 ∧ (d r < 2 → 3 ≤ d a → L.card ≤ 14) := by
  let F (w : Word) := L.filter fun o => S.word o = w
  have total : L.card = ∑ w ∈ layer (d r), (F w).card := by
    apply card_eq_sum_card_fiberwise (f := S.word)
    intro o ho
    exact mem_filter.mpr ⟨mem_univ _, (S.total_root K o).symm.trans (congrFun (hs o ho) r)⟩
  have per (w : Word) : (F w).card ≤ 4 ∧ (3 ≤ d a → w.1 = true → (F w).card ≤ 2) := by
    have fix : FixedOff K.core (F w) := by
      intro o ho p hp e he
      obtain ⟨ho, wo⟩ := mem_filter.mp ho
      obtain ⟨hp, wp⟩ := mem_filter.mp hp
      by_cases h : e ∈ S.edges
      · exact S.agree (wo.trans wp.symm) e h
      · exact hf o ho p hp e (by simp [he, h])
    obtain ⟨h4, h2⟩ := four_bound K (fun o ho => hd o (mem_filter.mp ho).1) fix
    refine ⟨h4, fun high hw => h2 ?_⟩
    intro o ho
    obtain ⟨ho, wo⟩ := mem_filter.mp ho
    rw [← hs o ho, score_union (S.disjoint K), S.score_first K, wo, hw] at high
    simpa [bit] using high
  rw [total]
  constructor
  · calc
      _ ≤ ∑ _w ∈ layer (d r), 4 := sum_le_sum fun w _ => (per w).1
      _ = (layer (d r)).card * 4 := by simp
      _ ≤ 24 := Nat.mul_le_mul_right 4 (layer_card _)
  · intro low high
    refine le_trans (sum_le_sum ?_) (layer_small low)
    intro w _
    split
    · exact (per w).2 high ‹_›
    · exact (per w).1

end Spokes

/-- One edge for each unordered pair among the five named vertices. -/
structure Complete (G : Net V E) (g : Fin 5 → V) (D : Finset E) : Prop where
  inj : Function.Injective g
  size : D.card ≤ 10
  link : ∀ i j, i ≠ j → ∃ e ∈ D, Link G (g i) (g j) e
  inside : ∀ e ∈ D, (∃ i, G.left e = g i) ∧ (∃ j, G.right e = g j)

namespace Complete
variable {g : Fin 5 → V} {D : Finset E} (H : Complete G g D)

private lemma remaining (i j : Fin 5) (hij : i ≠ j) :
    ∃ k l m : Fin 5, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ l ≠ k ∧
      m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  have h₂ : ({i,j} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card := by
    simp [hij]
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card h₂
  have h₃ : (insert k {i,j} : Finset (Fin 5)).card < (univ : Finset (Fin 5)).card := by
    rw [card_insert_of_notMem hk]
    simp [hij]
  obtain ⟨l, _, hl⟩ := exists_mem_notMem_of_card_lt_card h₃
  have h₄ : (insert l (insert k {i,j}) : Finset (Fin 5)).card <
      (univ : Finset (Fin 5)).card := by
    rw [card_insert_of_notMem hl, card_insert_of_notMem hk]
    simp [hij]
  obtain ⟨m, _, hm⟩ := exists_mem_notMem_of_card_lt_card h₄
  simp only [mem_insert, mem_singleton, not_or] at hk hl hm
  exact ⟨k, l, m, hk.1, hk.2, hl.2.1, hl.2.2, hl.1,
    hm.2.2.1, hm.2.2.2, hm.2.1, hm.1⟩

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
private lemma distinct_links {e t : E} {u v w : V}
    (h : Link G u v e) (h' : Link G u w t) (hne : v ≠ w) : e ≠ t := by
  grind [Link]

omit [DecidableEq V] [Fintype E] in
include H in
/-- The exposed vertex and the distinguished neighbor can be chosen
after learning the demand. -/
lemma expose {i j : Fin 5} (hij : i ≠ j) :
    ∃ x y z : V, ∃ (K : Clique G (g j) x y z) (S : Spokes G (g i) (g j) x y z),
      K.core ∪ S.edges = D := by
  obtain ⟨k, l, m, hki, hkj, hli, hlj, hlk, hmi, hmj, hmk, hml⟩ := remaining i j hij
  obtain ⟨ax, dax, lax⟩ := H.link j k hkj.symm
  obtain ⟨ay, day, lay⟩ := H.link j l hlj.symm
  obtain ⟨xy, dxy, lxy⟩ := H.link k l hlk.symm
  obtain ⟨az, daz, laz⟩ := H.link j m hmj.symm
  obtain ⟨xz, dxz, lxz⟩ := H.link k m hmk.symm
  obtain ⟨yz, dyz, lyz⟩ := H.link l m hml.symm
  let K : Clique G (g j) (g k) (g l) (g m) :=
    ⟨ax, ay, xy, az, xz, yz, lax, lay, lxy, laz, lxz, lyz, H.inj.ne hkj.symm,
      H.inj.ne hlj.symm, H.inj.ne hlk.symm, H.inj.ne hmj.symm, H.inj.ne hmk.symm,
      H.inj.ne hml.symm⟩
  obtain ⟨ea, dea, la⟩ := H.link i j hij
  obtain ⟨ex, dex, lx⟩ := H.link i k hki.symm
  obtain ⟨ey, dey, ly⟩ := H.link i l hli.symm
  obtain ⟨ez, dez, lz⟩ := H.link i m hmi.symm
  let S : Spokes G (g i) (g j) (g k) (g l) (g m) :=
    ⟨ea, ex, ey, ez, la, lx, ly, lz, H.inj.ne hij, H.inj.ne hki.symm,
      H.inj.ne hli.symm, H.inj.ne hmi.symm,
      by simp [distinct_links la lx K.nax, distinct_links la ly K.nay, distinct_links la lz K.naz],
      by simp [distinct_links lx ly K.nxy, distinct_links lx lz K.nxz],
      by simp [distinct_links ly lz K.nyz]⟩
  refine ⟨g k, g l, g m, K, S, eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    simp only [Clique.core, Spokes.edges, K, S, mem_union, mem_insert, mem_singleton] at he
    rcases he with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> assumption
  · rw [card_union_of_disjoint (S.disjoint K), K.core_card, S.card_edges]
    exact H.size

omit [DecidableEq V] [Fintype E] in
include H in
lemma card : D.card = 10 := by
  obtain ⟨_, _, _, K, S, he⟩ := H.expose (show (0 : Fin 5) ≠ 1 by decide)
  rw [← he, card_union_of_disjoint (S.disjoint K), K.core_card, S.card_edges]

omit [Fintype E] in
include H in
lemma sum_score (o : E → Bool) : ∑ i, score G D o (g i) = 10 := by
  unfold score
  rw [sum_comm]
  have h (e) (he : e ∈ D) : ∃ i, G.head o e = g i := by
    unfold head
    split
    · exact (H.inside e he).1
    · exact (H.inside e he).2
  calc
    _ = ∑ _e ∈ D, 1 := by
      apply sum_congr rfl
      intro e he
      obtain ⟨i, hi⟩ := h e he
      simp [hi, H.inj.eq_iff]
    _ = 10 := by simp [H.card]

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
private lemma low_high {d : Fin 5 → ℕ} (hs : ∑ i, d i = 10) (hu : ¬ ∀ i, d i = 2) :
    ∃ i j, i ≠ j ∧ d i < 2 ∧ 3 ≤ d j := by
  have ht : (∑ _i : Fin 5, 2 : ℕ) = 10 := by simp
  obtain ⟨w, hw⟩ := not_forall.mp hu
  have hl : ∃ i, d i < 2 := by
    by_contra! h
    have := h w
    have h' : (∑ _i : Fin 5, 2 : ℕ) < ∑ i, d i :=
      sum_lt_sum (fun i _ => h i) ⟨w, mem_univ _, by omega⟩
    omega
  have hh : ∃ j, 3 ≤ d j := by
    by_contra! h
    have := h w
    have h' : (∑ i, d i) < ∑ _i : Fin 5, 2 :=
      sum_lt_sum (fun i _ => Nat.le_of_lt_succ (h i)) ⟨w, mem_univ _, by omega⟩
    omega
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hh
  exact ⟨i, j, fun he => by subst j; omega, hi, hj⟩

include H in
/-- For fixed outside orientations and indegrees, only the balanced list
can have more than fourteen completions. -/
lemma bounds {L : Finset (E → Bool)} {c d : V → ℕ}
    (hd : ∀ o ∈ L, G.indeg o = c) (hf : FixedOff D L) (hs : ∀ o ∈ L, score G D o = d) :
    L.card ≤ 24 ∧ ((¬ ∀ i, d (g i) = 2) → L.card ≤ 14) := by
  have exposed (i j) (h : i ≠ j) :
      L.card ≤ 24 ∧ (d (g i) < 2 → 3 ≤ d (g j) → L.card ≤ 14) := by
    obtain ⟨_, _, _, K, S, he⟩ := H.expose h
    exact S.bounds K hd (he.symm ▸ hf) (by rw [he]; exact hs)
  refine ⟨(exposed 0 1 (by decide)).1, fun hu => ?_⟩
  rcases L.eq_empty_or_nonempty with h | ⟨o, ho⟩
  · simp [h]
  have sum : ∑ i, d (g i) = 10 := by rw [← hs o ho]; exact H.sum_score o
  obtain ⟨i, j, hij, hi, hj⟩ := low_high (d := fun i => d (g i)) sum hu
  exact (exposed i j hij).2 hi hj

end Complete
end Net.CompleteFive
end Networks
