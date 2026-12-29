-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Circular
public import Networks.Condensation
public import Networks.FiveCountCore
public import Mathlib.Data.Fintype.BigOperators

/-! # A complete five-vertex subgraph with a sixth vertex meeting two neighbors -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net

set_option autoImplicit false

namespace CompleteFive
open Four

variable {V E : Type} {G : Net V E} {r u : V}

/-- Choose one edge for each pair in the five-clique, allowing parallel edges. -/
lemma select_complete [DecidableEq E] (g : Fin 5 → V) (hg : Function.Injective g)
    (hadj : ∀ i j, i ≠ j → G.Adj (g i) (g j)) :
    ∃ D : Finset E, Complete G g D := by
  let P := {p : Fin 5 × Fin 5 // p.1 < p.2}
  have n : Fintype.card P = 10 := by
    unfold P
    rw [Fintype.card_subtype]
    decide
  have h (p : P) : ∃ e, Link G (g p.val.1) (g p.val.2) e :=
    hadj _ _ p.property.ne
  let pick := fun p => (h p).choose
  have hp (p) : Link G (g p.val.1) (g p.val.2) (pick p) := (h p).choose_spec
  refine ⟨univ.image pick, hg, card_image_le.trans (by rw [card_univ, n]), ?_, ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · let p : P := ⟨(i,j), hlt⟩
      exact ⟨pick p, mem_image_of_mem _ (mem_univ p), hp p⟩
    · let p : P := ⟨(j,i), hgt⟩
      exact ⟨pick p, mem_image_of_mem _ (mem_univ p), (hp p).symm⟩
  · intro e he
    obtain ⟨p, _, rfl⟩ := mem_image.mp he
    rcases hp p with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩
    · exact ⟨⟨_, hl⟩, ⟨_, hr⟩⟩

/-- Three edges at the sixth vertex. The first edge has a neighbor
distinct from both of the others. The other two may be parallel. -/
structure Fan (G : Net V E) (r u : V) where
  v : V
  w : V
  e : E
  p : E
  q : E
  le : Link G r u e
  lp : Link G r v p
  lq : Link G r w q
  ru : r ≠ u
  rv : r ≠ v
  rw : r ≠ w
  uv : u ≠ v
  uw : u ≠ w
  ep : e ≠ p
  eq : e ≠ q
  pq : p ≠ q

lemma select_fan [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (ht : G.TripleCut) {g : Fin 5 → V} (hg : Function.Injective g)
    (hr : ∀ i, r ≠ g i)
    (hn : ∃ i j, i ≠ j ∧ G.Adj r (g i) ∧ G.Adj r (g j)) :
    ∃ i, Nonempty (Fan G r (g i)) := by
  obtain ⟨i, j, hij, ⟨e, he⟩, ⟨p, hp⟩⟩ := hn
  have huv := hg.ne hij
  have hep : e ≠ p := by grind
  have proper : Proper ({r} : Finset V) := by
    refine ⟨singleton_nonempty _, fun h => hr i ?_⟩
    have : g i ∈ ({r} : Finset V) := h.symm ▸ mem_univ _
    exact (mem_singleton.mp this).symm
  have hlt : ({e,p} : Finset E).card < 3 := by simp [hep]
  obtain ⟨q, hq, hqp⟩ := exists_mem_notMem_of_card_lt_card (hlt.trans_le (ht _ proper))
  simp only [mem_insert, mem_singleton, not_or] at hqp
  have hx := (mem_filter.mp hq).2
  simp only [mem_singleton] at hx
  have hw : ∃ w, r ≠ w ∧ Link G r w q := by
    by_cases hl : G.left q = r
    · exact ⟨G.right q, fun h => hx (iff_of_true hl h.symm), .inl ⟨hl, rfl⟩⟩
    · have hright : G.right q = r := by
        by_contra h
        exact hx (iff_of_false hl h)
      exact ⟨G.left q, Ne.symm hl, .inr ⟨rfl, hright⟩⟩
  obtain ⟨w, hrw, lq⟩ := hw
  by_cases h : g i = w
  · subst w
    exact ⟨j, ⟨⟨g i, g i, p, e, q, hp, he, lq, hr j, hr i, hr i,
      huv.symm, huv.symm, hep.symm, Ne.symm hqp.2, Ne.symm hqp.1⟩⟩⟩
  · exact ⟨i, ⟨⟨g j, w, e, p, q, he, hp, lq, hr i, hr j, hrw,
      huv, h, hep, Ne.symm hqp.1, Ne.symm hqp.2⟩⟩⟩

namespace Fan

def weight3 (t : Tri) := bit t.1 + bit t.2.1 + bit t.2.2

def layer3 (k : ℕ) : Finset Tri := univ.filter fun t => weight3 t = k

/-- Among the three choices of the singleton or doubleton at most two
have the prescribed first bit. Extreme indegrees have just one choice. -/
lemma budget (k : ℕ) (b : Bool) :
    (∑ t ∈ layer3 k, if t.1 = b then 24 else 14 : ℕ) ≤ 62 := by
  by_cases hk : k ≤ 3
  · have h : ∀ i : Fin 4, ∀ a : Bool,
        (∑ t ∈ layer3 i.val, if t.1 = a then 24 else 14 : ℕ) ≤ 62 := by decide
    exact h ⟨k, by omega⟩ b
  · have h : ∀ t, weight3 t ≤ 3 := by decide
    have he : layer3 k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      exact hk ((mem_filter.mp ht).2 ▸ h t)
    simp [he]

variable [DecidableEq V] [DecidableEq E] (A : Fan G r u)

def edges : Finset E := {A.e, A.p, A.q}

def bits (o : E → Bool) : Tri :=
  (towards G r o A.e, towards G r o A.p, towards G r o A.q)

omit [DecidableEq V] in
lemma card_edges : A.edges.card = 3 := by simp [edges, A.ep, A.eq, A.pq]

lemma agree {o p : E → Bool} (h : A.bits o = A.bits p) :
    ∀ e ∈ A.edges, o e = p e := by
  simp only [bits, Prod.mk.injEq] at h
  intro e he
  simp only [edges, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact A.le.towards_inj A.ru h.1
  · exact A.lp.towards_inj A.rv h.2.1
  · exact A.lq.towards_inj A.rw h.2.2

lemma scores (o : E → Bool) :
    score G A.edges o r = weight3 (A.bits o) ∧
    score G A.edges o u = bit (!(A.bits o).1) := by
  have he : A.e ∉ ({A.p, A.q} : Finset E) := by simp [A.ep, A.eq]
  have hp : A.p ∉ ({A.q} : Finset E) := by simp [A.pq]
  simp only [score, edges, sum_insert he, sum_insert hp, sum_singleton, A.le.contribution A.ru,
    A.lp.contribution A.rv, A.lq.contribution A.rw, A.ru, A.uv.symm, A.uw.symm, ite_true,
    ite_false, add_zero, bits, weight3, add_assoc, and_self]

end Fan

variable [DecidableEq V] [DecidableEq E] [Fintype E]

/-- Subtracting the fixed outside contribution leaves a common demand. -/
lemma FixedOff.common {S : Finset E} {L : Finset (E → Bool)} {c : V → ℕ}
    (hf : FixedOff S L) (hd : ∀ o ∈ L, G.indeg o = c) {p : E → Bool} (hp : p ∈ L) :
    ∀ o ∈ L, score G S o = score G S p := by
  intro o ho
  have he : score G Sᶜ o = score G Sᶜ p :=
    score_congr fun e h => hf o ho p hp e (mem_compl.mp h)
  funext v
  have sum (q) (hq : q ∈ L) : score G S q v + score G Sᶜ q v = c v := by
    rw [← hd q hq, indeg, card_filter, score, score, sum_add_sum_compl]
  have h := sum o ho
  rw [he] at h
  exact Nat.add_right_cancel (h.trans (sum p hp).symm)

namespace Fan

variable {g : Fin 5 → V} {D : Finset E} {i : Fin 5}
  (A : Fan G r (g i)) (H : Complete G g D) (hr : ∀ j, r ≠ g j)

omit [DecidableEq V] [Fintype E] in
include H hr in
lemma disjoint : Disjoint D A.edges := by
  apply disjoint_left.mpr
  intro e he ha
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := H.inside e he
  have := hr j
  have := hr k
  have := A.le
  have := A.lp
  have := A.lq
  simp only [edges, mem_insert, mem_singleton] at ha
  grind [Link]

omit [Fintype E] in
include H hr in
lemma total_root (o : E → Bool) :
    score G (D ∪ A.edges) o r = weight3 (A.bits o) := by
  rw [score_union (A.disjoint H hr), (A.scores o).1]
  have h : score G D o r = 0 := by
    apply sum_eq_zero
    intro e he
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := H.inside e he
    cases ho : o e <;> simp [head, ho, hj, hk, (hr j).symm, (hr k).symm]
  rw [h, zero_add]

include H hr in
/-- In each class with the extra edges fixed, split by the three bits at
the sixth vertex. Balance on the five-clique determines the first bit. -/
lemma bound {L : Finset (E → Bool)} {c : V → ℕ}
    (hd : ∀ o ∈ L, G.indeg o = c) (hf : FixedOff (D ∪ A.edges) L) :
    L.card ≤ 62 := by
  rcases L.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · simp [h]
  let d := score G (D ∪ A.edges) p
  let b := decide (d (g i) = 2)
  let F (t : Tri) := L.filter fun o => A.bits o = t
  have hs (o) (ho : o ∈ L) : score G (D ∪ A.edges) o = d := hf.common hd hp o ho
  have total : L.card = ∑ t ∈ layer3 (d r), (F t).card := by
    apply card_eq_sum_card_fiberwise (f := A.bits)
    intro o ho
    exact mem_filter.mpr ⟨mem_univ _, (A.total_root H hr o).symm.trans (congrFun (hs o ho) r)⟩
  rw [total]
  refine le_trans (sum_le_sum ?_) (budget (d r) b)
  intro t _
  rcases (F t).eq_empty_or_nonempty with h | ⟨o, ho⟩
  · rw [h, card_empty]
    exact Nat.zero_le _
  have fix : FixedOff D (F t) := by
    intro q hq s hs e he
    obtain ⟨hq, wq⟩ := mem_filter.mp hq
    obtain ⟨hs, ws⟩ := mem_filter.mp hs
    by_cases h : e ∈ A.edges
    · exact A.agree (wq.trans ws.symm) e h
    · exact hf q hq s hs e (by simp [he, h])
  have deg (q) (hq : q ∈ F t) := hd q (mem_filter.mp hq).1
  obtain ⟨h24, h14⟩ := H.bounds deg fix (fix.common deg ho)
  split
  · exact h24
  · rename_i hne
    apply h14
    intro balanced
    apply hne
    obtain ⟨ho, wo⟩ := mem_filter.mp ho
    have eq := congrFun (hs o ho) (g i)
    rw [score_union (A.disjoint H hr), balanced i, (A.scores o).2, wo] at eq
    unfold b
    rw [← eq]
    cases t.1 <;> rfl

end Fan

/-- Each assignment on the unselected edges costs at most the
specified number of completions. -/
lemma count_le_of_fixed [Fintype V] (S : Finset E) (c : V → ℕ) {M : ℕ}
    (h : ∀ L : Finset (E → Bool), (∀ o ∈ L, G.indeg o = c) → FixedOff S L → L.card ≤ M) :
    G.count c ≤ M * 2 ^ Sᶜ.card := by
  let L := univ.filter fun o : E → Bool => G.indeg o = c
  let rest (o : E → Bool) : ↥(Sᶜ) → Bool := fun e => o e
  let F (b : ↥(Sᶜ) → Bool) := L.filter fun o => rest o = b
  have total : L.card = ∑ b, (F b).card :=
    card_eq_sum_card_fiberwise (f := rest) (fun _ _ => mem_univ _)
  have per (b) : (F b).card ≤ M := by
    apply h
    · intro o ho
      exact (mem_filter.mp (mem_filter.mp ho).1).2
    · intro o ho p hp e he
      have eq : rest o = rest p := (mem_filter.mp ho).2.trans (mem_filter.mp hp).2.symm
      exact congrFun eq ⟨e, mem_compl.mpr he⟩
  change L.card ≤ _
  rw [total]
  calc
    _ ≤ ∑ _b : ↥(Sᶜ) → Bool, M := sum_le_sum fun b _ => per b
    _ = M * 2 ^ Sᶜ.card := by
      rw [sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, Nat.mul_comm]

end CompleteFive

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Net V E} {b : V → ℝ}

/-- Section 5, the complete five-vertex subgraph case with two distinct
neighbors at the sixth vertex. The thirteen selected edges cost at most
62 orientations per assignment on the other edges. -/
theorem Valid.count_lt_quarter_of_hasFive (_hv : G.Valid b) (ht : G.TripleCut)
    (f : Option (Fin 5) ≃ V)
    (hk : ∀ i j, i ≠ j → G.Adj (f (some i)) (f (some j)))
    (hn : ∃ i j, i ≠ j ∧ G.Adj (f none) (f (some i)) ∧ G.Adj (f none) (f (some j))) :
    ∀ c : V → ℕ, 4 * G.count c < 2 ^ G.dim := by
  let g (i : Fin 5) := f (some i)
  have hg : Function.Injective g := fun _ _ h => Option.some.inj (f.injective h)
  have hr (i) : f none ≠ g i := f.injective.ne (by simp)
  obtain ⟨D, H⟩ := CompleteFive.select_complete g hg hk
  obtain ⟨i, ⟨A⟩⟩ := CompleteFive.select_fan ht hg hr hn
  let S := D ∪ A.edges
  have size : S.card = 13 := by
    unfold S
    rw [card_union_of_disjoint (A.disjoint H hr), H.card, A.card_edges]
  have n : Fintype.card V = 6 := by rw [← Fintype.card_congr f]; simp
  have dim : G.dim = 8 + Sᶜ.card := by
    have := card_add_card_compl S
    unfold Net.dim
    omega
  intro c
  have count : G.count c ≤ 62 * 2 ^ Sᶜ.card :=
    CompleteFive.count_le_of_fixed S c fun _ hd hf => A.bound H hr hd hf
  calc
    _ ≤ 4 * (62 * 2 ^ Sᶜ.card) := Nat.mul_le_mul_left 4 count
    _ < 2 ^ G.dim := by
      rw [← Nat.mul_assoc, dim, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

end Net
end Networks

