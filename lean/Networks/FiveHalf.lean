-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.FiveHalfCount
public import Networks.FiveHalfLift

/-! # Lemma 4.1 in the presence of a K₂,₃ minor and no K₄ minor -/
@[expose] public section
noncomputable section
open Finset
namespace Networks
namespace Net

variable {V E : Type}
variable {G : Net V E}

namespace Five

variable {C B : Type} {q : V → C}

private lemma symm {i j : C} (h : G.Linked q i j) : G.Linked q j i := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,he.symm⟩

private lemma map_link (f : C → B) {i j : C} (h : G.Linked q i j) :
    G.Linked (f ∘ q) (f i) (f j) := by
  obtain ⟨e, ⟨hl,hr⟩ | ⟨hl,hr⟩⟩ := h
  · exact ⟨e, Or.inl ⟨congrArg f hl, congrArg f hr⟩⟩
  · exact ⟨e, Or.inr ⟨congrArg f hl, congrArg f hr⟩⟩

variable [Fintype V] [DecidableEq V]

/-- Merging mutually adjacent branches preserves the cut characterization. -/
private lemma merge_branches (hq : G.Branches q) (f : C → B)
    (hf : Function.Surjective f)
    (hadj : ∀ a b, a ≠ b → f a = f b → G.Linked q a b) :
    G.Branches (f ∘ q) := by
  classical
  refine ⟨hf.comp hq.1, ?_⟩
  rintro S ⟨v,hv,w,hw,heq⟩
  by_cases hs : ∃ u ∈ S, ∃ z ∉ S, q u = q z
  · obtain ⟨e,he,hc⟩ := hq.2 S hs
    exact ⟨e,congrArg f he,hc⟩
  have same (u z : V) (hu : u ∈ S) (h : q u = q z) : z ∈ S :=
    by_contra fun hz => hs ⟨u,hu,z,hz,h⟩
  have hne : q v ≠ q w := fun h => hw (same v w hv h)
  obtain ⟨e,⟨hl,hr⟩ | ⟨hl,hr⟩⟩ := hadj _ _ hne heq
  · refine ⟨e,?_,fun hc => hw (same _ _ (hc.mp (same _ _ hv hl.symm)) hr)⟩
    simpa only [Function.comp_apply, hl, hr] using heq
  · refine ⟨e,?_,fun hc => hw (same _ _ (hc.mpr (same _ _ hv hr.symm)) hl)⟩
    simpa only [Function.comp_apply, hl, hr] using heq.symm

/-- Keep leaves i and j separate. Merge the third leaf with hub false. -/
private def merge (i j : Fin 3) : Branch → Fin 4
  | .inl false => 0
  | .inl true => 1
  | .inr x => if x = i then 2 else if x = j then 3 else 0

private lemma third {i j : Fin 3} (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have hs : (univ : Finset (Fin 3)) ⊆ {i,j} := by
    intro k _
    by_cases he : k = i
    · simp [he]
    · simp [h k he]
  have := card_le_card hs
  simp [hij] at this

variable {q : V → Branch}

omit [Fintype V] [DecidableEq V] in
private lemma merge_link (hl : ∀ a j, G.Linked q (.inl a) (.inr j))
    {i j : Fin 3} (hij : i ≠ j) (x y : Branch) (hne : x ≠ y)
    (he : merge i j x = merge i j y) : G.Linked q x y := by
  rcases x with a | u <;> rcases y with d | v
  · cases a <;> cases d <;> simp_all [merge]
  · exact hl _ _
  · exact symm (hl _ _)
  · have huv : u ≠ v := fun h => hne (congrArg Sum.inr h)
    simp only [merge] at he
    split_ifs at he <;> omega

/-- An edge between two leaves would complete a K₄ after the merge. -/
theorem no_leaf_link (hq : G.Branches q) (hl : ∀ a j, G.Linked q (.inl a) (.inr j))
    (h4 : ¬G.HasFour) {i j : Fin 3} (hij : i ≠ j) : ¬G.Linked q (.inr i) (.inr j) := by
  intro h
  obtain ⟨k,hki,hkj⟩ := third hij
  have onto : Function.Surjective (merge i j) := by
    intro z
    fin_cases z
    · exact ⟨.inl false,rfl⟩
    · exact ⟨.inl true,rfl⟩
    · exact ⟨.inr i,by simp [merge]⟩
    · exact ⟨.inr j,by simp [merge, hij.symm]⟩
  apply h4
  refine ⟨merge i j ∘ q, merge_branches hq _ onto (merge_link hl hij), ?_⟩
  have l01 : G.Linked (merge i j ∘ q) 0 1 := by
    simpa [merge, hki, hkj] using map_link (merge i j) (symm (hl true k))
  have l02 : G.Linked (merge i j ∘ q) 0 2 := by
    simpa [merge] using map_link (merge i j) (hl false i)
  have l03 : G.Linked (merge i j ∘ q) 0 3 := by
    simpa [merge, hij.symm] using map_link (merge i j) (hl false j)
  have l12 : G.Linked (merge i j ∘ q) 1 2 := by
    simpa [merge] using map_link (merge i j) (hl true i)
  have l13 : G.Linked (merge i j ∘ q) 1 3 := by
    simpa [merge, hij.symm] using map_link (merge i j) (hl true j)
  have l23 : G.Linked (merge i j ∘ q) 2 3 := by
    simpa [merge, hij.symm] using map_link (merge i j) h
  intro x y hne
  fin_cases x <;> fin_cases y <;>
    first | exact (hne rfl).elim | assumption | apply symm; assumption

/-- A specified edge label, retaining both possible orders of the endpoints. -/
def Spoke (G : Net V E) (q : V → Branch) (j : Fin 3) (a : Bool) (e : E) : Prop :=
  (q (G.left e) = .inr j ∧ q (G.right e) = .inl a) ∨
  (q (G.left e) = .inl a ∧ q (G.right e) = .inr j)

omit [Fintype V] [DecidableEq V] in
lemma Spoke.unique {j k : Fin 3} {a b : Bool} {e : E}
    (h : Spoke G q j a e) (h' : Spoke G q k b e) : j = k ∧ a = b := by
  grind [Spoke]

private lemma spoke_of_cross (hl : ∀ a j, G.Linked q (.inl a) (.inr j))
    (hq : G.Branches q) (h4 : ¬G.HasFour) {j : Fin 3} {e : E}
    (hc : ¬ (q (G.left e) = .inr j ↔ q (G.right e) = .inr j)) :
    ∃ a, Spoke G q j a e := by
  cases hx : q (G.left e) with
  | inl a =>
    have hy : q (G.right e) = .inr j := by simpa [hx] using hc
    exact ⟨a,Or.inr ⟨hx,hy⟩⟩
  | inr i =>
    cases hy : q (G.right e) with
    | inl a =>
      have hz : q (G.left e) = .inr j := by simpa [hy] using hc
      exact ⟨a,Or.inl ⟨hz,hy⟩⟩
    | inr k =>
      have hik : i ≠ k := by
        intro he
        exact hc (by rw [hx,hy,he])
      exact (no_leaf_link hq hl h4 hik ⟨e,Or.inl ⟨hx,hy⟩⟩).elim

omit [Fintype V] [DecidableEq V] in
private lemma ordered_row {j : Fin 3} {a : Bool} {x y z : E}
    (hx : Spoke G q j a x) (hy : Spoke G q j (!a) y) (hz : Spoke G q j (!a) z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ (b : Bool) (f : Fin 3 → E), Function.Injective f ∧
      ∀ i, Spoke G q j (side b i) (f i) := by
  refine ⟨a, ![x,y,z], ?_, ?_⟩
  · intro i k
    fin_cases i <;> fin_cases k <;> simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

variable [Fintype E]

/-- Choose one edge to each hub and a third from the leaf cut. -/
private lemma choose_row (hq : G.Branches q) (hl : ∀ a j, G.Linked q (.inl a) (.inr j))
    (h4 : ¬G.HasFour) (ht : G.TripleCut) (j : Fin 3) :
    ∃ (b : Bool) (f : Fin 3 → E), Function.Injective f ∧
      ∀ i, Spoke G q j (side b i) (f i) := by
  classical
  let S := univ.filter fun v => q v = .inr j
  have hs : Proper S := by
    obtain ⟨v,hv⟩ := hq.1 (.inr j)
    obtain ⟨w,hw⟩ := hq.1 (.inl false)
    refine ⟨⟨v,by simp [S,hv]⟩, fun h => ?_⟩
    have : w ∈ S := h.symm ▸ mem_univ w
    simp [S,hw] at this
  obtain ⟨x,hx⟩ := symm (hl false j)
  obtain ⟨y,hy⟩ := symm (hl true j)
  change Spoke G q j false x at hx
  change Spoke G q j true y at hy
  have hxy : x ≠ y := by
    rintro rfl
    exact Bool.false_ne_true (hx.unique hy).2
  have hcard : ({x,y} : Finset E).card < 3 := by simp [hxy]
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card (hcard.trans_le (ht S hs))
  have hcross : ¬ (q (G.left z) = .inr j ↔ q (G.right z) = .inr j) := by
    simpa [S] using hz
  obtain ⟨a,ha⟩ := spoke_of_cross hl hq h4 hcross
  have hxz : x ≠ z := by rintro rfl; simp at hz'
  have hyz : y ≠ z := by rintro rfl; simp at hz'
  cases a
  · exact ordered_row hy hx ha hxy.symm hyz hxz
  · exact ordered_row hx hy ha hxy hxz hyz

variable [DecidableEq E]

/-- The nine spokes form a minor with at most twelve orientations per demand. -/
theorem selection (hq : G.Branches q) (hl : ∀ a j, G.Linked q (.inl a) (.inr j))
    (h4 : ¬G.HasFour) (ht : G.TripleCut) :
    ∃ D : Finset E, D.card = 9 ∧ (∀ e ∈ D, q (G.left e) ≠ q (G.right e)) ∧
      ∀ c, (selected G q D).count c ≤ 12 := by
  choose b f hf hs using choose_row hq hl h4 ht
  let g : Index → E := fun p => f p.1 p.2
  have hinj : Function.Injective g := by
    rintro ⟨j,i⟩ ⟨k,l⟩ (he : f j i = f k l)
    have h := hs j i
    rw [he] at h
    obtain rfl := (h.unique (hs k l)).1
    rw [hf _ he]
  let D := univ.image g
  have hcard : D.card = 9 := by
    rw [show D = univ.image g from rfl, card_image_of_injective _ hinj]
    simp [Index]
  have hD (e) (he : e ∈ D) : q (G.left e) ≠ q (G.right e) := by
    obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp he
    change q (G.left (f j i)) ≠ q (G.right (f j i))
    rcases hs j i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [h₁,h₂]
  let r : Index → ↥D := fun p => ⟨g p,mem_image_of_mem _ (mem_univ p)⟩
  have hr : Function.Bijective r := by
    refine ⟨fun _ _ h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨e,he⟩
    obtain ⟨p,_,hp⟩ := mem_image.mp he
    exact ⟨p,Subtype.ext hp⟩
  have H : Rows (selected G q D) (Equiv.ofBijective r hr) b := fun j i => hs j i
  exact ⟨D,hcard,hD,H.count_le⟩

end Five

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Lemma 4.1 for a K₂,₃ minor, using the branch counting inequality at M = 12. -/
theorem five_half_of_minor (ht : G.TripleCut) (h4 : ¬G.HasFour) (h5 : G.HasFive)
    (minor : ∀ (q : V → Five.Branch), G.Branches q → ∀ D : Finset E,
      (∀ e ∈ D, q (G.left e) ≠ q (G.right e)) →
      (∀ c, (Five.selected G q D).count c ≤ 12) →
      Fintype.card V + D.card ≤ Fintype.card E + Fintype.card Five.Branch ∧
      ∀ c, G.count c ≤ 12 * 2 ^ (Fintype.card E + Fintype.card Five.Branch -
        Fintype.card V - D.card)) :
    ∀ c, G.count c < 2 ^ (G.dim - 1) := by
  obtain ⟨q,hq,hl⟩ := h5
  obtain ⟨D,hcard,hD,hcount⟩ := Five.selection hq hl h4 ht
  obtain ⟨hsize,hbound⟩ := minor q hq D hD hcount
  have hbranch : Fintype.card Five.Branch = 5 := by simp [Five.Branch]
  rw [hcard,hbranch] at hsize hbound
  have hdim : G.dim - 1 = 4 + (Fintype.card E + 5 - Fintype.card V - 9) := by
    unfold dim
    omega
  intro c
  refine lt_of_le_of_lt (hbound c) ?_
  rw [hdim,pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)

/-- The K₂,₃ case of Lemma 4.1. The counting argument uses only the cut and
minor hypotheses. Validity is included for the application to networks. -/
theorem five_half {b : V → ℝ} (_hv : G.Valid b) (ht : G.TripleCut)
    (h4 : ¬G.HasFour) (h5 : G.HasFive) :
    ∀ c, G.count c < 2 ^ (G.dim - 1) :=
  five_half_of_minor ht h4 h5 (fun _ hq => Five.lift hq)

end Net
end Networks
