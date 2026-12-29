-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Circular
public import Networks.MinorBound
public import Networks.OctCount

/-! # Six vertices with at most one nonneighbor per vertex -/
@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net

variable {V E : Type} {G : Net V E}

namespace Oct

section Parts
variable (hd : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w)

include hd in
private lemma choose_part (S : Finset V) (hs : 1 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧
      ∀ y ∈ S, y ≠ a → y ≠ b → G.Adj a y ∧ G.Adj b y := by
  by_cases h : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨a,ha,b,hb,hab,hn⟩ := h
    refine ⟨a,ha,b,hb,hab,fun y _ hya hyb => ?_⟩
    exact ⟨(hd a b y hab hya.symm hyb.symm).resolve_left hn,
      (hd b a y hab.symm hyb.symm hya.symm).resolve_left (fun h' => hn h'.symm)⟩
  · push Not at h
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hs
    exact ⟨a,ha,b,hb,hab,fun y hy hya hyb =>
      ⟨h a ha y hy hya.symm, h b hb y hy hyb.symm⟩⟩

variable [DecidableEq V]

include hd in
/-- Complete the missing matching to a partition into pairs. -/
private lemma parts (n : ℕ) (S : Finset V) (hs : S.card = n * 2) :
    ∃ f : Fin n → Bool → V, (∀ i x, f i x ∈ S) ∧
      (∀ i, Function.Injective (f i)) ∧
      ∀ i j, i ≠ j → ∀ x y, f i x ≠ f j y ∧ G.Adj (f i x) (f j y) := by
  induction n generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,hab,hadj⟩ := choose_part hd S (by omega)
    have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab.symm,hb⟩
    obtain ⟨f,hf,hi,hg⟩ := ih ((S.erase a).erase b) (by
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega)
    let p (x : Bool) := if x then a else b
    have rest (i : Fin n) (x : Bool) :
        f i x ≠ b ∧ f i x ≠ a ∧ f i x ∈ S := by
      simpa only [mem_erase] using hf i x
    have cross (i : Fin n) (x y : Bool) :
        p x ≠ f i y ∧ G.Adj (p x) (f i y) := by
      obtain ⟨hyb,hya,hy⟩ := rest i y
      obtain ⟨h1,h2⟩ := hadj _ hy hya hyb
      cases x
      · exact ⟨hyb.symm,h2⟩
      · exact ⟨hya.symm,h1⟩
    refine ⟨Fin.cons p f, ?_, ?_, ?_⟩
    · intro i x
      cases i using Fin.cases with
      | zero => cases x <;> simp [p,ha,hb]
      | succ i => simpa using (rest i x).2.2
    · intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        intro x y h
        cases x <;> cases y <;> simp [p, hab, hab.symm] at h ⊢
      | succ i => simpa using hi i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · intro _ x y
        simpa using cross _ x y
      · intro _ x y
        simp only [Fin.cons_succ, Fin.cons_zero]
        exact ⟨(cross _ y x).1.symm, (cross _ y x).2.symm⟩
      · intro h x y
        simp only [Fin.cons_succ]
        exact hg _ _ (fun h' => h (congrArg Fin.succ h')) x y

include hd in
theorem exists_labeling [Fintype V] (hv : Fintype.card V = 6) :
    ∃ q : V ≃ Vertex, ∀ e, G.Adj (q.symm (graph.left e)) (q.symm (graph.right e)) := by
  obtain ⟨f,_,hi,hg⟩ := parts hd 3 univ (by rw [card_univ,hv])
  let g (x : Vertex) := f x.1 x.2
  have hinj : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    by_cases h' : i = j
    · subst j
      exact Prod.ext rfl (hi i h)
    · exact ((hg i j h' x y).1 h).elim
  let r : Vertex ≃ V := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,by simp [Vertex, hv]⟩)
  exact ⟨r.symm, fun e => (hg _ _ (different_parts e) _ _).2⟩

end Parts

/-- Transfer the bound along an edge bijection. Each edge is allowed to
exchange its two endpoints independently. -/
private lemma count_le_relabel [Fintype E] [DecidableEq E]
    (H : Net Vertex E) (p : Edge ≃ E)
    (hl : ∀ e, (H.left (p e) = graph.left e ∧ H.right (p e) = graph.right e) ∨
               (H.left (p e) = graph.right e ∧ H.right (p e) = graph.left e))
    (c : Vertex → ℕ) : H.count c ≤ 38 := by
  let flip (o : E → Bool) (e : Edge) : Bool :=
    if H.left (p e) = graph.left e then o (p e) else !(o (p e))
  have hinj : Function.Injective flip := by
    intro o r h
    funext i
    obtain ⟨e,rfl⟩ := p.surjective i
    by_cases he : H.left (p e) = graph.left e <;>
      simpa [flip,he] using congrFun h e
  have heads (o : E → Bool) (e : Edge) : graph.head (flip o) e = H.head o (p e) := by
    have hne : graph.right e ≠ graph.left e :=
      fun h => different_parts e (congrArg Prod.fst h.symm)
    rcases hl e with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      cases h : o (p e) <;> simp [flip,head,h1,h2,h,hne]
  have same (o : E → Bool) : graph.indeg (flip o) = H.indeg o := by
    funext v
    unfold indeg
    refine card_bij (fun i _ => p i) ?_ (fun _ _ _ _ h => p.injective h) ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (heads o i).symm.trans (mem_filter.mp hi).2⟩
    · intro i hi
      obtain ⟨e,rfl⟩ := p.surjective i
      exact ⟨e,mem_filter.mpr ⟨mem_univ _, (heads o e).trans (mem_filter.mp hi).2⟩,rfl⟩
  refine le_trans ?_ (count_le c)
  unfold count
  refine card_le_card_of_injOn flip ?_ hinj.injOn
  intro o ho
  exact mem_filter.mpr ⟨mem_univ _, (same o).trans (mem_filter.mp ho).2⟩

variable [DecidableEq E]

/-- Choose one edge for every adjacency. Simplicity of the model ensures
that the twelve choices are distinct even in the presence of parallel edges. -/
private lemma select (q : V ≃ Vertex)
    (h : ∀ e, G.Adj (q.symm (graph.left e)) (q.symm (graph.right e))) :
    ∃ D : Finset E, D.card = 12 ∧ (∀ i ∈ D, q (G.left i) ≠ q (G.right i)) ∧
      ∀ c, (G.branchNet q D).count c ≤ 38 := by
  unfold Adj at h
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have link (e) :
      (q (G.left (f e)) = graph.left e ∧ q (G.right (f e)) = graph.right e) ∨
      (q (G.left (f e)) = graph.right e ∧ q (G.right (f e)) = graph.left e) := by
    rcases hf e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> simp [ha,hb]
  have inj : Function.Injective f := by
    intro i j he
    have hh := link i
    rw [he] at hh
    apply simple
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      rcases link j with ⟨h3,h4⟩ | ⟨h3,h4⟩ <;> simp [← h1,← h2,← h3,← h4]
  let D := univ.image f
  have hc : D.card = 12 := by
    rw [show D = univ.image f from rfl, card_image_of_injective _ inj, card_univ]
    simp [Edge]
  refine ⟨D,hc,?_,?_⟩
  · intro i hi he
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    apply different_parts e
    rcases link e with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [← ha,← hb,he]
  · let g : Edge → ↥D := fun e => ⟨f e, mem_image_of_mem f (mem_univ e)⟩
    have hg : Function.Injective g := fun _ _ he => inj (congrArg Subtype.val he)
    let p := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
      ⟨hg, by rw [Fintype.card_coe,hc]; simp [Edge]⟩)
    exact count_le_relabel (G.branchNet q D) p link

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- With a labeled octahedron in the support, the remaining edges cost
at most one free bit each. -/
theorem bound (q : V ≃ Vertex)
    (h : ∀ e, G.Adj (q.symm (graph.left e)) (q.symm (graph.right e))) :
    12 ≤ Fintype.card E ∧
      ∀ c, G.count c ≤ 38 * 2 ^ (Fintype.card E - 12) := by
  obtain ⟨D,hcard,hD,hM⟩ := select q h
  have hcut (S : Finset V) (hs : ∃ v ∈ S, ∃ w ∉ S, q v = q w) :
      ∃ e, q (G.left e) = q (G.right e) ∧ G.Crosses S e := by
    obtain ⟨v,hv,w,hw,he⟩ := hs
    exact (hw (q.injective he ▸ hv)).elim
  have hb := G.count_le_of_branches q q.surjective hcut D hD hM
  rw [← Fintype.card_congr q, Nat.add_sub_cancel, hcard] at hb
  exact ⟨hcard ▸ card_le_univ D, hb⟩

end Oct

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The orientation bound for the dense six-vertex case of §5. -/
theorem count_lt_third_of_dense_six (hv : Fintype.card V = 6)
    (hd : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w) :
    ∀ c, 3 * G.count c < 2 ^ G.dim := by
  obtain ⟨q,hq⟩ := Oct.exists_labeling hd hv
  obtain ⟨he,hb⟩ := Oct.bound q hq
  have hdim : G.dim = 7 + (Fintype.card E - 12) := by unfold dim; omega
  intro c
  calc
    3 * G.count c ≤ 3 * (38 * 2 ^ (Fintype.card E - 12)) :=
      Nat.mul_le_mul_left _ (hb c)
    _ < 2 ^ 7 * 2 ^ (Fintype.card E - 12) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 2 ^ G.dim := by rw [hdim, pow_add]

/-- Each of the three demands in the thirds case costs strictly less
than a third of the illumination budget. -/
theorem Valid.thirds_count {b : V → ℝ} (_hg : G.Valid b) (hv : Fintype.card V = 6)
    (hd : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w) :
    ∀ c, 3 * G.count c < 2 ^ G.dim :=
  count_lt_third_of_dense_six hv hd

end Net
end Networks
