-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Branches
public import Networks.Circular
public import Networks.ObstructionCycle

/-! # Section 4. The structural alternative

Work in arbitrary subsets of the vertex set while keeping the ambient
network fixed. For a nonspanning longest cycle, cut off the exterior
vertices reachable from one attachment. If there are no attachments we
can cut off the whole exterior. This also handles disconnected subsets.
-/

@[expose] public section
noncomputable section
namespace Networks
namespace Net
namespace Obstruction
open Finset List

set_option autoImplicit false

variable {V E : Type} {G : Net V E}

variable {S U : Finset V} {a b x y : V} {l : List V}

/-- A simple path from a cycle vertex to an exterior vertex. The list of
vertices following the starting vertex lies entirely in the exterior. -/
def Reaches (G : Net V E) (U : Finset V) (a x : V) : Prop :=
  ∃ l : List V, Arc G a l x ∧ (l ++ [x]).Nodup ∧ ∀ v ∈ l ++ [x], v ∈ U

theorem Reaches.direct (e : G.Adj a x) (hx : x ∈ U) : Reaches G U a x := by
  refine ⟨[], List.isChain_pair.mpr e, List.nodup_singleton _, ?_⟩
  simpa using hx

/-- Trim the path at a previously visited vertex or extend by a new edge. -/
theorem Reaches.step (h : Reaches G U a x) (hy : y ∈ U) (e : G.Adj x y) :
    Reaches G U a y := by
  obtain ⟨t, path, nd, sub⟩ := h
  by_cases hmem : y ∈ t ++ [x]
  · obtain ⟨p,q,eq⟩ := List.append_of_mem hmem
    unfold Arc at path
    rw [eq] at path nd sub
    have part : p ++ [y] <+ p ++ y :: q :=
      (List.Sublist.refl p).append (List.singleton_sublist.mpr List.mem_cons_self)
    exact ⟨p, (List.isChain_cons_split.mp path).1, nd.sublist part,
      fun v hv => sub v (part.subset hv)⟩
  · refine ⟨t ++ [x], Arc.split.mpr ⟨path, List.isChain_pair.mpr e⟩, ?_, ?_⟩
    · exact nd.append (List.nodup_singleton _) (List.disjoint_singleton.mpr hmem)
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact sub v hv
      · exact (List.mem_singleton.mp hv).symm ▸ hy

variable [Fintype V] [DecidableEq V] [Fintype E]

theorem Longest.separate (hg : G.Connected) (h5 : ¬ G.HasFive)
    (h : Longest G S l) (outside : (S \ l.toFinset).Nonempty) :
    ∃ a ∈ l, ∃ T : Finset V, T.Nonempty ∧ T ⊆ S \ l.toFinset ∧
      ∀ x ∈ T, ∀ y ∈ S, G.Adj x y → y ∈ T ∨ y = a := by
  classical
  let U := S \ l.toFinset
  by_cases attach : ∃ a ∈ l, ∃ v ∈ U, G.Adj a v
  · obtain ⟨a, ha, v, hv, edge⟩ := attach
    let T := U.filter (Reaches G U a)
    refine ⟨a, ha, T, ⟨v, mem_filter.mpr ⟨hv, Reaches.direct edge hv⟩⟩,
      filter_subset _ _, ?_⟩
    intro x hx y hy e
    have reach := (mem_filter.mp hx).2
    by_cases hyl : y ∈ l
    · obtain ⟨t, path, nd, sub⟩ := reach
      have arc : Arc G a (t ++ [x]) y := Arc.split.mpr ⟨path, List.isChain_pair.mpr e⟩
      right
      symm
      refine Longest.unique_attachment hg h5 h ha hyl arc (by simp) nd ?_
      intro z hz
      obtain ⟨hs,hn⟩ := mem_sdiff.mp (sub z hz)
      exact ⟨hs, fun hl => hn (List.mem_toFinset.mpr hl)⟩
    · have yu : y ∈ U := mem_sdiff.mpr ⟨hy, fun hu => hyl (List.mem_toFinset.mp hu)⟩
      exact .inl (mem_filter.mpr ⟨yu, reach.step yu e⟩)
  · have ne : l ≠ [] := List.length_pos_iff.mp (lt_of_lt_of_le (by decide) h.two)
    refine ⟨_, List.head_mem ne, U, outside, fun _ hv => hv, ?_⟩
    intro x hx y hy e
    exact .inl (mem_sdiff.mpr ⟨hy, fun hl => attach ⟨y,List.mem_toFinset.mp hl,x,hx,e.symm⟩⟩)

omit [Fintype V] [Fintype E] in
theorem edgeless (h : ¬ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y) : OrderOn G S := by
  refine ⟨S.toList, S.nodup_toList, S.toList_toFinset, ?_⟩
  intro a b c d sub ac _
  have nd := sub.nodup S.nodup_toList
  have ne : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  exact h ⟨a, mem_toList.mp (sub.subset (by simp)), c, mem_toList.mp (sub.subset (by simp)), ne, ac⟩

/-- Every induced subgraph of a connected network without either minor
admits a noncrossing vertex order. -/
theorem order_on (hg : G.Connected) (h4 : ¬ G.HasFour) (h5 : ¬ G.HasFive)
    (S : Finset V) : OrderOn G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases edge : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y
    · obtain ⟨x, hx, y, hy, ne, e⟩ := edge
      obtain ⟨l,h⟩ := longest_of_edge hx hy ne e
      by_cases span : S ⊆ l.toFinset
      · have eq := subset_antisymm (show l.toFinset ⊆ S from
          fun v hv => h.sub v (List.mem_toFinset.mp hv)) span
        exact ⟨l, h.nodup, eq, Closed.arranged hg h4 h.closed h.nodup⟩
      obtain ⟨a, ha, T, nt, sub, sep⟩ := Longest.separate hg h5 h (sdiff_nonempty.mpr span)
      have hs := h.sub a ha
      have away : ∀ v ∈ l, v ∉ T :=
        fun v hv ht => (mem_sdiff.mp (sub ht)).2 (List.mem_toFinset.mpr hv)
      have ts : T ⊆ S := fun _ hv => (mem_sdiff.mp (sub hv)).1
      have small : insert a T ⊂ S := by
        have size : 1 < l.toFinset.card := by
          rw [List.toFinset_card_of_nodup h.nodup]
          exact h.two
        obtain ⟨b,hb,hba⟩ := exists_mem_ne size a
        have bl := List.mem_toFinset.mp hb
        exact (ssubset_iff_of_subset (insert_subset hs ts)).mpr
          ⟨b, h.sub b bl, fun he => (mem_insert.mp he).elim hba (away _ bl)⟩
      have left := ih (insert a T) small
      have right := ih (S \ T) (sdiff_ssubset ts nt)
      have cover : insert a T ∪ (S \ T) = S := by
        ext v
        simp only [mem_union, mem_insert, mem_sdiff]
        by_cases vt : v ∈ T
        · exact iff_of_true (.inl (.inr vt)) (ts vt)
        · exact ⟨fun z => z.elim (fun u => (u.resolve_right vt).symm ▸ hs) And.left,
            fun vs => .inr ⟨vs,vt⟩⟩
      rw [← cover]
      refine left.glue right (mem_insert_self _ _) (mem_sdiff.mpr ⟨hs,away a ha⟩) ?_
      intro u hu ua v hv va
      have ut := (mem_insert.mp hu).resolve_left ua
      obtain ⟨vs,vt⟩ := mem_sdiff.mp hv
      exact ⟨fun e => vt (e ▸ ut), fun f => (sep u ut v vs f).elim vt va⟩
    · exact edgeless edge

end Obstruction

variable {V E : Type} [Fintype V] [Fintype E] {G : Net V E}

/-- The structural alternative at the start of the proof of Lemma 4.1.
The minor models are partitions of the entire vertex set. -/
theorem Connected.noAlternation_or_hasFour_or_hasFive (hg : G.Connected) :
    (∃ f, G.NoAlternation f) ∨ G.HasFour ∨ G.HasFive := by
  classical
  by_cases h4 : G.HasFour
  · exact .inr (.inl h4)
  by_cases h5 : G.HasFive
  · exact .inr (.inr h5)
  exact .inl (Obstruction.order_on hg h4 h5 Finset.univ).noAlternation

end Net
end Networks
