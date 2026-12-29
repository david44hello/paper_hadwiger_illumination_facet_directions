-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Networks.Defs
public import Networks.Blocks
public import Networks.Selection
public import Networks.Reverse
public import Networks.Marks
public import Networks.SixSep

@[expose] public section

noncomputable section
open Finset
namespace Networks
namespace Net
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Net V E) {b : V → ℝ} {p : E → ℝ}

open SlabsIllumination

theorem cover_few (hv : G.Valid b) (R : Finset (Finset V))
    (hu : ∀ B ∈ R, G.Usable (rounded b B)) (hr : G.Covers b R)
    {r : ℕ} (hcard : R.card ≤ r) (hcnt : ∀ c, r * G.count c < 2^G.dim) :
    Hadwiger (G.body b) G.dim := by
  classical
  have hne : R.Nonempty := by
    obtain ⟨x,hx⟩ := G.valid_nonempty hv
    obtain ⟨B,hB,-⟩ := hr x hx
    exact ⟨B,hB⟩
  obtain ⟨B,hB,hmax⟩ := R.exists_max_image (fun B => G.count (rounded b B)) hne
  refine hv.of_strict ((G.cover_bound hv (fun i : ↥R => rounded b i.val)
    (fun i => hu i.val i.property) ?_).trans_lt ?_)
  · intro x hx
    obtain ⟨C,hC,h⟩ := hr x hx
    exact ⟨⟨C,hC⟩,h⟩
  · have hle : (∑ i : ↥R, G.count (rounded b i.val)) ≤ ∑ _i : ↥R, G.count (rounded b B) :=
      sum_le_sum (fun i _ => hmax i.val i.property)
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul] at hle
    exact (hle.trans (Nat.mul_le_mul_right _ hcard)).trans_lt (hcnt _)

theorem six_thirds_cover (hv : G.Valid b) (hn : Fintype.card V = 6)
    (hf : ∀ v, frac b v = 1 / 3)
    (hcnt : ∀ c, 3 * G.count c < 2^G.dim) :
    Hadwiger (G.body b) G.dim := by
  have hk : (∑ v, frac b v) = ((2 : ℕ) : ℝ) := by
    simp only [hf,sum_const,card_univ,hn,nsmul_eq_mul]
    norm_num
  have hD : terminals b = univ := by ext v; simp [terminals,hf]
  have hd : (terminals b).card = 6 := by rw [hD,card_univ,hn]
  obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (s := terminals b) (n := 4) (by omega)
  have hm : (∑ v ∈ terminals b \ A, frac b v) < 1 := by
    simp only [hf,sum_const,card_sdiff_of_subset hA,hc,hd,nsmul_eq_mul]
    norm_num
  obtain ⟨⟨R,hR⟩,hcov⟩ := (G.basis_selection b 2 hv (by decide) hk).2 A hA hm
  obtain ⟨hr,hsize⟩ := hcov R hR
  have hcount : R.card ≤ 3 := by rw [hc] at hsize; exact hsize
  exact G.cover_few hv R (fun B hB => (G.mem_options.mp (hR.1 hB)).2) hr hcount hcnt

theorem separate_three {u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hv : ¬ G.Adj u v) (hw : ¬ G.Adj u w) :
    G.TerminalDisconnected univ {u,v,w} := by
  refine ⟨subset_univ _,{u},⟨u,by simp⟩,⟨v,by simp [Ne.symm huv]⟩,?_⟩
  intro e he
  simp only [mem_sdiff, mem_univ, true_and]
  by_contra! hb
  obtain ⟨hl,hr⟩ := hb
  simp only [Crosses, mem_singleton] at he
  simp only [mem_insert,mem_singleton] at hl hr
  rcases hl with hl|hl|hl <;> rcases hr with hr|hr|hr
  all_goals first | exact hv ⟨e,Or.inl ⟨hl,hr⟩⟩ | exact hv ⟨e,Or.inr ⟨hl,hr⟩⟩ |
    exact hw ⟨e,Or.inl ⟨hl,hr⟩⟩ | exact hw ⟨e,Or.inr ⟨hl,hr⟩⟩ | grind

/-- The two ways to deal with six equal thirds. -/
theorem six_thirds (hv : G.Valid b) (hn : Fintype.card V = 6)
    (hf : ∀ v, frac b v = 1 / 3)
    (hex : ∀ A B x y, G.ExtensionsClaim b 2 A B x y)
    (hoct : (∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w) →
      ∀ c, 3 * G.count c < 2^G.dim) :
    Hadwiger (G.body b) G.dim := by
  classical
  by_cases ho : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → G.Adj u v ∨ G.Adj u w
  · exact G.six_thirds_cover hv hn hf (hoct ho)
  push Not at ho
  obtain ⟨u,v,w,huv,huw,hvw,hv',hw'⟩ := ho
  let B : Finset V := {u,v,w}
  have hB : B.card = 3 := card_eq_three.mpr ⟨u,v,w,huv,huw,hvw,rfl⟩
  have hcomp : Bᶜ.card = 3 := by rw [card_compl,hB,hn]
  obtain ⟨x,y,a,hxy,hxa,hya,he⟩ := card_eq_three.mp hcomp
  have hx : x ∉ B := mem_compl.mp (show x ∈ Bᶜ by rw [he]; simp)
  have hy : y ∉ B := mem_compl.mp (show y ∈ Bᶜ by rw [he]; simp)
  have ha : a ∉ B := mem_compl.mp (show a ∈ Bᶜ by rw [he]; simp)
  have hd : terminals b = univ := by ext i; simp [terminals,hf]
  have hsum : ∑ i, frac b i = ((2:ℕ):ℝ) := by
    norm_num [hf,hn,sum_const,nsmul_eq_mul]
  apply hex {a} B x y hv hsum
  · rw [hd]
    ext i
    have hi := Finset.ext_iff.mp he i
    simp only [mem_insert,mem_union,mem_compl,mem_singleton,mem_univ] at hi ⊢
    tauto
  · simp [ha]
  · simp [hx,hxa]
  · simp [hy,hya]
  · exact hxy
  · simp
  · norm_num [hf]
  · norm_num [hf,hB,nsmul_eq_mul]
  · norm_num [hf]
  · intro _
    rw [hd]
    exact G.separate_three huv huw hv' hw'

end Net
end Networks
