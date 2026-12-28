import K5.Flags
import K5.Balance

/-!
# The threshold vectors for three distinguished points

Two scalar coordinates distinguish the first two ranks. On the remaining
ranks the color block is the difference of the supported vectors for
the two sides, setting a side of size below two to zero. A balanced
chain cannot use an actual five-set on either side. What remains is a
pair of opposed chains, where a separating functional suffices.
-/

namespace K5.Pattern
open Finset
noncomputable section

variable {m t : ℕ}

private def first (U : Side m) : Side m :=
  if h : U.Nonempty then {U.min' h} else ∅

private def orient (A B : Side m) : ℝ :=
  if first (A ∪ B) ⊆ A then 1 else -1

private theorem orient_swap {A B : Side m} (hd : Disjoint A B) (hu : (A ∪ B).Nonempty) :
    orient B A = -orient A B := by
  unfold orient
  rw [union_comm B A]
  have h := mem_union.mp (min'_mem (A ∪ B) hu)
  rcases h with h | h
  · have hn := disjoint_left.mp hd h
    simp [first,hu,h,hn]
  · have hn := disjoint_left.mp hd.symm h
    simp [first,hu,h,hn]

private def part (v : Side m → Fin t → ℝ) (A : Side m) : Fin t → ℝ :=
  if 2 ≤ A.card then v A else 0

private def signed (v : Side m → Fin t → ℝ) (A B : Side m) : Fin 2 ⊕ Fin t → ℝ
  | .inl i => if A.card + B.card = i.val + 1 then orient A B else 0
  | .inr c => part v A c - part v B c

private theorem odd (v : Side m → Fin t → ℝ) (A B : Side m)
    (hd : Disjoint A B) (hu : (A ∪ B).Nonempty) (i : Fin 2 ⊕ Fin t) :
    signed v B A i = -signed v A B i := by
  cases i with
  | inl j => simp [signed,Nat.add_comm B.card A.card,orient_swap hd hu]; split <;> simp
  | inr c => simp [signed]

private theorem chain_unique {u v : Side m × Side m} (h : u ≤ v ∨ v ≤ u)
    (he : u.1.card + u.2.card = v.1.card + v.2.card) : u = v := by
  have aux {x y : Side m × Side m} (hh : x ≤ y)
      (heq : x.1.card + x.2.card = y.1.card + y.2.card) : x = y := by
    have h₁ := card_le_card hh.1
    have h₂ := card_le_card hh.2
    exact Prod.ext (eq_of_subset_of_card_le hh.1 (by omega))
      (eq_of_subset_of_card_le hh.2 (by omega))
  exact h.elim (fun h => aux h he) (fun h => (aux h he.symm).symm)

private theorem rank_lower (v : Side m → Fin t → ℝ)
    (C : Finset (Side m × Side m)) (w : Side m × Side m → ℝ)
    (hg : ∀ u ∈ C, Disjoint u.1 u.2 ∧ (u.1 ∪ u.2).Nonempty)
    (hlin : ∀ u ∈ C, ∀ z ∈ C, u ≤ z ∨ z ≤ u) (hw : ∀ u ∈ C, 0 < w u)
    (hz : ∀ i, ∑ u ∈ C, w u * signed v u.1 u.2 i = 0)
    (u : Side m × Side m) (hu : u ∈ C) : 3 ≤ u.1.card + u.2.card := by
  by_contra! h
  have hcard := card_pos.mpr (hg u hu).2
  rw [card_union_of_disjoint (hg u hu).1] at hcard
  let i : Fin 2 := ⟨u.1.card + u.2.card - 1,by omega⟩
  have he : u.1.card + u.2.card = i.val + 1 := by unfold i; simp; omega
  have H := hz (.inl i)
  rw [sum_eq_single_of_mem u hu] at H
  · have hn : orient u.1 u.2 ≠ 0 := by unfold orient; split <;> simp
    simp only [signed,he,↓reduceIte] at H
    exact (mul_ne_zero (hw _ hu).ne' hn) H
  · intro b hb hne
    have hdiff : b.1.card + b.2.card ≠ i.val + 1 := by
      intro hb'
      exact hne (chain_unique (hlin b hb u hu) (hb'.trans he.symm))
    simp [signed,hdiff]

private theorem part_nonneg (p : Pattern m t) (v : Side m → Fin t → ℝ)
    (hpos : ∀ x c, c ∈ p.S x → 0 < v x c)
    (hzero : ∀ x c, c ∉ p.S x → v x c = 0)
    (A : Side m) (c : Fin t) : 0 ≤ part v A c := by
  by_cases h : 2 ≤ A.card
  · rw [part,ite_eq_left h]
    by_cases hc : c ∈ p.S A
    · exact (hpos _ _ hc).le
    · exact (hzero _ _ hc).ge
  · simp [part,h]

/-- A color of an actual five-set has nonzero contribution on this side
and cannot appear on the other side anywhere in the chain. -/
private theorem side_small (p : Pattern m t) (v : Side m → Fin t → ℝ)
    (hpos : ∀ x c, c ∈ p.S x → 0 < v x c)
    (hzero : ∀ x c, c ∉ p.S x → v x c = 0)
    (C : Finset (Side m × Side m)) (w : Side m × Side m → ℝ)
    (hw : ∀ u ∈ C, 0 < w u)
    (A B : Side m × Side m → Side m)
    (hd : ∀ u ∈ C, ∀ z ∈ C, Disjoint (A u) (B z))
    (hz : ∀ c, ∑ u ∈ C, w u * (part v (A u) c - part v (B u) c) = 0)
    (u : Side m × Side m) (hu : u ∈ C) : (A u).card ≤ 4 := by
  by_contra! h
  obtain ⟨c,hc⟩ := p.actual_pos (show 5 ≤ (A u).card by omega)
  have hB (z) (hz' : z ∈ C) : part v (B z) c = 0 := by
    have hn := disjoint_left.mp (p.sep (hd _ hu _ hz')) hc
    unfold part
    split
    · exact hzero _ _ hn
    · rfl
  have hA : 0 < part v (A u) c := by
    rw [part,ite_eq_left (show 2 ≤ (A u).card by omega)]
    exact hpos _ _ (p.actual_sub hc)
  have hp : 0 < ∑ z ∈ C, w z * (part v (A z) c - part v (B z) c) := by
    apply sum_pos'
    · intro z hz'
      rw [hB _ hz', sub_zero]
      exact mul_nonneg (hw _ hz').le (part_nonneg p v hpos hzero _ _)
    · exact ⟨u,hu,mul_pos (hw _ hu) (by rw [hB _ hu,sub_zero]; exact hA)⟩
  exact hp.ne' (hz c)

/-- The threshold labels contradict a separating functional on every
opposed pair of flags. -/
theorem contradiction (hm : 7 ≤ m) (ht : t+3 = m) (p : Pattern m t)
    (v : Side m → Fin t → ℝ) (hpos : ∀ x c, c ∈ p.S x → 0 < v x c)
    (hzero : ∀ x c, c ∉ p.S x → v x c = 0)
    (hsep : ∀ X Y : Flags m, Opposed X Y → ∃ l : (Fin t → ℝ) →ₗ[ℝ] ℝ,
      (∀ x ∈ X, 0 < l (v x)) ∧ (∀ y ∈ Y, l (v y) < 0)) : False := by
  have hk : Fintype.card (Fin 2 ⊕ Fin t) + 1 = m := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨C,w,hg,hlin,hw,hs,hz⟩ := tucker_balance (by omega : 2 ≤ m) hk (signed v) (odd v)
  have hn : C.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hs
  have hr := rank_lower v C w hg hlin hw hz
  have hd (u) (hu : u ∈ C) (z) (hz' : z ∈ C) : Disjoint u.1 z.2 := by
    rcases hlin u hu z hz' with h | h
    · exact (hg z hz').1.mono_left h.1
    · exact (hg u hu).1.mono_right h.2
  have hv (c : Fin t) : ∑ u ∈ C, w u * (part v u.1 c - part v u.2 c) = 0 :=
    hz (.inr c)
  have hv' (c : Fin t) : ∑ u ∈ C, w u * (part v u.2 c - part v u.1 c) = 0 := by
    simp only [mul_sub,sum_sub_distrib,sub_eq_zero] at hv ⊢
    exact (hv c).symm
  have hfst := side_small p v hpos hzero C w hw Prod.fst Prod.snd hd hv
  have hsnd := side_small p v hpos hzero C w hw Prod.snd Prod.fst
    (fun u hu z hz' => (hd z hz' u hu).symm) hv'
  let X := (C.image Prod.fst).filter fun x => 2 ≤ x.card
  let Y := (C.image Prod.snd).filter fun y => 2 ≤ y.card
  have hopp : Opposed X Y := by
    constructor
    · intro x hx
      obtain ⟨h,hx⟩ := mem_filter.mp hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact ⟨hx,hfst _ hu⟩
    · intro y hy
      obtain ⟨h,hy⟩ := mem_filter.mp hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact ⟨hy,hsnd _ hu⟩
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      exact (hlin _ hu _ hz').imp (fun h => h.1) (fun h => h.1)
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      exact (hlin _ hu _ hz').imp (fun h => h.2) (fun h => h.2)
    · intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
      obtain ⟨z,hz',rfl⟩ := mem_image.mp (mem_filter.mp hy).1
      exact hd _ hu _ hz'
  obtain ⟨l,hl,hr'⟩ := hsep X Y hopp
  have hvec : ∑ u ∈ C, w u • (part v u.1 - part v u.2) = 0 := by
    funext c
    exact (Finset.sum_apply c C (fun u => w u • (part v u.1 - part v u.2))).trans (hv c)
  have hscalar := congrArg l hvec
  rw [map_sum,map_zero] at hscalar
  apply (ne_of_gt (sum_pos _ hn)) hscalar
  intro u hu
  rw [map_smul,smul_eq_mul,map_sub]
  apply mul_pos (hw u hu)
  have hx (h : 2 ≤ u.1.card) : 0 < l (v u.1) :=
    hl _ (mem_filter.mpr ⟨mem_image_of_mem _ hu,h⟩)
  have hy (h : 2 ≤ u.2.card) : l (v u.2) < 0 :=
    hr' _ (mem_filter.mpr ⟨mem_image_of_mem _ hu,h⟩)
  have hu' := hr u hu
  unfold part
  split_ifs with ha hb hc
  · exact sub_pos.mpr ((hy hb).trans (hx ha))
  · rw [map_zero,sub_zero]
    exact hx ha
  · rw [map_zero]
    exact sub_pos.mpr (hy hc)
  · omega

end

end K5.Pattern

