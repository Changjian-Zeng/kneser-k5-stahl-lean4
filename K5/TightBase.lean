import K5.Weighted.Exact

/-! Two overlapping nine-point grounds. Equality in their palette bound
forces every pair of opposite completions to partition the local colors. -/

namespace K5.Tight

open Finset

variable {n t : ℕ}

def colors (C : PaletteAssignment n t) (P X Y : Finset (Fin n)) :=
  (univ.filter fun A : Vertex n => A.val ⊆ P ∪ X ∨ A.val ⊆ P ∪ Y).biUnion C

structure Grounds (P X Y : Finset (Fin n)) : Prop where
  cp : P.card = 5
  cx : X.card = 4
  cy : Y.card = 4
  px : Disjoint P X
  py : Disjoint P Y
  xy : Disjoint X Y

structure Block (P X Y : Finset (Fin n)) (w : Fin n → ℕ) (C : PaletteAssignment n t)
    (L : Finset (Fin t)) : Prop extends Grounds P X Y where
  col : IsWeightedColoring (weightedDemand 1 w) C
  left : ∀ A : Vertex n, A.val ⊆ P ∪ X → C A ⊆ L
  right : ∀ A : Vertex n, A.val ⊆ P ∪ Y → C A ⊆ L

structure Exact (P X Y : Finset (Fin n)) (w : Fin n → ℕ) (C : PaletteAssignment n t)
    (L : Finset (Fin t)) : Prop extends Block P X Y w C L where
  tight : L.card = P.sum w + 2

def Fits (X H : Finset (Fin n)) (A : Vertex n) : Prop :=
  H ⊆ A.val ∧ A.val ⊆ H ∪ X

variable {P X Y H : Finset (Fin n)} {w : Fin n → ℕ} {C : PaletteAssignment n t}
  {L : Finset (Fin t)} {A B : Vertex n}

theorem Grounds.block (b : Grounds P X Y) (h : IsWeightedColoring (weightedDemand 1 w) C) :
    Block P X Y w C (colors C P X Y) :=
  ⟨b,h,fun A ha => subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ A,Or.inl ha⟩),
    fun A ha => subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ A,Or.inr ha⟩)⟩

theorem Exact.swap (b : Exact P X Y w C L) : Exact P Y X w C L :=
  ⟨⟨⟨b.cp,b.cy,b.cx,b.py,b.px,b.xy.symm⟩,b.col,b.right,b.left⟩,b.tight⟩

theorem complete (h : H ⊆ P) (hh : H.card ≤ 5) (d : Disjoint P X)
    (hs : 5 ≤ H.card + X.card) : ∃ A, Fits X H A := by
  have hc : 5 ≤ (H ∪ X).card := by
    rw [card_union_of_disjoint (d.mono_left h)]
    exact hs
  obtain ⟨V,hv,hv',e⟩ := exists_subsuperset_card_eq subset_union_left hh hc
  exact ⟨⟨V,e⟩,hv,hv'⟩

theorem Grounds.sides (b : Grounds P X Y) {K : Finset (Fin n)} (h : H ⊆ P)
    (hk : K ⊆ P) (hd : Disjoint H K) (ha : Fits X H A) (hb : Fits Y K B) :
    KneserAdj A B := by
  refine Disjoint.mono ha.2 hb.2 ?_
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨hd,b.py.mono_left h⟩,
      disjoint_union_right.mpr ⟨(b.px.mono_left hk).symm,b.xy⟩⟩

theorem sd_disj {U V : Finset (Fin n)} : Disjoint U (V \ U) :=
  disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h

theorem Block.weight (b : Block P X Y w C L) (ha : Fits X H A) :
    1 + H.sum w ≤ (C A).card := by
  rw [b.col.1]
  exact Nat.add_le_add_left (sum_le_sum_of_subset ha.1) _

theorem Block.opposite (b : Block P X Y w C L) (h : H ⊆ P) (ha : Fits X H A)
    (hb : Fits Y (P \ H) B) :
    Disjoint (C A) (C B) ∧ C A ∪ C B ⊆ L ∧ P.sum w + 2 ≤ (C A ∪ C B).card := by
  have hd := b.col.2 (b.sides h sdiff_subset sd_disj ha hb)
  refine ⟨hd,union_subset (b.left A (ha.2.trans (union_subset_union h Subset.rfl)))
    (b.right B (hb.2.trans (union_subset_union sdiff_subset Subset.rfl))),?_⟩
  rw [card_union_of_disjoint hd]
  have h1 := b.weight ha
  have h2 : 1 + (P \ H).sum w ≤ (C B).card := by
    rw [b.col.1]
    exact Nat.add_le_add_left (sum_le_sum_of_subset hb.1) _
  have : (P \ H).sum w + H.sum w = P.sum w := sum_sdiff h
  omega

theorem Exact.partition (b : Exact P X Y w C L) (h : H ⊆ P) (ha : Fits X H A)
    (hb : Fits Y (P \ H) B) : C A ∪ C B = L := by
  obtain ⟨_,hs,hl⟩ := b.opposite h ha hb
  exact eq_of_subset_of_card_le hs (b.tight.le.trans hl)

theorem Block.single (b : Block P X Y w C L) {i : Fin n} (hi : i ∈ P) :
    ∃ A B, Fits X {i} A ∧ X ⊆ A.val ∧ Fits Y (P \ {i}) B := by
  have hxi : i ∉ X := disjoint_left.mp b.px hi
  have hcard : (insert i X).card = 5 := by rw [card_insert_of_notMem hxi,b.cx]
  have hr : (P \ {i}).card = 4 := by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi),b.cp,card_singleton]
  obtain ⟨B,hB⟩ := complete (show P \ {i} ⊆ P from sdiff_subset) (by omega)
    b.py (by rw [hr,b.cy];decide)
  exact ⟨⟨insert i X,hcard⟩,B,⟨singleton_subset_iff.mpr (mem_insert_self _ _),
    by simp⟩,subset_insert _ _,hB⟩

theorem Block.lower (b : Block P X Y w C L) : P.sum w + 2 ≤ L.card := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [b.cp]; decide)
  obtain ⟨A,B,ha,_,hb⟩ := b.single hi
  obtain ⟨_,hs,hl⟩ := b.opposite (singleton_subset_iff.mpr hi) ha hb
  exact hl.trans (card_le_card hs)

theorem Exact.zero (b : Exact P X Y w C L) : ∀ i ∈ X, w i = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.card by rw [b.cp]; decide)
  obtain ⟨A,B,ha,hxa,hb⟩ := b.single hi
  have hs := singleton_subset_iff.mpr hi
  have hd := (b.opposite hs ha hb).1
  have he := b.partition hs ha hb
  have hx := sum_le_sum_of_subset (f := w) (union_subset ha.1 hxa)
  rw [sum_union (b.px.mono_left hs)] at hx
  change ({i} : Finset (Fin n)).sum w + X.sum w ≤ A.val.sum w at hx
  have h1 : (C A).card = 1 + A.val.sum w := b.col.1 A
  have h2 := b.swap.weight hb
  have h3 : (P \ {i}).sum w + ({i} : Finset (Fin n)).sum w = P.sum w := sum_sdiff hs
  have h4 := b.tight
  have h5 := card_union_of_disjoint hd
  rw [he] at h5
  exact sum_eq_zero_iff.mp (show X.sum w = 0 by omega)

end K5.Tight

