import K5.TightSides

/-! The tight block replacement for five-uniform Kneser graphs.
The first statement keeps the old colors outside the block as they are.
The second trims the resulting assignment and counts the colors. -/

namespace K5.Tight

open Finset

variable {n t : ℕ} {P X Y : Finset (Fin n)} {w : Fin n → ℕ}
  {C : PaletteAssignment n t} {L : Finset (Fin t)}

def outside (P : Finset (Fin n)) (w : Fin n → ℕ) : PointWeight n :=
  fun i => if i ∉ P then w i else 0

theorem outside_sum (P : Finset (Fin n)) (w : Fin n → ℕ) :
    (∑ i, outside P w i) + P.sum w = ∑ i, w i := by
  simp only [outside,← sum_filter,filter_notMem_eq_sdiff]
  exact sum_sdiff (subset_univ _)

theorem outside_demand (P : Finset (Fin n)) (w : Fin n → ℕ) (A : Vertex n) :
    weightedDemand 1 (outside P w) A = 1 + (A.val \ P).sum w := by
  change 1 + (∑ i ∈ A.val, if i ∉ P then w i else 0) = _
  rw [← sum_filter,filter_notMem_eq_sdiff]

private theorem ordinary_weight {A : Vertex n} (h : A.val ⊆ P ∪ X)
    (hz : ∀ i ∈ X, w i = 0) : weightedDemand 1 (outside P w) A = 1 := by
  rw [outside_demand]
  have he : (A.val \ P).sum w = 0 := sum_eq_zero fun i hi =>
    hz i ((mem_union.mp (h (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2)
  rw [he]

private theorem Exact.cover (b : Exact P X Y w C L) (h : Aligned P X C L)
    (A : Vertex n) :
    weightedDemand 1 (outside P w) A ≤ (C A \ L).card + (two P X Y A).card := by
  by_cases hy : A.val ⊆ P ∪ Y
  · rw [ordinary_weight hy b.swap.zero]
    exact (two_y hy X).trans (Nat.le_add_left _ _)
  by_cases hx : A.val ⊆ P ∪ X
  · have hn : A.val ≠ P := by
      intro he
      apply hy
      rw [he]
      exact subset_union_left
    rw [ordinary_weight hx b.zero]
    exact (two_x (Or.inl ⟨hx,hn⟩) Y).trans (Nat.le_add_left _ _)
  rw [outside_demand]
  have eq : (C A).card = 1 + A.val.sum w := b.col.1 A
  have hs : (A.val ∩ P).sum w + (A.val \ P).sum w = A.val.sum w :=
    sum_inter_add_sum_sdiff _ _ _
  have hp := card_inter_add_card_sdiff (C A) L
  by_cases ha : (A.val ∩ P).Nonempty
  · have := b.mixed hx hy ha
    omega
  have hd : Disjoint A.val P := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp ha)
  by_cases hc : (C A ∩ L).Nonempty
  · obtain ⟨T,ht,ht'⟩ := b.spare
    have hl := (card_le_card (ht' A hd)).trans ht.le
    have he := two_x (P := P) (A := A) (Or.inr (h A hd hc)) Y
    omega
  · rw [not_nonempty_iff_eq_empty.mp hc,card_empty] at hp
    omega

/-- Two separated new colors cover the reduced demands together with all
original colors outside the local block. -/
theorem Exact.replacement (b : Exact P X Y w C L) :
    ∃ R : PaletteAssignment n 2, Separated R ∧
      ∀ A, weightedDemand 1 (outside P w) A ≤ (C A \ L).card + (R A).card := by
  rcases b.align with h|h
  · exact ⟨two P X Y,b.sep,b.cover h⟩
  · exact ⟨two P Y X,b.swap.sep,b.swap.cover h⟩

private theorem Exact.recolor (b : Exact P X Y w C L) :
    ∃ Q : PaletteAssignment n (t - P.sum w), IsWeightedColoring (weightedDemand 1 (outside P w)) Q := by
  obtain ⟨R,hr,hc⟩ := b.replacement
  let D := fun A => (univ : Finset ↥(Lᶜ)).filter fun i => i.val ∈ C A
  have he : ∀ A, (D A).card = (C A \ L).card := by
    intro A
    let f : ↥(Lᶜ) ↪ Fin t := Function.Embedding.subtype _
    have h : (D A).map f = C A \ L := by
      ext c
      constructor
      · intro hi
        obtain ⟨i,hi',rfl⟩ := mem_map.mp hi
        change i.val ∈ C A \ L
        exact mem_sdiff.mpr ⟨(mem_filter.mp hi').2,mem_compl.mp i.property⟩
      · intro hi
        obtain ⟨hc,hl⟩ := mem_sdiff.mp hi
        exact mem_map.mpr ⟨⟨c,mem_compl.mpr hl⟩,mem_filter.mpr ⟨mem_univ _,hc⟩,rfl⟩
    rw [← h,card_map]
  have ht : Fintype.card (↥(Lᶜ) ⊕ Fin 2) = t - P.sum w := by
    rw [Fintype.card_sum,Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin]
    have := card_le_univ L
    rw [Fintype.card_fin] at this
    have := b.tight
    omega
  let e := Fintype.equivFinOfCardEq ht
  let T : PaletteAssignment n (t - P.sum w) :=
    fun A => ((D A).disjSum (R A)).map e.toEmbedding
  have hs : Separated T := by
    intro A B hab
    apply (disjoint_map _).mpr
    apply disjoint_left.mpr
    rintro (i|j) hi hj
    · exact disjoint_left.mp (b.col.2 hab)
        (mem_filter.mp (inl_mem_disjSum.mp hi)).2 (mem_filter.mp (inl_mem_disjSum.mp hj)).2
    · exact disjoint_left.mp (hr hab) (inr_mem_disjSum.mp hi) (inr_mem_disjSum.mp hj)
  have hl (A : Vertex n) : weightedDemand 1 (outside P w) A ≤ (T A).card := by
    unfold T
    rw [card_map,card_disjSum,he]
    exact hc A
  choose Q hq eq using fun A => exists_subset_card_eq (hl A)
  exact ⟨Q,eq,fun A B hab => (hs hab).mono (hq A) (hq B)⟩

theorem lower (g : Grounds P X Y) (h : IsWeightedColoring (weightedDemand 1 w) C) :
    P.sum w + 2 ≤ (colors C P X Y).card := (g.block h).lower

/-- At equality both sides have weight zero. The colors on the block
can be replaced while saving exactly the weight on the central five-set. -/
theorem replacement (g : Grounds P X Y) (h : IsWeightedColoring (weightedDemand 1 w) C)
    (ht : (colors C P X Y).card = P.sum w + 2) :
    (∀ i ∈ X ∪ Y, w i = 0) ∧
    (∃ R : PaletteAssignment n 2, Separated R ∧
      ∀ A, weightedDemand 1 (outside P w) A ≤ (C A \ colors C P X Y).card + (R A).card) ∧
    ∃ Q : PaletteAssignment n (t - P.sum w), IsWeightedColoring (weightedDemand 1 (outside P w)) Q := by
  have b : Exact P X Y w C (colors C P X Y) := ⟨g.block h,ht⟩
  exact ⟨fun i hi => (mem_union.mp hi).elim (b.zero i) (b.swap.zero i),b.replacement,b.recolor⟩

/-- At fixed order, a counterexample of least total weight cannot contain
a tight block whose central five-set carries positive weight. -/
theorem minimal (g : Grounds P X Y) (h : IsWeightedColoring (weightedDemand 1 w) C)
    (hp : 0 < P.sum w) (ht : t < (∑ i, w i) + (n-10) + 2)
    (hm : ∀ (v : PointWeight n), (∑ i, v i) < ∑ i, w i →
      ∀ {r : ℕ} (Q : PaletteAssignment n r), IsWeightedColoring (weightedDemand 1 v) Q →
        (∑ i, v i) + (n-10) + 2 ≤ r) :
    P.sum w + 3 ≤ (colors C P X Y).card := by
  by_contra! bad
  have hl := lower g h
  have hu := card_le_univ (colors C P X Y)
  rw [Fintype.card_fin] at hu
  obtain ⟨Q,hq⟩ := (replacement g h (by omega)).2.2
  have hs := outside_sum P w
  have hr := hm (outside P w) (by omega) Q hq
  omega

end K5.Tight

