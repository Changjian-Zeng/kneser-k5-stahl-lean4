import K5.Four
import K5.Tests

/-! Extraction of a four-point palette pattern from a separated coloring. -/

namespace K5

open Finset

namespace Four

structure Frame (n m t D : ℕ) where
  p : Fin 4 ↪ Fin n
  e : Fin m ↪ Fin n
  apart : ∀ i j, e i ≠ p j
  w : Fin n → ℕ
  total : (∑ j, w (p j)) = D
  blank : ∀ i, w (e i) = 0
  C : PaletteAssignment n t
  legal : IsWeightedColoring (weightedDemand 1 w) C

namespace Frame

variable {n m t D : ℕ} (f : Frame n m t D)
variable {X Y : Finset (Fin m)} {B E : Finset (Fin 4)}

def ground (X : Finset (Fin m)) (B : Finset (Fin 4)) : Finset (Fin n) :=
  X.map f.e ∪ B.map f.p

def colors (X : Finset (Fin m)) (B : Finset (Fin 4)) : Finset (Fin t) :=
  (univ.filter fun A : Vertex n => A.val ⊆ f.ground X B).biUnion f.C

def column (X : Finset (Fin m)) (B : Finset (Fin 4)) : Finset (Fin t) :=
  (univ.filter fun A : Vertex n => A.val ⊆ f.ground X B ∧ B.map f.p ⊆ A.val).biUnion f.C

theorem pieces (X : Finset (Fin m)) (B : Finset (Fin 4)) :
    Disjoint (X.map f.e) (B.map f.p) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,h⟩ := mem_map.mp hy
  exact f.apart i j h.symm

theorem mono (h : X ⊆ Y) (k : B ⊆ E) : f.colors X B ⊆ f.colors Y E := by
  apply biUnion_subset_biUnion_of_subset_left
  intro A ha
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans
    (union_subset_union (map_subset_map.mpr h) (map_subset_map.mpr k))⟩

theorem sub (X : Finset (Fin m)) (B : Finset (Fin 4)) : f.column X B ⊆ f.colors X B := by
  apply biUnion_subset_biUnion_of_subset_left
  intro A ha
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩

theorem separated (h : Disjoint X Y) (k : Disjoint B E) :
    Disjoint (f.colors X B) (f.colors Y E) := by
  have hsep : Disjoint (f.ground X B) (f.ground Y E) := by
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨(disjoint_map _).mpr h, f.pieces X E⟩,
        disjoint_union_right.mpr ⟨(f.pieces Y B).symm,(disjoint_map _).mpr k⟩⟩
  apply (disjoint_biUnion_left _ _ _).mpr
  intro A hA
  apply (disjoint_biUnion_right _ _ _).mpr
  intro A' hA'
  exact f.legal.2 (hsep.mono (mem_filter.mp hA).2 (mem_filter.mp hA').2)

theorem qcard (h : X.card + B.card = 5) :
    (f.column X B).card = 1 + ∑ i ∈ B, f.w (f.p i) := by
  have hs : (f.ground X B).card = 5 := by
    rw [ground,card_union_of_disjoint (f.pieces X B),card_map,card_map,h]
  let A : Vertex n := ⟨_,hs⟩
  have he : f.column X B = f.C A := by
    apply Subset.antisymm
    · apply biUnion_subset.mpr
      intro U hu
      have hsub := (mem_filter.mp hu).2.1
      have he : U = A :=
        Subtype.ext (eq_of_subset_of_card_le hsub (by rw [hs,U.property]))
      rw [he]
    · exact subset_biUnion_of_mem _ (mem_filter.mpr
        ⟨mem_univ A,Subset.rfl,subset_union_right⟩)
  rw [he,f.legal.1]
  change 1 + (f.ground X B).sum f.w = _
  rw [ground,sum_union (f.pieces X B),sum_map,sum_map]
  simp [f.blank]

theorem witness (X : Finset (Fin m)) (c : Fin t) (hc : c ∈ f.colors X ∅) :
    ∃ Y : Finset (Fin m), Y.card = 5 ∧ c ∈ f.colors Y ∅ := by
  obtain ⟨A,ha,hm⟩ := mem_biUnion.mp hc
  have hA := (mem_filter.mp ha).2
  simp [ground] at hA
  let Y := X.filter fun i => f.e i ∈ A.val
  have hy : Y.map f.e = A.val := by
    ext y
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (hA h)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  exact ⟨Y,by rw [← card_map f.e,hy,A.property],
    mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_univ _,by simp [ground,hy]⟩,hm⟩⟩

def toPattern : Pattern4 m t D where
  w := fun i => f.w (f.p i)
  total := f.total
  S := fun X => f.colors X univ
  actual := fun X => f.colors X ∅
  Q := f.column
  mono h := f.mono h Subset.rfl
  empty := by
    apply eq_empty_of_forall_notMem
    intro c hc
    obtain ⟨A,ha,_⟩ := mem_biUnion.mp hc
    have h := card_le_card (mem_filter.mp ha).2
    simp [ground,A.property] at h
  actual_pos := by
    intro X hx
    obtain ⟨U,hu,hU⟩ := exists_subset_card_eq hx
    have h := f.qcard (X := U) (B := ∅) (by simp [hU])
    apply (card_pos.mp (show 0 < (f.column U ∅).card by omega)).mono
    exact (f.sub U ∅).trans (f.mono hu Subset.rfl)
  actual_sub := by intro X; exact f.mono Subset.rfl (empty_subset _)
  sep h := f.separated h (by simp)
  witness := f.witness
  qmono := by
    intro X Y B h
    apply biUnion_subset_biUnion_of_subset_left
    intro A ha
    obtain ⟨hA,hB⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,hA.trans
      (union_subset_union (map_subset_map.mpr h) Subset.rfl),hB⟩
  qsub := by
    intro X B
    exact (f.sub X B).trans (f.mono Subset.rfl (subset_univ B))
  qcard := f.qcard
  cross := by
    intro X Y B E h k
    exact (f.separated h k).mono (f.sub X B) (f.sub Y E)

end Frame
end Four

/-- Four designated points can have arbitrarily large nonnegative weights. -/
theorem pattern4_of_failure {n t D : ℕ} (hn : 10 ≤ n) (w : Fin n → ℕ)
    (P : PaletteAssignment n t) (hw : (∑ i,w i) = D)
    (hs : (Finset.univ.filter fun i => w i ≠ 0).card ≤ 4)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0) :
    Nonempty (Pattern4 (n-4) t D) := by
  obtain ⟨Q,hQ⟩ := trim_lossless _ P hp hz

  let Z := univ.filter fun i => w i ≠ 0
  have hZ : (∑ i ∈ Z, w i) = D := (sum_filter_ne_zero univ).trans hw
  obtain ⟨B,hB,hb⟩ := exists_superset_card_eq hs (by simpa using (show 4 ≤ n by omega))
  have hbc : Bᶜ.card = n-4 := by simp [card_compl,hb]
  let p : Fin 4 ↪ Fin n :=
    (equivFinOfCardEq hb).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let e : Fin (n-4) ↪ Fin n :=
    (equivFinOfCardEq hbc).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hm (j : Fin 4) : p j ∈ B := ((equivFinOfCardEq hb).symm j).property
  have hm' (i : Fin (n-4)) : e i ∈ Bᶜ := ((equivFinOfCardEq hbc).symm i).property
  suffices f : Nonempty (Four.Frame n (n-4) t D) from f.elim fun F => ⟨F.toPattern⟩
  refine ⟨⟨p,e,?_,w,?_,?_,Q,hQ⟩⟩
  · intro i j hij
    exact (mem_compl.mp (hm' i)) (hij.symm ▸ hm j)
  · have he : univ.map p = B := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        exact hm i
      · simp [hb]
    have hl := sum_le_sum_of_subset (f := w) (show Z ⊆ B from hB)
    have hu := sum_le_sum_of_subset (f := w) (subset_univ B)
    rw [← Finset.sum_map univ p w,he]
    omega
  · intro i
    by_contra h
    exact (mem_compl.mp (hm' i)) (hB (mem_filter.mpr ⟨mem_univ _,h⟩))

open scoped Classical in
/-- The same extraction with the bundled point-weight domain. -/
theorem pattern4_of_weight {n t D : ℕ} (hn : 10 ≤ n) (w : PointWeight n)
    (P : PaletteAssignment n t) (hw : (∑ i,w i) = D)
    (hs : (Finset.univ.filter fun i : Fin n => w i ≠ 0).card ≤ 4)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0) :
    Nonempty (Pattern4 (n-4) t D) := by
  unfold PointWeight at w
  refine pattern4_of_failure hn w P hw ?_ hp hz
  have hc : ∀ (d₁ d₂ : DecidablePred fun i : Fin n => w i ≠ 0),
      (@Finset.filter _ (fun i => w i ≠ 0) d₁ univ).card ≤
        (@Finset.filter _ (fun i => w i ≠ 0) d₂ univ).card := by
    intro d₁ d₂
    rw [Subsingleton.elim d₁ d₂]
  exact le_trans (hc _ _) hs

end K5
