import K5.Pattern
import K5.Weighted.Exact

/-!
## Palette records for a marked triple

Three distinguished points carry three units of weight in total. All
arguments use lower bounds on the palette sizes. On tight pairs,
complementarity itself forces the required equalities.
-/

namespace K5

open Finset

namespace Marked

/-- Embeddings distinguish the unmarked points from the marked triple. -/
structure Frame (n m t : ℕ) where
  p : Fin 3 ↪ Fin n
  e : Fin m ↪ Fin n
  apart : ∀ i j, e i ≠ p j
  w : PointWeight n
  total : (∑ j, w (p j)) = 3
  C : PaletteAssignment n t
  sep : Separated C
  demand : ∀ A, weightedDemand 1 w A ≤ (C A).card

namespace Frame

variable {n m t : ℕ} (f : Frame n m t)
variable {X Y Z : Finset (Fin m)} {B D : Finset (Fin 3)}

def ground (X : Finset (Fin m)) (B : Finset (Fin 3)) : Finset (Fin n) :=
  X.map f.e ∪ B.map f.p

def colors (X : Finset (Fin m)) (B : Finset (Fin 3)) : Finset (Fin t) :=
  (univ.filter fun A : Vertex n => A.val ⊆ f.ground X B).biUnion f.C

def sides (X : Finset (Fin m)) := f.colors X univ
def record (X : Finset (Fin m)) (i : Fin 3) := f.colors X (univ.erase i)
def single (X : Finset (Fin m)) (i : Fin 3) := f.colors X {i}

theorem pieces (X : Finset (Fin m)) (B : Finset (Fin 3)) :
    Disjoint (X.map f.e) (B.map f.p) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,h⟩ := mem_map.mp hy
  exact f.apart i j h.symm

theorem mono (h : X ⊆ Y) (k : B ⊆ D) : f.colors X B ⊆ f.colors Y D := by
  apply biUnion_subset_biUnion_of_subset_left
  intro A ha
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans
    (union_subset_union (map_subset_map.mpr h) (map_subset_map.mpr k))⟩

theorem separated (h : Disjoint X Y) (k : Disjoint B D) :
    Disjoint (f.colors X B) (f.colors Y D) := by
  have hsep : Disjoint (f.ground X B) (f.ground Y D) := by
    exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨(disjoint_map _).mpr h, f.pieces X D⟩,
        disjoint_union_right.mpr ⟨(f.pieces Y B).symm,(disjoint_map _).mpr k⟩⟩
  apply (disjoint_biUnion_left _ _ _).mpr
  intro A hA
  apply (disjoint_biUnion_right _ _ _).mpr
  intro A' hA'
  exact f.sep (hsep.mono (mem_filter.mp hA).2 (mem_filter.mp hA').2)

theorem room (h : X.card + B.card = 5) :
    1 + (∑ i ∈ B, f.w (f.p i)) ≤ (f.colors X B).card := by
  have hs : (f.ground X B).card = 5 := by
    rw [ground,card_union_of_disjoint (f.pieces X B),card_map,card_map,h]
  let A : Vertex n := ⟨_,hs⟩
  have hA : f.C A ⊆ f.colors X B :=
    subset_biUnion_of_mem _ (mem_filter.mpr ⟨mem_univ A,Subset.rfl⟩)
  have hl := sum_le_sum_of_subset (f := f.w)
    (show B.map f.p ⊆ A.val from subset_union_right)
  rw [Finset.sum_map B f.p f.w] at hl
  exact (Nat.add_le_add_left hl 1).trans ((f.demand A).trans (card_le_card hA))

theorem four (h : 2 ≤ X.card) : 4 ≤ (f.sides X).card := by
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq h
  have hr := f.room (X := T) (B := univ) (by simp [he])
  rw [f.total] at hr
  exact hr.trans (card_le_card (f.mono ht Subset.rfl))

theorem single_min (h : X.card = 4) (i : Fin 3) :
    1 + f.w (f.p i) ≤ (f.single X i).card := by
  simpa [single] using f.room (X := X) (B := {i}) (by simp [h])

theorem partition_min (h : Disjoint X Y) (hx : X.card = 3) (hy : Y.card = 4)
    (i : Fin 3) : 5 ≤ (f.record X i ∪ f.single Y i).card := by
  have hs : Disjoint (f.record X i) (f.single Y i) := f.separated h (by simp)
  have hr := f.room (X := X) (B := univ.erase i) (by simp [hx])
  have hq := f.single_min hy i
  have ht := sum_erase_add univ (fun j => f.w (f.p j)) (mem_univ i)
  rw [f.total] at ht
  rw [card_union_of_disjoint hs, record]
  omega

theorem five (h : Disjoint X Y) (hx : 3 ≤ X.card) (hy : 4 ≤ Y.card) :
    5 ≤ (f.sides X ∪ f.sides Y).card := by
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq hx
  obtain ⟨V,hv,hV⟩ := exists_subset_card_eq hy
  exact (f.partition_min (h.mono hu hv) hU hV 0).trans <| card_le_card <|
    union_subset_union (f.mono hu (subset_univ _)) (f.mono hv (subset_univ _))

theorem record_sub (X : Finset (Fin m)) : support (f.record X) ⊆ f.sides X :=
  biUnion_subset.mpr fun _ _ => f.mono Subset.rfl (subset_univ _)

theorem record_size (hx : X.card = 3) : 3 ≤ (support (f.record X)).card := by
  have hs : ∃ i, f.w (f.p i) ≤ 1 := by
    by_contra! bad
    have h := sum_le_sum (s := univ) (f := fun _ : Fin 3 => 2)
      (g := fun j => f.w (f.p j)) (fun j _ => bad j)
    rw [f.total] at h
    simp at h
  obtain ⟨i,hi⟩ := hs
  have hr := f.room (X := X) (B := univ.erase i) (by simp [hx])
  have ht := sum_erase_add univ (fun j => f.w (f.p j)) (mem_univ i)
  rw [f.total] at ht
  apply le_trans _ (card_le_card (subset_biUnion_of_mem (f.record X) (mem_univ i)))
  unfold record
  omega

/-- On a tight pair the two complementary palettes fill every color. -/
theorem fill {L : Finset (Fin t)} (h : Disjoint X Y)
    (hx : X.card = 3) (hy : Y.card = 4)
    (hX : f.sides X ⊆ L) (hY : f.sides Y ⊆ L) (hL : L.card = 5) (i : Fin 3) :
    f.record X i = L \ f.single Y i ∧ f.single Y i = L \ f.record X i := by
  have hr : f.record X i ⊆ L := (f.mono Subset.rfl (subset_univ _)).trans hX
  have hs : f.single Y i ⊆ L := (f.mono Subset.rfl (subset_univ _)).trans hY
  have hd : Disjoint (f.record X i) (f.single Y i) := f.separated h (by simp)
  have huge := f.partition_min h hx hy i
  rw [card_union_of_disjoint hd] at huge
  constructor
  · apply eq_of_subset_of_card_le
    · exact fun a ha => mem_sdiff.mpr ⟨hr ha,disjoint_left.mp hd ha⟩
    · rw [card_sdiff_of_subset hs]
      omega
  · apply eq_of_subset_of_card_le
    · exact fun a ha => mem_sdiff.mpr ⟨hs ha,disjoint_left.mp hd.symm ha⟩
    · rw [card_sdiff_of_subset hr]
      omega

theorem tight (h : Disjoint X Y) (hx : X.card = 4) (hy : Y.card = 4)
    (hL : (f.sides X ∪ f.sides Y).card = 5) :
    ∃ q r, q ≠ r ∧ (∀ Z ⊆ X, Z.card = 3 → f.record Z = q) ∧
      (∀ Z ⊆ Y, Z.card = 3 → f.record Z = r) := by
  let L := f.sides X ∪ f.sides Y
  let q := fun i => L \ f.single Y i
  let r := fun i => L \ f.single X i
  have left {T : Finset (Fin m)} (ht : T ⊆ X) (hT : T.card = 3) :=
    f.fill (L := L) (h.mono_left ht) hT hy
      ((f.mono ht Subset.rfl).trans subset_union_left) subset_union_right hL
  have right {T : Finset (Fin m)} (ht : T ⊆ Y) (hT : T.card = 3) :=
    f.fill (L := L) (h.symm.mono_left ht) hT hx
      ((f.mono ht Subset.rfl).trans subset_union_right) subset_union_left hL
  refine ⟨q,r,?_,fun _ ht hT => funext fun i => (left ht hT i).1,
    fun _ ht hT => funext fun i => (right ht hT i).1⟩
  intro he
  obtain ⟨U,hu,hU⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
  obtain ⟨V,hv,hV⟩ := exists_subset_card_eq (show 3 ≤ Y.card by omega)
  have same (i : Fin 3) : f.single X i = f.single Y i := by
    have eq : f.record U i = f.record V i :=
      (left hu hU i).1.trans ((congrFun he i).trans (right hv hV i).1.symm)
    rw [(right hv hV i).2, (left hu hU i).2, eq]
  have pair : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (f.single X) := by
    intro i _ j _ hij
    change Disjoint (f.single X i) (f.single X j)
    rw [same j]
    exact f.separated h (by simpa)
  have hsub : univ.biUnion (f.single X) ⊆ f.sides X ∪ f.sides Y :=
    biUnion_subset.mpr fun _ _ => (f.mono Subset.rfl (subset_univ _)).trans subset_union_left
  have hp := card_le_card hsub
  rw [card_biUnion pair, hL] at hp
  have hs := sum_le_sum (s := univ) (fun i _ => f.single_min hx i)
  rw [sum_add_distrib,f.total] at hs
  simp at hs
  omega

def toPattern : Pattern m t where
  S := f.sides
  Q := f.record
  actual := fun X => f.colors X ∅
  mono h := f.mono h Subset.rfl
  four := f.four
  five := f.five
  qsub _ := f.record_sub _
  qcard := f.record_size
  tight := f.tight
  actual_pos := by
    intro X hx
    obtain ⟨U,hu,hU⟩ := exists_subset_card_eq hx
    have h := f.room (X := U) (B := ∅) (by simp [hU])
    exact card_pos.mp (by simpa using h.trans (card_le_card (f.mono hu Subset.rfl)))
  actual_sub := by intro X; exact f.mono Subset.rfl (empty_subset _)
  sep h := f.separated h (by simp)


end Frame

variable {n t : ℕ}

/-- Choose a marked triple and coordinates for its complement. -/
theorem make_frame (hn : 3 ≤ n) (w : PointWeight n) (P : PaletteAssignment n t)
    (hd : (∑ i, w i) = 3) (hp : Separated P)
    (hz : ∀ A, weightedDemand 1 w A ≤ (P A).card) : Nonempty (Frame n (n-3) t) := by
  unfold PointWeight at w
  let Z := univ.filter fun i => w i ≠ 0
  have hs : (∑ i ∈ Z, w i) = 3 := (sum_filter_ne_zero univ).trans hd
  have hZ : Z.card ≤ 3 := by
    have h := sum_le_sum (s := Z) (f := fun _ => 1) (g := w) fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
    simpa [hs] using h
  obtain ⟨B,hB,hb⟩ := exists_superset_card_eq hZ (by simpa)
  have hbc : Bᶜ.card = n-3 := by simp [card_compl,hb]
  let p : Fin 3 ↪ Fin n :=
    (equivFinOfCardEq hb).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let e : Fin (n-3) ↪ Fin n :=
    (equivFinOfCardEq hbc).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hm (j : Fin 3) : p j ∈ B := ((equivFinOfCardEq hb).symm j).property
  have hm' (i : Fin (n-3)) : e i ∈ Bᶜ := ((equivFinOfCardEq hbc).symm i).property
  refine ⟨⟨p,e,?_,w,?_,P,hp,hz⟩⟩
  · intro i j hij
    exact (mem_compl.mp (hm' i)) (hij.symm ▸ hm j)
  · have he : univ.map p = B := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        exact hm i
      · simp [hb]
    have hl := sum_le_sum_of_subset (f := w) hB
    have hu := sum_le_sum_of_subset (f := w) (subset_univ B)
    rw [← Finset.sum_map univ p w,he]
    omega


end Marked

/-- Raise total weight to three using additional star colors, then read
the support pattern. Trimming oversized palettes is unnecessary. -/
theorem pattern_of_failure {n t : ℕ} (hn : 10 ≤ n) (w : PointWeight n)
    (P : PaletteAssignment n t) (hd : (∑ i,w i) ≤ 3)
    (ht : t = n-9+(∑ i,w i)) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0) :
    Nonempty (Pattern (n-3) (n-6)) := by
  have hs (A : Vertex n) : weightedDemand 1 w A ≤ (P A).card := by
    have h := single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
      (fun _ _ => Nat.zero_le _) (mem_univ A)
    unfold shortfall at hz
    omega
  let z : Fin n := ⟨0, by omega⟩
  unfold PointWeight at w
  let v : Fin n → ℕ := fun i => if i = z then 3 - ∑ j, w j else 0
  have hv : (∑ i,v i) = 3 - (∑ i,w i) := by simp [v]
  let u : PointWeight n := fun i => w i + v i
  have hu : (∑ i,u i) = 3 := by
    change (∑ i, (w i + v i)) = _
    rw [sum_add_distrib, hv]
    omega
  have hq := Stahl.append_stars (fun A => (P A).card) P ⟨fun _ => rfl,hp⟩ v
  rw [show t + (∑ i,v i) = n-6 by omega] at hq
  obtain ⟨Q,hQ⟩ := hq
  have hle (A : Vertex n) : weightedDemand 1 u A ≤ (Q A).card := by
    change 1 + (∑ i ∈ A.val, (w i + v i)) ≤ _
    rw [sum_add_distrib,hQ.1,← Nat.add_assoc]
    exact Nat.add_le_add_right (hs A) _
  obtain ⟨f⟩ := Marked.make_frame (by omega) u Q hu hQ.2 hle
  exact ⟨f.toPattern⟩

end K5
