import K5.TightMixed

/-! Alignment of exceptions and the two replacement color classes. -/

namespace K5.Tight

open Finset

variable {n t : ℕ} {P X Y : Finset (Fin n)} {w : Fin n → ℕ}
  {C : PaletteAssignment n t} {L : Finset (Fin t)} {A B : Vertex n}

def Aligned (P X : Finset (Fin n)) (C : PaletteAssignment n t) (L : Finset (Fin t)) : Prop :=
  ∀ A, Disjoint A.val P → (C A ∩ L).Nonempty → X ⊆ A.val

theorem Exact.spare (b : Exact P X Y w C L) :
    ∃ T : Finset (Fin t), T.card = 1 ∧ ∀ A, Disjoint A.val P → C A ∩ L ⊆ T := by
  let V : Vertex n := ⟨P,b.cp⟩
  have hv : (C V).card = 1 + P.sum w := b.col.1 V
  have hs : C V ⊆ L := b.left V subset_union_left
  refine ⟨L \ C V,?_,?_⟩
  · rw [card_sdiff_of_subset hs,hv,b.tight]
    omega
  · intro A ha c hc
    obtain ⟨hc,hl⟩ := mem_inter.mp hc
    exact mem_sdiff.mpr ⟨hl,disjoint_left.mp (b.col.2 (show KneserAdj A V from ha)) hc⟩

/-- Missing a point on the opposite side forces every lost color
into each singleton completion on this side. -/
private theorem Exact.forced (b : Exact P X Y w C L) (ha : Disjoint A.val P)
    (hy : ¬ Y ⊆ A.val) {i : Fin n} (hi : i ∈ P) (hb : Fits X {i} B) :
    C A ∩ L ⊆ C B := by
  obtain ⟨y,hy,hya⟩ := not_subset.mp hy
  have hs := singleton_subset_iff.mpr hi
  have hu : P \ {i} ⊆ P := sdiff_subset
  have hc : (P \ {i}).card = 4 := by rw [card_sdiff_of_subset hs,b.cp,card_singleton]
  have hd := b.py.mono_right (singleton_subset_iff.mpr hy)
  obtain ⟨V,hv⟩ := complete hu (by omega) hd (by rw [hc,card_singleton])
  have hv' : Fits Y (P \ {i}) V :=
    ⟨hv.1,hv.2.trans (union_subset_union Subset.rfl (singleton_subset_iff.mpr hy))⟩
  have hd' : KneserAdj A V :=
    (disjoint_union_right.mpr ⟨ha.mono_right hu,disjoint_singleton_right.mpr hya⟩).mono_right hv.2
  intro c h
  obtain ⟨h,hl⟩ := mem_inter.mp h
  rw [← b.partition hs hb hv'] at hl
  exact (mem_union.mp hl).resolve_right (disjoint_left.mp (b.col.2 hd') h)

theorem Exact.align (b : Exact P X Y w C L) : Aligned P X C L ∨ Aligned P Y C L := by
  by_contra! h
  obtain ⟨hx,hy⟩ := h
  unfold Aligned at hx hy
  push Not at hx hy
  obtain ⟨A,ha,⟨c,hc⟩,hxa⟩ := hx
  obtain ⟨B,hb,⟨d,hd⟩,hyb⟩ := hy
  obtain ⟨T,ht,hs⟩ := b.spare
  have he := card_le_one.mp ht.le _ (hs A ha hc) _ (hs B hb hd)
  subst d
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < P.card by rw [b.cp]; decide)
  obtain ⟨U,_,hu,_,_⟩ := b.single hi
  obtain ⟨V,_,hv,_,_⟩ := b.swap.single hj
  have hcu := b.forced hb hyb hi hu hd
  have hcv := b.swap.forced ha hxa hj hv hc
  have had := b.sides (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
    (by simp [hij]) hu hv
  exact disjoint_left.mp (b.col.2 had) hcu hcv

def primary (P X : Finset (Fin n)) (A : Vertex n) : Prop :=
  (A.val ⊆ P ∪ X ∧ A.val ≠ P) ∨ X ⊆ A.val

private theorem ordinary (hp : P.card = 5) (hx : X.card = 4)
    (ha : A.val ⊆ P ∪ X) (hb : B.val ⊆ P ∪ X) : ¬ KneserAdj A B := by
  intro hd
  have h := (card_le_card (union_subset ha hb)).trans (card_union_le P X)
  rw [card_union_of_disjoint hd,A.property,B.property,hp,hx] at h
  omega

private theorem side_hit (hp : P.card = 5) (hx : X.card = 4) (ha : primary P X A) :
    ¬ Disjoint A.val X := by
  intro hd
  rcases ha with ⟨hs,hne⟩|hs
  · apply hne
    refine eq_of_subset_of_card_le ?_ (by rw [hp,A.property])
    exact fun i hi => (mem_union.mp (hs hi)).resolve_right (disjoint_left.mp hd hi)
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
    exact disjoint_left.mp hd (hs hi) hi

private theorem together (hp : P.card = 5) (hx : X.card = 4)
    (ha : primary P X A) (hb : primary P X B) : ¬ KneserAdj A B := by
  intro hd
  have sa := side_hit hp hx ha
  have sb := side_hit hp hx hb
  rcases ha with ⟨ha,_⟩|ha
  · rcases hb with ⟨hb,_⟩|hb
    · exact ordinary hp hx ha hb hd
    · exact sa (Disjoint.mono_right hb hd)
  · exact sb (Disjoint.mono_right ha (kneserAdj_symm hd))

open scoped Classical
noncomputable def two (P X Y : Finset (Fin n)) : PaletteAssignment n 2 :=
  fun A => univ.filter fun j => if j = 0 then primary P X A else A.val ⊆ P ∪ Y

theorem Grounds.sep (b : Grounds P X Y) : Separated (two P X Y) := by
  intro A B hd
  refine disjoint_left.mpr fun j ha hb => ?_
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  by_cases hj : j = 0
  · rw [ite_eq_left hj] at ha' hb'
    exact together b.cp b.cx ha' hb' hd
  · rw [ite_eq_right hj] at ha' hb'
    exact ordinary b.cp b.cy ha' hb' hd

theorem two_x (h : primary P X A) (Y : Finset (Fin n)) : 1 ≤ (two P X Y A).card :=
  card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,by simpa using h⟩⟩

theorem two_y (h : A.val ⊆ P ∪ Y) (X : Finset (Fin n)) : 1 ≤ (two P X Y A).card :=
  card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_univ _,by simpa using h⟩⟩

end K5.Tight

