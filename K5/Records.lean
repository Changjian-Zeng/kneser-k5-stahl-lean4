import K5.Flags

namespace K5.Pattern
open Finset
variable {m t : ℕ}

abbrev Tag (m t : ℕ) := Side m ⊕ (Fin 3 → Finset (Fin t))

noncomputable def face (x : Side m) : Side m :=
  if h : 3 ≤ x.card then (exists_subset_card_eq h).choose else ∅

theorem face_spec {x : Side m} (h : 3 ≤ x.card) : face x ⊆ x ∧ (face x).card = 3 := by
  unfold face
  simp only [h, ↓reduceDIte]
  exact (exists_subset_card_eq h).choose_spec

noncomputable def tag (p : Pattern m t) (x : Side m) : Tag m t :=
  if 3 ≤ x.card then .inr (p.Q (face x)) else .inl x

def tags (p : Pattern m t) : Tag m t → Finset (Fin t)
  | .inl x => p.S x
  | .inr q => support q

theorem tag_sub (p : Pattern m t) (x : Side m) : p.tags (p.tag x) ⊆ p.S x := by
  unfold tag
  split
  next h => exact (p.qsub (face_spec h).2).trans (p.mono (face_spec h).1)
  next => exact Subset.rfl

private theorem coverage {p : Pattern m t} {X : Flags m} {x : Side m} (hx : x ∈ X)
    (he : x.card = 4)
    (hs : ∀ z ∈ X, 2 ≤ z.card ∧ z.card ≤ 4)
    (hc : ∀ y ∈ X, ∀ z ∈ X, y ⊆ z ∨ z ⊆ y)
    {q : Fin 3 → Finset (Fin t)} (hq : ∀ z ⊆ x, z.card = 3 → p.Q z = q) :
    (X.image p.tag).card ≤ 2 ∧
    ∀ u ∈ X.image p.tag, (u = .inr q ∧ 3 ≤ (p.tags u).card) ∨
      (∃ y ∈ X, u = .inl y ∧ 4 ≤ (p.tags u).card) := by
  have hmap (u) (hu : u ∈ X.image p.tag) :
      (u = .inr q ∧ 3 ≤ (p.tags u).card) ∨
      (∃ y ∈ X, u = .inl y ∧ 4 ≤ (p.tags u).card) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    unfold tag
    split
    next h =>
      have hzx : z ⊆ x := (hc z hz x hx).elim id fun e =>
        (eq_of_subset_of_card_le e ((hs z hz).2.trans he.ge)) ▸ Subset.rfl
      exact Or.inl ⟨congrArg Sum.inr (hq _ ((face_spec h).1.trans hzx) (face_spec h).2),
        p.qcard (face_spec h).2⟩
    next => exact Or.inr ⟨_,hz,rfl,p.four (hs z hz).1⟩
  refine ⟨?_, hmap⟩
  have top {z} (hz : z ∈ X) (h3 : 3 ≤ z.card) : p.tag z = .inr q := by
    have hzx : z ⊆ x := (hc z hz x hx).elim id fun e =>
      (eq_of_subset_of_card_le e ((hs z hz).2.trans he.ge)) ▸ Subset.rfl
    simp only [tag,h3,↓reduceIte,hq _ ((face_spec h3).1.trans hzx) (face_spec h3).2]
  by_cases h : ∃ y ∈ X, y.card = 2
  · obtain ⟨y,hy,ey⟩ := h
    have sub : X.image p.tag ⊆ {p.tag y,Sum.inr q} := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      by_cases h3 : 3 ≤ z.card
      · simp [top hz h3]
      have : z = y := (hc z hz y hy).elim
        (fun e => eq_of_subset_of_card_le e (by have := hs z hz; omega))
        (fun e => (eq_of_subset_of_card_le e (by omega)).symm)
      simp [this]
    exact (card_le_card sub).trans (card_le_two)
  · push Not at h
    have sub : X.image p.tag ⊆ {Sum.inr q} := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      exact mem_singleton.mpr (top hz (by have := hs z hz; have := h z hz; omega))
    exact (card_le_card sub).trans (by simp)

/-- The two large ranks can share a vector on each side of a tight pair.
The two records must be distinct across the pair. -/
theorem hall_special (p : Pattern m t) {X Y : Flags m} (h : Opposed X Y)
    (he : Special p X Y) :
    Disjoint (X.image p.tag) (Y.image p.tag) ∧
      Hall p.tags (X.image p.tag ∪ Y.image p.tag) := by
  obtain ⟨x,hx,y,hy,ex,ey,e⟩ := he
  obtain ⟨q,r,ne,hq,hr⟩ := p.tight (h.cross _ hx _ hy) ex ey e
  obtain ⟨ca,ha⟩ := coverage hx ex h.sizeX h.linX hq
  obtain ⟨cb,hb⟩ := coverage hy ey h.sizeY h.linY hr
  constructor
  · refine disjoint_left.mpr fun u hu hv => ?_
    rcases ha _ hu with ⟨eq,_⟩|⟨a,h1,eq,_⟩ <;>
      rcases hb _ hv with ⟨er,_⟩|⟨b,h2,er,_⟩
    · exact ne (Sum.inr.inj (eq.symm.trans er))
    · cases eq.symm.trans er
    · cases eq.symm.trans er
    · have := Sum.inl.inj (eq.symm.trans er)
      subst b
      exact disjoint_left.mp h.separate h1 h2
  intro U hu
  have bound := (card_le_card hu).trans (card_union_le _ _)
  by_cases big : ∃ z ∈ U, 4 ≤ (p.tags z).card
  · obtain ⟨z,hz,h4⟩ := big
    exact le_trans (by omega : U.card ≤ 4)
      (h4.trans (card_le_card (subset_biUnion_of_mem _ hz)))
  push Not at big
  have sub : U ⊆ {Sum.inr q, Sum.inr r} := by
    intro u hU
    have := big u hU
    rcases mem_union.mp (hu hU) with hL | hR
    · rcases ha u hL with ⟨e,_⟩|⟨_,_,_,h4⟩
      · simp [e]
      · omega
    · rcases hb u hR with ⟨e,_⟩|⟨_,_,_,h4⟩
      · simp [e]
      · omega
  have hle : U.card ≤ 2 := (card_le_card sub).trans card_le_two
  by_cases h0 : U.card = 0
  · omega
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  have h3 : 3 ≤ (p.tags z).card := by
    rcases mem_union.mp (hu hz) with hL|hR
    · rcases ha z hL with ⟨_,a⟩|⟨_,_,_,a⟩ <;> omega
    · rcases hb z hR with ⟨_,a⟩|⟨_,_,_,a⟩ <;> omega
  exact (hle.trans (by omega : 2 ≤ (p.tags z).card)).trans
    (card_le_card (subset_biUnion_of_mem _ hz))

end K5.Pattern
