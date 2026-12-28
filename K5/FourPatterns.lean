import K5.Four

/-! ## Restrictions from complementary pairs of marked points -/

namespace K5.Pattern4

open Finset

variable {m t D : ℕ} (p : Pattern4 m t D)
variable {X Y U V : Finset (Fin m)} {I : Finset (Fin 4)}
variable {i j : Fin 4}

theorem pair_compl (hi : I.card = 2) : Iᶜ.card = 2 := by
  simp [card_compl,hi]

theorem pair_total (I : Finset (Fin 4)) :
    (1 + ∑ i ∈ I, p.w i) + (1 + ∑ i ∈ Iᶜ, p.w i) = D+2 := by
  have h := sum_add_sum_compl I p.w
  rw [p.total] at h
  omega

theorem cross_card (h : Disjoint X Y) (I : Finset (Fin 4)) :
    (p.Q X I).card + (p.Q Y Iᶜ).card ≤ (p.S X ∪ p.S Y).card := by
  rw [← card_union_of_disjoint (p.cross h disjoint_compl_right)]
  exact card_le_card (union_subset_union p.qsub p.qsub)

theorem cross_lower (hx : 3 ≤ X.card) (hy : 3 ≤ Y.card) (hi : I.card = 2) :
    D + 2 ≤ (p.Q X I).card + (p.Q Y Iᶜ).card := by
  have h := pair_compl hi
  have ht := p.pair_total I
  have ha := p.qmin (X := X) (I := I) (by omega)
  have hb := p.qmin (X := Y) (I := Iᶜ) (by omega)
  omega

theorem tight_fixed (h : Disjoint X Y) (hx : 3 ≤ X.card) (hy : 3 ≤ Y.card)
    (hl : (p.S X ∪ p.S Y).card = D+2) (hi : I.card = 2) : p.Fixed X I := by
  have h' := pair_compl hi
  have ht := p.pair_total I
  have ha := p.qmin (X := X) (I := I) (by omega)
  have hb := p.qmin (X := Y) (I := Iᶜ) (by omega)
  have hc := p.cross_card h I
  unfold Fixed
  omega

theorem variable_fill (h : Disjoint X Y) (hx : 3 ≤ X.card) (hy : 3 ≤ Y.card)
    (hl : (p.S X ∪ p.S Y).card ≤ D+3) (hi : I.card = 2) (hv : ¬ p.Fixed X I) :
    p.Fixed Y Iᶜ ∧ (p.Q X I).card = 2 + (∑ i ∈ I, p.w i) ∧
      p.Q X I = (p.S X ∪ p.S Y) \ p.Q Y Iᶜ := by
  have h' := pair_compl hi
  have ht := p.pair_total I
  have ha := p.qmin (X := X) (I := I) (by omega)
  have hb := p.qmin (X := Y) (I := Iᶜ) (by omega)
  have hc := p.cross_card h I
  unfold Fixed at *
  refine ⟨by omega,by omega,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    exact mem_sdiff.mpr ⟨mem_union_left _ (p.qsub ha),
      disjoint_left.mp (p.cross h disjoint_compl_right) ha⟩
  · rw [card_sdiff_of_subset (p.qsub.trans subset_union_right)]
    omega

theorem full_fixed (h : Disjoint X Y) (hx : 3 ≤ X.card) (hy : 3 ≤ Y.card)
    (hl : (p.S X ∪ p.S Y).card = D+2) (hu : U ⊆ X) (hu' : U.card = 3) :
    p.full U = p.full X := by
  funext I
  unfold full
  split
  next hi => exact p.fixed_face (p.tight_fixed h hx hy hl hi) hu (by omega)
  next => rfl

private theorem pair_separates (hij : i ≠ j) :
    ∃ J : Finset (Fin 4), J.card = 2 ∧ i ∈ J ∧ j ∈ Jᶜ := by
  obtain ⟨J,hi,hj,hc⟩ := exists_subsuperset_card_eq
    (show ({i} : Finset (Fin 4)) ⊆ univ.erase j by simp [hij])
    (show ({i} : Finset (Fin 4)).card ≤ 2 by simp) (by simp)
  exact ⟨J,hc,singleton_subset_iff.mp hi,
    mem_compl.mpr fun h => (mem_erase.mp (hj h)).1 rfl⟩

private theorem tight_A (h : Disjoint X Y) (hx : X.card = 4) (hy : Y.card = 3)
    (hl : (p.S X ∪ p.S Y).card = D+2) (hi : I.card = 2) (hi' : i ∈ I) :
    p.A X i ⊆ p.Q X I := by
  have he : p.Q X I ∪ p.Q Y Iᶜ = p.S X ∪ p.S Y := by
    apply eq_of_subset_of_card_le (union_subset_union p.qsub p.qsub)
    rw [card_union_of_disjoint (p.cross h disjoint_compl_right),hl]
    exact p.cross_lower (by omega) (by omega) hi
  intro a ha
  have hs : a ∈ p.S X ∪ p.S Y := mem_union_left _ (p.qsub ha)
  rw [← he] at hs
  exact (mem_union.mp hs).resolve_right
    (disjoint_left.mp (p.cross h (disjoint_singleton_left.mpr (by simpa))) ha)

/-- A tight four-by-three pair has distinct full records, constant
on the three-element faces of the four-element side. -/
theorem tight43 (h : Disjoint X Y) (hx : X.card = 4) (hy : Y.card = 3)
    (hl : (p.S X ∪ p.S Y).card = D+2) :
    p.full X ≠ p.full Y ∧ ∀ U ⊆ X, U.card = 3 → p.full U = p.full X := by
  refine ⟨?_,fun _ hu hu' => p.full_fixed h (by omega) hy.ge hl hu hu'⟩
  intro he
  have hd : (↑(univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (p.A X) := by
    intro i _ j _ hij
    obtain ⟨I,hI,hi,hj⟩ := pair_separates hij
    have eq : p.Q X Iᶜ = p.Q Y Iᶜ := by
      simpa [full,pair_compl hI] using congrFun he Iᶜ
    have hsub := p.tight_A h hx hy hl (pair_compl hI) hj
    rw [eq] at hsub
    exact (p.cross h disjoint_compl_right).mono (p.tight_A h hx hy hl hI hi) hsub
  have hu := card_le_card (show univ.biUnion (p.A X) ⊆ p.S X ∪ p.S Y from
    biUnion_subset.mpr fun _ _ => p.qsub.trans subset_union_left)
  rw [card_biUnion hd,hl] at hu
  simp_rw [p.A_card hx] at hu
  rw [sum_add_distrib,p.total,sum_const,card_univ,Fintype.card_fin] at hu
  simp at hu
  omega

/-- If the same column varies on both sides, the other columns cannot agree. -/
theorem variable44 (h : Disjoint X Y) (hx : X.card = 4) (hy : Y.card = 4)
    (hl : (p.S X ∪ p.S Y).card ≤ D+3) (hi : I.card = 2)
    (hX : ¬ p.Fixed X I) (hY : ¬ p.Fixed Y I) :
    p.Q X Iᶜ ≠ p.Q Y Iᶜ := by
  intro he
  obtain ⟨_,hsize,hfx⟩ := p.variable_fill h (by omega) (by omega) hl hi hX
  have hl' : (p.S Y ∪ p.S X).card ≤ D+3 := by rw [union_comm]; exact hl
  obtain ⟨_,_,hfy⟩ := p.variable_fill h.symm (by omega) (by omega) hl' hi hY
  rw [union_comm,he] at hfy
  have eq := hfx.trans hfy.symm
  obtain ⟨i,j,hij,hpair⟩ := card_eq_two.mp (pair_compl hi)
  have hi' : i ∉ I := mem_compl.mp (by rw [hpair]; simp)
  have hj' : j ∉ I := mem_compl.mp (by rw [hpair]; simp)
  have hd : Disjoint (p.A X i) (p.A Y j) := p.cross h (by simpa)
  have hd' : Disjoint (p.A X i ∪ p.A Y j) (p.Q X I) := by
    apply disjoint_union_left.mpr
    constructor
    · rw [eq]
      exact p.cross h (disjoint_singleton_left.mpr hi')
    · exact p.cross h.symm (disjoint_singleton_left.mpr hj')
  have hs := card_le_card (show (p.A X i ∪ p.A Y j) ∪ p.Q X I ⊆ p.S X ∪ p.S Y from
    union_subset (union_subset_union p.qsub p.qsub) (p.qsub.trans subset_union_left))
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd,p.A_card hx,p.A_card hy] at hs
  have ht := p.pair_total I
  rw [hpair,sum_pair hij] at ht
  omega

variable {z : Fin t}

/-- The orientation determined by the extra color at equal records. -/
def Extra (X Y : Finset (Fin m)) (I : Finset (Fin 4)) (z : Fin t) : Prop :=
  (∀ i, z ∈ p.A X i) ∧ (∀ i, z ∉ p.A Y i) ∧ p.Fixed Y I ∧ p.Fixed Y Iᶜ

private theorem block (h : Disjoint X Y) (hx : X.card = 4) (hy : Y.card = 4)
    (hl : (p.S X ∪ p.S Y).card ≤ D+3) (hi : I.card = 2)
    (hu : U ⊆ X) (hu' : U.card = 3) (hv : V ⊆ Y)
    (hb : p.Q U Iᶜ = p.Q V Iᶜ) {i j : Fin 4} (hij : i ≠ j) (he : I = {i,j}) :
    (p.S X ∪ p.S Y).card = D+3 ∧
      p.A X i ∪ p.A Y j ∪ p.Q U Iᶜ = p.S X ∪ p.S Y := by
  have hi' : i ∉ Iᶜ := by simp [he]
  have hj' : j ∉ Iᶜ := by simp [he]
  have hd : Disjoint (p.A X i) (p.A Y j) := p.cross h (by simpa)
  have hd' : Disjoint (p.A X i ∪ p.A Y j) (p.Q U Iᶜ) := by
    apply disjoint_union_left.mpr
    constructor
    · rw [hb]
      exact p.cross (h.mono_right hv) (disjoint_singleton_left.mpr hi')
    · exact p.cross (h.symm.mono_right hu) (disjoint_singleton_left.mpr hj')
  have hs : p.A X i ∪ p.A Y j ∪ p.Q U Iᶜ ⊆ p.S X ∪ p.S Y :=
    union_subset (union_subset_union p.qsub p.qsub)
      (p.qsub.trans ((p.mono hu).trans subset_union_left))
  have ht := p.pair_total I
  have hk := pair_compl hi
  have he' : (p.A X i ∪ p.A Y j ∪ p.Q U Iᶜ).card = D+3 := by
    rw [card_union_of_disjoint hd',card_union_of_disjoint hd,p.A_card hx,p.A_card hy,
      p.qcard (by omega)]
    rw [he,sum_pair hij] at ht
    rw [he]
    omega
  have hc := card_le_card hs
  exact ⟨by omega,eq_of_subset_of_card_le hs (by omega)⟩

private theorem force (h : Disjoint X Y) (hx : X.card = 4) (hy : Y.card = 4)
    (hl : (p.S X ∪ p.S Y).card ≤ D+3) (hi : I.card = 2)
    (hu : U ⊆ X) (hu' : U.card = 3) (hv : V ⊆ Y)
    (ha : p.Q U I = p.Q V I) (hb : p.Q U Iᶜ = p.Q V Iᶜ)
    (hz : z ∈ (p.S X ∪ p.S Y) \ (p.Q U I ∪ p.Q U Iᶜ)) :
    ∀ i, z ∈ p.A X i ∨ ∃ j, z ∈ p.A Y j ∧ (j ∈ I ↔ i ∈ I) := by
  have local_step {J : Finset (Fin 4)} (hJ : J.card = 2)
      (heq : p.Q U Jᶜ = p.Q V Jᶜ) (hz' : z ∉ p.Q U Jᶜ) (i : Fin 4) (hi' : i ∈ J) :
      z ∈ p.A X i ∨ ∃ j ∈ J, z ∈ p.A Y j := by
    obtain ⟨j,hij,he⟩ : ∃ j, i ≠ j ∧ J = {i,j} := by
      obtain ⟨a,b,hab,hJ'⟩ := card_eq_two.mp hJ
      simp [hJ'] at hi'
      rcases hi' with rfl | rfl
      · exact ⟨b,hab,hJ'⟩
      · exact ⟨a,hab.symm,hJ'.trans (pair_comm _ _)⟩
    have hm := (mem_sdiff.mp hz).1
    rw [← (p.block h hx hy hl hJ hu hu' hv heq hij he).2] at hm
    rcases mem_union.mp ((mem_union.mp hm).resolve_right hz') with hh | hh
    · exact Or.inl hh
    · exact Or.inr ⟨j,by simp [he],hh⟩
  intro i
  have hh := (mem_sdiff.mp hz).2
  by_cases he : i ∈ I
  · rcases local_step hi hb (fun hm => hh (mem_union_right _ hm)) i he with hi' | ⟨j,hj,hj'⟩
    · exact Or.inl hi'
    · exact Or.inr ⟨j,hj',iff_of_true hj he⟩
  · rcases local_step (pair_compl hi) (by simpa using ha)
      (by simpa using (show z ∉ p.Q U I from fun hm => hh (mem_union_left _ hm)))
      i (mem_compl.mpr he) with hi' | ⟨j,hj,hj'⟩
    · exact Or.inl hi'
    · exact Or.inr ⟨j,hj',iff_of_false (mem_compl.mp hj) he⟩

private theorem orientations (h : Disjoint X Y) (hi : I.card = 2)
    (hf : ∀ i, z ∈ p.A X i ∨ ∃ j, z ∈ p.A Y j ∧ (j ∈ I ↔ i ∈ I))
    (hg : ∀ i, z ∈ p.A Y i ∨ ∃ j, z ∈ p.A X j ∧ (j ∈ I ↔ i ∈ I)) :
    ((∀ i, z ∈ p.A X i) ∧ (∀ i, z ∉ p.A Y i)) ∨
      ((∀ i, z ∈ p.A Y i) ∧ (∀ i, z ∉ p.A X i)) := by
  have unique {i j} (h1 : z ∈ p.A X i) (h2 : z ∈ p.A Y j) : i = j := by
    by_contra hij
    exact disjoint_left.mp (p.cross h (show Disjoint ({i} : Finset (Fin 4)) {j}
      from by simpa)) h1 h2
  by_cases he : ∃ i, z ∈ p.A X i
  · obtain ⟨i,hi'⟩ := he
    have ne (j) : z ∉ p.A Y j := by
      intro hj'
      have e := unique hi' hj'
      obtain ⟨k,hk⟩ : ∃ k, ¬(j ∈ I ↔ k ∈ I) := by
        by_cases hj : j ∈ I
        · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < Iᶜ.card by rw [pair_compl hi]; decide)
          exact ⟨k,fun heq => mem_compl.mp hk (heq.mp hj)⟩
        · obtain ⟨k,hk⟩ := card_pos.mp (show 0 < I.card by omega)
          exact ⟨k,fun heq => hj (heq.mpr hk)⟩
      rcases hf k with h1 | ⟨l,h2,hl⟩
      · exact hk (by rw [unique h1 hj'])
      · exact hk (by rwa [← e,unique hi' h2])
    exact Or.inl ⟨fun i => (hf i).resolve_right fun ⟨j,hj,_⟩ => ne j hj,ne⟩
  · push Not at he
    exact Or.inr ⟨fun i => (hg i).resolve_right fun ⟨j,hj,_⟩ => he j hj,he⟩


private theorem rest (h : Disjoint X Y) (_hx : X.card = 4) (hy : Y.card = 4)
    (hi : I.card = 2) (hu : U ⊆ X) (hu' : U.card = 3)
    (hd : Disjoint (p.Q U I) (p.Q U Iᶜ))
    (hcover : ∀ a ∈ p.S Y, a ∈ p.Q U I ∨ a ∈ p.Q U Iᶜ ∨ a = z)
    (hl : ∀ i, z ∈ p.A X i) (hr : ∀ i, z ∉ p.A Y i) :
    p.Fixed Y I ∧ p.Fixed Y Iᶜ ∧ D+3 ≤ (p.S U).card := by
  have hk := pair_compl hi
  obtain ⟨i,hI⟩ := card_pos.mp (show 0 < I.card by omega)
  obtain ⟨j,hJ⟩ := card_pos.mp (show 0 < Iᶜ.card by omega)
  have hij : i ≠ j := fun he => mem_compl.mp hJ (he ▸ hI)
  have hyu := h.symm.mono_right hu
  have ha : p.A Y i ⊆ p.Q U I := by
    intro a hmem
    rcases hcover a (p.qsub hmem) with e | e | rfl
    · exact e
    · exact (disjoint_left.mp (p.cross hyu (show Disjoint {i} Iᶜ by simp [hI])) hmem e).elim
    · exact (hr i hmem).elim
  have hb : p.A Y j ⊆ p.Q U Iᶜ := by
    intro a hmem
    rcases hcover a (p.qsub hmem) with e | e | rfl
    · exact (disjoint_left.mp (p.cross hyu (disjoint_singleton_left.mpr
        (mem_compl.mp hJ))) hmem e).elim
    · exact e
    · exact (hr j hmem).elim
  have ha' : p.Q Y I ⊆ p.Q U I := by
    intro a hmem
    rcases hcover a (p.qsub hmem) with e | e | rfl
    · exact e
    · exact (disjoint_left.mp (p.cross hyu disjoint_compl_right) hmem e).elim
    · exact (disjoint_left.mp (p.cross h
        (disjoint_singleton_left.mpr (mem_compl.mp hJ))) (hl j) hmem).elim
  have hb' : p.Q Y Iᶜ ⊆ p.Q U Iᶜ := by
    intro a hmem
    rcases hcover a (p.qsub hmem) with e | e | rfl
    · exact (disjoint_left.mp (p.cross hyu disjoint_compl_left) hmem e).elim
    · exact e
    · exact (disjoint_left.mp (p.cross h (show Disjoint {i} Iᶜ by simp [hI])) (hl i) hmem).elim
  refine ⟨le_antisymm ((card_le_card ha').trans (p.qcard (by omega)).le)
    (p.qmin (by omega)),le_antisymm ((card_le_card hb').trans (p.qcard (by omega)).le)
    (p.qmin (by omega)),?_⟩
  let J : Finset (Fin 4) := {i,j}
  have hj' : J.card = 2 := by simp [J,hij]
  have hk' := pair_compl hj'
  have hsum := p.pair_total J
  have hs := card_le_card (show (p.A Y i ∪ p.A Y j) ∪ p.Q U Jᶜ ⊆ p.S U from
    union_subset (union_subset (ha.trans p.qsub) (hb.trans p.qsub)) p.qsub)
  have hd' : Disjoint (p.A Y i ∪ p.A Y j) (p.Q U Jᶜ) :=
    disjoint_union_left.mpr ⟨p.cross hyu (by simp [J]), p.cross hyu (by simp [J])⟩
  rw [card_union_of_disjoint hd',card_union_of_disjoint (hd.mono ha hb),p.A_card hy,
    p.A_card hy,p.qcard (by omega)] at hs
  have hsum' : (∑ k ∈ J, p.w k) = p.w i + p.w j := sum_pair hij
  omega

/-- Coincident face records force exactly one side to use the extra
color on every singleton. The other side has fixed columns. -/
theorem coincident44 (h : Disjoint X Y) (hx : X.card = 4) (hy : Y.card = 4)
    (hl : (p.S X ∪ p.S Y).card ≤ D+3) (hi : I.card = 2)
    (hu : U ⊆ X) (hu' : U.card = 3) (hv : V ⊆ Y) (hv' : V.card = 3)
    (ha : p.Q U I = p.Q V I) (hb : p.Q U Iᶜ = p.Q V Iᶜ) :
    Disjoint (p.Q U I) (p.Q U Iᶜ) ∧ (p.S X ∪ p.S Y).card = D+3 ∧
    (p.S U ∪ p.S V).card = D+3 ∧
      ∃ z ∈ (p.S X ∪ p.S Y) \ (p.Q U I ∪ p.Q U Iᶜ),
        p.Extra X Y I z ∨ p.Extra Y X I z := by
  have HD : Disjoint (p.Q U I) (p.Q U Iᶜ) := by
    rw [hb]
    exact p.cross (h.mono hu hv) disjoint_compl_right
  have he : (p.S X ∪ p.S Y).card = D+3 := by
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hi
    exact (p.block h hx hy hl hi hu hu' hv hb hij he).1
  have hsub : p.Q U I ∪ p.Q U Iᶜ ⊆ p.S X ∪ p.S Y :=
    ((union_subset p.qsub p.qsub).trans (p.mono hu)).trans subset_union_left
  have hc : (p.Q U I ∪ p.Q U Iᶜ).card = D+2 := by
    have := pair_compl hi
    rw [card_union_of_disjoint HD,p.qcard (by omega),p.qcard (by omega),p.pair_total]
  have hc' : ((p.S X ∪ p.S Y) \ (p.Q U I ∪ p.Q U Iᶜ)).card = 1 := by
    rw [card_sdiff_of_subset hsub,he,hc]
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp hc'
  have hm : z ∈ (p.S X ∪ p.S Y) \ (p.Q U I ∪ p.Q U Iᶜ) := by rw [hz]; simp
  have hm' : z ∈ (p.S Y ∪ p.S X) \ (p.Q V I ∪ p.Q V Iᶜ) := by
    rw [union_comm,← ha,← hb]; exact hm
  have hl' : (p.S Y ∪ p.S X).card ≤ D+3 := by rw [union_comm]; exact hl
  have hlim := (card_le_card (union_subset_union (p.mono hu) (p.mono hv))).trans hl
  have cover (a) (ha' : a ∈ p.S X ∪ p.S Y) : a ∈ p.Q U I ∨ a ∈ p.Q U Iᶜ ∨ a = z := by
    by_cases h' : a ∈ p.Q U I ∪ p.Q U Iᶜ
    · exact (mem_union.mp h').imp_right Or.inl
    · have heq := mem_sdiff.mpr ⟨ha',h'⟩
      rw [hz] at heq
      exact Or.inr (Or.inr (mem_singleton.mp heq))
  refine ⟨HD,he,?_⟩
  rcases p.orientations h hi (p.force h hx hy hl hi hu hu' hv ha hb hm)
    (p.force h.symm hy hx hl' hi hv hv' hu ha.symm hb.symm hm') with
    ⟨h1,h2⟩ | ⟨h1,h2⟩
  · obtain ⟨fa,fb,hs⟩ := p.rest h hx hy hi hu hu' HD
      (fun a h' => cover a (mem_union_right _ h')) h1 h2
    exact ⟨le_antisymm hlim (hs.trans (card_le_card subset_union_left)),z,hm,
      Or.inl ⟨h1,h2,fa,fb⟩⟩
  · rw [ha,hb] at HD
    obtain ⟨fa,fb,hs⟩ := p.rest h.symm hy hx hi hv hv' HD
      (fun a h' => by rw [← ha,← hb]; exact cover a (mem_union_left _ h')) h1 h2
    exact ⟨le_antisymm hlim (hs.trans (card_le_card subset_union_right)),z,hm,
      Or.inr ⟨h1,h2,fa,fb⟩⟩


end K5.Pattern4
