import K5.GainSelect

/-! Counting fresh traces by requiring a fixed set and a hit on a pair.
The prescriptions may overlap. -/

namespace K5.Gain

open Finset

variable {n : ℕ} {A B C E : Vertex n} {x : Fin n}

def room (x : Fin n) (A : Vertex n) := (univ.erase x) \ A.val

def ban (x : Fin n) (A : Vertex n) := (room x A).powersetCard 4

theorem room_card (ha : x ∉ A.val) : (room x A).card = n-6 := by
  unfold room
  rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ _,ha⟩),A.property]
  simp
  omega

theorem pair_count (ha : x ∉ A.val) (hb : x ∉ B.val) (h : 2 ≤ (A.val \ B.val).card) :
    2*(n-6).choose 4 ≤ (ban x A ∪ ban x B).card + (n-8).choose 4 := by
  have hu : A.val ∪ B.val ⊆ univ.erase x :=
    subset_erase.mpr ⟨subset_univ _,by simp [ha,hb]⟩
  have he : (room x A ∩ room x B).card = n-1-(A.val ∪ B.val).card := by
    unfold room
    rw [← sdiff_union_distrib,card_sdiff_of_subset hu]
    simp
  have hc := card_union_add_card_inter (ban x A) (ban x B)
  unfold ban at hc ⊢
  rw [← powersetCard_inter,card_powersetCard,card_powersetCard,card_powersetCard,
    he,room_card ha,room_card hb] at hc
  have hh := card_sdiff_add_card A.val B.val
  rw [B.property] at hh
  rw [two_mul,← hc]
  exact Nat.add_le_add_left (Nat.choose_le_choose _ (by omega)) _

private theorem hit {W I J : Finset (Fin n)} (hi : I ⊆ W) (hc : I.card ≤ 4)
    (hj : J ⊆ W) (hj' : J.card = 2) :
    (W.card - I.card).choose (4-I.card) ≤
      (((W.powersetCard 4).filter (fun Q => I ⊆ Q)).filter
        (fun Q => ¬Disjoint Q J)).card + (W.card-2-I.card).choose (4-I.card) := by
  let T := (W.powersetCard 4).filter fun Q => I ⊆ Q
  have he := card_filter_add_card_filter_not (s := T) (fun Q => ¬ Disjoint Q J)
  have ht : T.card = (W.card - I.card).choose (4-I.card) :=
    card_filter_powersetCard_subset I W 4 hi hc
  have hs : (T.filter fun Q => ¬ ¬ Disjoint Q J) ⊆
      ((W \ J).powersetCard 4).filter fun Q => I ⊆ Q := by
    intro Q hq
    obtain ⟨hq,hd⟩ := mem_filter.mp hq
    obtain ⟨hq,hI⟩ := mem_filter.mp hq
    obtain ⟨hw,hc⟩ := mem_powersetCard.mp hq
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_sdiff.mpr ⟨hw,not_not.mp hd⟩,hc⟩,hI⟩
  rw [← ht,← he]
  apply Nat.add_le_add_left
  apply (card_le_card hs).trans
  by_cases hi' : I ⊆ W \ J
  · rw [card_filter_powersetCard_subset _ _ _ hi' hc,card_sdiff_of_subset hj,hj']
  · have hh : (((W \ J).powersetCard 4).filter fun Q => I ⊆ Q) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro Q hq
      obtain ⟨hq,hs⟩ := mem_filter.mp hq
      exact hi' (hs.trans (mem_powersetCard.mp hq).1)
    rw [hh,card_empty]
    exact Nat.zero_le _

private theorem extend {S : Finset (Finset (Fin n))} {I J : Finset (Fin n)}
    (hx : x ∉ E.val) (hi : I ⊆ room x E) (hc : I.card ≤ 4)
    (hj : J ⊆ room x E) (hj' : J.card = 2)
    (h : ∀ Q ∈ S, I ⊆ Q → Disjoint Q J) :
    S.card + (n-6-I.card).choose (4-I.card) ≤
      (S ∪ ban x E).card + (n-8-I.card).choose (4-I.card) := by
  let T := ((ban x E).filter (fun Q => I ⊆ Q)).filter fun Q => ¬Disjoint Q J
  have ht := hit hi hc hj hj'
  rw [room_card hx,show n-6-2 = n-8 by omega] at ht
  have hd : Disjoint S T := by
    apply disjoint_left.mpr
    intro Q hQ hT
    obtain ⟨hQ',hd⟩ := mem_filter.mp hT
    exact hd (h Q hQ (mem_filter.mp hQ').2)
  have hsub : T ⊆ ban x E := (filter_subset _ _).trans (filter_subset _ _)
  have hl := card_le_card (union_subset_union (show S ⊆ S from Subset.rfl) hsub)
  rw [card_union_of_disjoint hd] at hl
  change _ ≤ T.card + _ at ht
  omega

private theorem witness (ha : x ∉ A.val) (hne : A ≠ E) :
    ∃ i ∈ room x E, i ∈ A.val := by
  have hs : ¬ A.val ⊆ E.val := fun h => hne
    (Subtype.ext (eq_of_subset_of_card_le h (by rw [A.property,E.property])))
  obtain ⟨i,hi,hj⟩ := not_subset.mp hs
  exact ⟨i,mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => ha (e ▸ hi),mem_univ _⟩,hj⟩,hi⟩

private theorem pair_in (ha : x ∉ A.val) (h : 2 ≤ (A.val \ E.val).card) :
    ∃ J ⊆ room x E, J.card = 2 ∧ J ⊆ A.val := by
  obtain ⟨J,hj,he⟩ := exists_subset_card_eq h
  have sub : J ⊆ A.val := hj.trans sdiff_subset
  exact ⟨J,fun i hi => mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨fun e => ha (e ▸ sub hi),mem_univ _⟩,(mem_sdiff.mp (hj hi)).2⟩,
    he,sub⟩

private theorem avoids {Q : Finset (Fin n)} (h : Q ∈ ban x A) : Disjoint Q A.val :=
  (subset_sdiff.mp (mem_powersetCard.mp h).1).2

private theorem left_three (ha : x ∉ A.val) (hb : x ∉ B.val) (he : x ∉ E.val)
    (h : 2 ≤ (A.val \ E.val).card) (hne : B ≠ E) :
    (ban x A ∪ ban x B).card + (n-7).choose 3 ≤
      (ban x A ∪ ban x B ∪ ban x E).card + (n-9).choose 3 := by
  obtain ⟨J,hj,ej,hja⟩ := pair_in ha h
  obtain ⟨i,hi,hib⟩ := witness hb hne
  have hh : ∀ Q ∈ ban x A ∪ ban x B, ({i} : Finset (Fin n)) ⊆ Q → Disjoint Q J := by
    intro Q hq hiq
    rcases mem_union.mp hq with hq|hq
    · exact (avoids hq).mono_right hja
    · exact False.elim (disjoint_left.mp (avoids hq) (singleton_subset_iff.mp hiq) hib)
  have := extend he (singleton_subset_iff.mpr hi) (by simp) hj ej hh
  rw [card_singleton,show n-6-1 = n-7 by omega,show n-8-1 = n-9 by omega] at this
  exact this

theorem three (ha : x ∉ A.val) (hb : x ∉ B.val) (he : x ∉ E.val) (h : useful A B E) :
    (ban x A ∪ ban x B).card + (n-7).choose 3 ≤
      (ban x A ∪ ban x B ∪ ban x E).card + (n-9).choose 3 := by
  rcases h.1 with hh|hh
  · exact left_three ha hb he hh h.2.2
  · rw [union_comm (ban x A) (ban x B)]
    exact left_three hb ha he hh h.2.1

private theorem left_four (hn : 8 ≤ n) (ha : x ∉ A.val) (hb : x ∉ B.val)
    (hc : x ∉ C.val) (he : x ∉ E.val) (h : 2 ≤ (A.val \ E.val).card)
    (hne : B ≠ E) (hne' : C ≠ E) :
    (ban x A ∪ ban x B ∪ ban x C).card + (n-8).choose 2 ≤
      (ban x A ∪ ban x B ∪ ban x C ∪ ban x E).card + (n-10).choose 2 := by
  obtain ⟨J,hj,ej,hja⟩ := pair_in ha h
  obtain ⟨i,hi,hib⟩ := witness hb hne
  obtain ⟨j,hj',hjc⟩ := witness hc hne'
  have hle : ({i,j} : Finset (Fin n)).card ≤ 2 := by
    have := card_insert_le i {j}
    rw [card_singleton] at this
    omega
  obtain ⟨I,hij,hs,ei⟩ := exists_subsuperset_card_eq
    (insert_subset hi (singleton_subset_iff.mpr hj')) hle (by rw [room_card he];omega)
  have hh : ∀ Q ∈ ban x A ∪ ban x B ∪ ban x C, I ⊆ Q → Disjoint Q J := by
    intro Q hq hiq
    have hiQ := hij.trans hiq
    rcases mem_union.mp hq with hq|hq
    · rcases mem_union.mp hq with hq|hq
      · exact (avoids hq).mono_right hja
      · exact False.elim (disjoint_left.mp (avoids hq) (hiQ (by simp)) hib)
    · exact False.elim (disjoint_left.mp (avoids hq) (hiQ (by simp)) hjc)
  have := extend he hs (by omega) hj ej hh
  rw [ei,show n-6-2 = n-8 by omega,show n-8-2 = n-10 by omega] at this
  exact this

theorem four (hn : 8 ≤ n) (ha : x ∉ A.val) (hb : x ∉ B.val) (hc : x ∉ C.val)
    (he : x ∉ E.val) (h : useful A B E) (hne : C ≠ E) :
    (ban x A ∪ ban x B ∪ ban x C).card + (n-8).choose 2 ≤
      (ban x A ∪ ban x B ∪ ban x C ∪ ban x E).card + (n-10).choose 2 := by
  rcases h.1 with hh|hh
  · exact left_four hn ha hb hc he hh h.2.2 hne
  · rw [union_comm (ban x A) (ban x B)]
    exact left_four hn hb ha hc he hh h.2.1 hne

end K5.Gain

