import K5.Core.Basic
import K5.HMShift

/-! An explicit loss for exceptions without a common four-set. -/

namespace K5

open Finset

namespace CorePrice

variable {n : ℕ} {x : Fin n} {A B C : Vertex n}

private def room (x : Fin n) (A : Vertex n) := (univ.erase x) \ A.val

private def ban (x : Fin n) (A : Vertex n) := (room x A).powersetCard 4

private theorem room_card (ha : x ∉ A.val) : (room x A).card = n-6 := by
  unfold room
  rw [card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ _,ha⟩),A.property]
  simp
  omega

private theorem pair_card (ha : x ∉ A.val) (hb : x ∉ B.val) :
    (ban x A ∪ ban x B).card + (n-1-(A.val ∪ B.val).card).choose 4 =
      (n-6).choose 4 + (n-6).choose 4 := by
  have hu : A.val ∪ B.val ⊆ univ.erase x :=
    subset_erase.mpr ⟨subset_univ _,by simp [ha,hb]⟩
  have he : room x A ∩ room x B = (univ.erase x) \ (A.val ∪ B.val) := by
    ext i
    simp only [room,mem_inter,mem_sdiff,mem_union]
    tauto
  have he' : (room x A ∩ room x B).card = n-1-(A.val ∪ B.val).card := by
    rw [he,card_sdiff_of_subset hu]
    simp
  have hc := card_union_add_card_inter (ban x A) (ban x B)
  unfold ban at hc ⊢
  rw [← powersetCard_inter,card_powersetCard,card_powersetCard,card_powersetCard,
    he',room_card ha,room_card hb] at hc
  exact hc

/-- Traces disjoint from C and containing a fixed set meeting both A and B
are new forbidden traces. -/
private theorem fresh {G : ColorFamily n} (ha : A ∈ G) (hb : B ∈ G) (hc : C ∈ G)
    (hx : x ∉ C.val) {I : Finset (Fin n)} (hm : I ⊆ room x C) (hi : I.card ≤ 4)
    (ia : ¬ Disjoint I A.val) (ib : ¬ Disjoint I B.val) :
    (ban x A ∪ ban x B).card + (n-6-I.card).choose (4-I.card) ≤
      (G.biUnion (ban x)).card := by
  let extra := (ban x C).filter fun Q => I ⊆ Q
  have he : extra.card = (n-6-I.card).choose (4-I.card) := by
    unfold extra ban
    rw [card_filter_powersetCard_subset _ _ _ hm hi,room_card hx]
  have hd : Disjoint (ban x A ∪ ban x B) extra := by
    apply disjoint_left.mpr
    intro Q hQ heQ
    have hIQ := (mem_filter.mp heQ).2
    rcases mem_union.mp hQ with hQ|hQ
    · exact ia (disjoint_left.mpr fun _ hi' =>
        (mem_sdiff.mp ((mem_powersetCard.mp hQ).1 (hIQ hi'))).2)
    · exact ib (disjoint_left.mpr fun _ hi' =>
        (mem_sdiff.mp ((mem_powersetCard.mp hQ).1 (hIQ hi'))).2)
  rw [← he,← card_union_of_disjoint hd]
  exact card_le_card (union_subset
    (union_subset (subset_biUnion_of_mem _ ha) (subset_biUnion_of_mem _ hb))
    ((filter_subset _ _).trans (subset_biUnion_of_mem _ hc)))

private theorem witness (hxa : x ∉ A.val) (hne : A ≠ C) :
    ∃ y ∈ room x C, y ∈ A.val := by
  have hs : ¬ A.val ⊆ C.val := fun h => hne
    (Subtype.ext (eq_of_subset_of_card_le h (by rw [A.property,C.property])))
  obtain ⟨i,hi,hic⟩ := not_subset.mp hs
  exact ⟨i,mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hxa (e ▸ hi),mem_univ _⟩,hic⟩,hi⟩

private theorem lower (hn : 8 ≤ n) (G : ColorFamily n) (hx : ∀ A ∈ G, x ∉ A.val)
    (hg : 3 ≤ G.card)
    (hno : ¬ ∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ G, I ⊆ A.val) :
    (n-6).choose 4 + 2*(n-7).choose 3 ≤ (G.biUnion (ban x)).card := by
  obtain ⟨A,ha,B,hb,C,hc,hab,hac,hbc⟩ := two_lt_card.mp hg
  have hit : (A.val ∩ B.val).card ≤ 4 := by
    by_contra! he
    have ea := eq_of_subset_of_card_le (show A.val ∩ B.val ⊆ A.val from inter_subset_left)
      (by rw [A.property];omega)
    have eb := eq_of_subset_of_card_le (show A.val ∩ B.val ⊆ B.val from inter_subset_right)
      (by rw [B.property];omega)
    exact hab (Subtype.ext (ea.symm.trans eb))
  have hu := card_union_add_card_inter A.val B.val
  rw [A.property,B.property] at hu
  have hp := pair_card (hx A ha) (hx B hb)
  have c := Nat.choose_succ_succ (n-7) 3
  have d := Nat.choose_succ_succ (n-8) 3
  have e := Nat.choose_succ_succ (n-8) 2
  rw [show (n-7).succ = n-6 by omega,show Nat.succ 3 = 4 by rfl] at c
  rw [show (n-8).succ = n-7 by omega,show Nat.succ 3 = 4 by rfl] at d
  rw [show (n-8).succ = n-7 by omega,show Nat.succ 2 = 3 by rfl] at e
  by_cases he : (A.val ∩ B.val).card = 4
  · have hn' : ¬∀ D ∈ G, A.val ∩ B.val ⊆ D.val := fun he' => hno ⟨_,he,he'⟩
    push Not at hn'
    obtain ⟨D,hd,hy⟩ := hn'
    obtain ⟨y,hy,hyd⟩ := not_subset.mp hy
    obtain ⟨hya,hyb⟩ := mem_inter.mp hy
    have hm : ({y} : Finset (Fin n)) ⊆ room x D := singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hx A ha (h ▸ hya),mem_univ _⟩,hyd⟩)
    have hf := fresh ha hb hd (hx D hd) hm (by simp) (by simpa using hya) (by simpa using hyb)
    rw [card_singleton,show n-6-1 = n-7 by omega,show 4-1=3 by rfl] at hf
    rw [show n-1-(A.val ∪ B.val).card = n-7 by omega] at hp
    omega
  · have h' := Nat.choose_le_choose 4 (show n-1-(A.val ∪ B.val).card ≤ n-8 by omega)
    obtain ⟨y,hy,hya⟩ := witness (hx A ha) hac
    obtain ⟨z,hz,hzb⟩ := witness (hx B hb) hbc
    have hm : ({y,z} : Finset (Fin n)) ⊆ room x C := insert_subset hy (singleton_subset_iff.mpr hz)
    have hle : ({y,z} : Finset (Fin n)).card ≤ 4 := by
      have := card_insert_le y ({z} : Finset (Fin n))
      rw [card_singleton] at this
      omega
    have hf := fresh ha hb hc (hx C hc) hm hle
      (fun hd => disjoint_left.mp hd (mem_insert_self _ _) hya)
      (fun hd => disjoint_left.mp hd (by simp) hzb)
    by_cases eq : y = z
    · subst z
      rw [insert_eq_of_mem (mem_singleton_self y),card_singleton,
        show n-6-1 = n-7 by omega,show 4-1=3 by rfl] at hf
      omega
    · rw [card_pair eq,show n-6-2 = n-8 by omega,show 4-2=2 by rfl] at hf
      omega

private theorem upper (F : ColorFamily n) (hi : IsIntersecting F) (x : Fin n) :
    F.card + ((F.filter fun A => x ∉ A.val).biUnion (ban x)).card ≤
      (n-1).choose 4 + (F.filter fun A => x ∉ A.val).card := by
  let G := F.filter fun A => x ∉ A.val
  let S := F.filter fun A => x ∈ A.val
  let H := S.image Subtype.val
  have hs : H ⊆ univ.powersetCard (4+1) := by
    intro A ha
    obtain ⟨B,_,rfl⟩ := mem_image.mp ha
    exact mem_powersetCard.mpr ⟨subset_univ _,B.property⟩
  have hh : ∀ A ∈ H, x ∈ A := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hb).2
  have hd : Disjoint (HM.traces H x) (G.biUnion (ban x)) := by
    apply (disjoint_biUnion_right _ _ _).mpr
    intro A ha
    obtain ⟨ha,hxa⟩ := mem_filter.mp ha
    apply disjoint_left.mpr
    intro Q hQ he
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hQ
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ht
    obtain ⟨hb,hxb⟩ := mem_filter.mp hb
    have hdis : Disjoint B.val A.val := by
      apply disjoint_left.mpr
      intro i hib hia
      have hix : i ≠ x := fun e => hxa (e ▸ hia)
      exact (mem_sdiff.mp ((mem_powersetCard.mp he).1 (mem_erase.mpr ⟨hix,hib⟩))).2 hia
    exact hxa ((hi hb ha hdis) ▸ hxb)
  have hw : G.biUnion (ban x) ⊆ (univ.erase x).powersetCard 4 :=
    biUnion_subset.mpr fun _ _ => powersetCard_mono sdiff_subset
  have bound := card_le_card (union_subset (HM.traces_sub hs hh) hw)
  have he : H.card = S.card := card_image_of_injective _ Subtype.val_injective
  rw [card_union_of_disjoint hd,HM.traces_card hh,he,card_powersetCard,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at bound
  have hc : S.card + G.card = F.card := card_filter_add_card_filter_not _
  change F.card + (G.biUnion (ban x)).card ≤ (n-1).choose 4 + G.card
  omega

end CorePrice

/-- Three or more exceptions either contain a common four-set or force
the full three-exception loss in the star through the chosen point. -/
theorem core_price_general {n : ℕ} (hn : 8 ≤ n) (F : ColorFamily n) (hi : IsIntersecting F)
    (x : Fin n) (h3 : 3 ≤ (F.filter fun A => x ∉ A.val).card) :
    (∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val) ∨
    F.card + (n-6).choose 4 + 2 * (n-7).choose 3 ≤
      (n-1).choose 4 + (F.filter fun A => x ∉ A.val).card := by
  by_cases hc : ∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val
  · exact Or.inl hc
  right
  have h := CorePrice.lower (x := x) hn (F.filter fun A => x ∉ A.val)
    (fun _ ha => (mem_filter.mp ha).2) h3 (by
      rintro ⟨I,hi',hs⟩
      exact hc ⟨I,hi',fun A ha hx => hs A (mem_filter.mpr ⟨ha,hx⟩)⟩)
  have := CorePrice.upper F hi x
  omega

theorem core_price {n : ℕ} (hn : 14 ≤ n) (_hu : n ≤ 20) (F : ColorFamily n)
    (hi : IsIntersecting F) (x : Fin n) (ha : (F.filter fun A => x ∉ A.val).card ≤ n-4)
    (h3 : 3 ≤ (F.filter fun A => x ∉ A.val).card) :
    (∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val) ∨
    F.card + (n-6).choose 4 + 2 * (n-7).choose 3 ≤ (n-1).choose 4 + (n-4) :=
  (core_price_general (by omega) F hi x h3).imp_right
    (fun h => h.trans (Nat.add_le_add_left ha _))

/-- Without a lower bound on the number of exceptions, a pair that meets
in at most three points already forces the two-exception loss. -/
theorem core_price_pair {n : ℕ} (hn : 8 ≤ n) (F : ColorFamily n) (hi : IsIntersecting F)
    (x : Fin n) :
    (∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val) ∨
    F.card + (n-6).choose 4 + (n-7).choose 3 + (n-8).choose 3 ≤
      (n-1).choose 4 + (F.filter fun A => x ∉ A.val).card := by
  let G := F.filter fun A => x ∉ A.val
  by_cases hg : 3 ≤ G.card
  · rcases core_price_general hn F hi x hg with h|h
    · exact Or.inl h
    · right
      have := Nat.choose_le_choose 3 (show n-8 ≤ n-7 by omega)
      omega
  by_cases hc : ∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val
  · exact Or.inl hc
  right
  have miss (I : Finset (Fin n)) (h : I.card = 4) : ∃ A ∈ G, ¬ I ⊆ A.val := by
    by_contra! bad
    exact hc ⟨I,h,fun A ha hx => bad A (mem_filter.mpr ⟨ha,hx⟩)⟩
  obtain ⟨I,_,ei⟩ := exists_subset_card_eq
    (show 4 ≤ (univ : Finset (Fin n)).card by simp;omega)
  obtain ⟨A,ha,_⟩ := miss I ei
  obtain ⟨J,hj,ej⟩ := exists_subset_card_eq (show 4 ≤ A.val.card by rw [A.property];decide)
  obtain ⟨B,hb,hm⟩ := miss J ej
  have hab : A ≠ B := fun he => hm (he ▸ hj)
  have eg : ({A,B} : ColorFamily n) = G := eq_of_subset_of_card_le
    (insert_subset ha (singleton_subset_iff.mpr hb)) (by rw [card_pair hab];omega)
  have hsmall : (A.val ∩ B.val).card < 4 := by
    by_contra! he
    obtain ⟨L,hl,el⟩ := exists_subset_card_eq he
    obtain ⟨C,hc',hcl⟩ := miss L el
    rw [← eg,mem_insert,mem_singleton] at hc'
    rcases hc' with rfl|rfl
    · exact hcl (hl.trans inter_subset_left)
    · exact hcl (hl.trans inter_subset_right)
  have hp := CorePrice.pair_card (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hu := card_union_add_card_inter A.val B.val
  rw [A.property,B.property] at hu
  have h' := Nat.choose_le_choose 4 (show n-1-(A.val ∪ B.val).card ≤ n-8 by omega)
  have hf := card_le_card (union_subset
    (subset_biUnion_of_mem (CorePrice.ban x) ha) (subset_biUnion_of_mem (CorePrice.ban x) hb))
  have h := CorePrice.upper F hi x
  have c := Nat.choose_succ_succ (n-7) 3
  have d := Nat.choose_succ_succ (n-8) 3
  rw [show (n-7).succ = n-6 by omega,show Nat.succ 3 = 4 by rfl] at c
  rw [show (n-8).succ = n-7 by omega,show Nat.succ 3 = 4 by rfl] at d
  unfold G at hf
  omega

end K5

