import K5.NumericCredit

/-!
## Three exceptional sets

Choose three distinct exceptions whose common intersection has size at most
three. Inclusion-exclusion counts all forbidden traces avoiding at least one
of them. This gives the four-point alternative without a classification of
the intersection patterns.
-/

namespace K5.Numeric

private def coeff (n k : ℕ) := n.descFactorial k / k.factorial

private def testThree (n u v w : ℕ) : Bool :=
  decide (n-5 ≤ coeff (n-6) 4 + 2 * coeff (n-7) 3 ∧
    coeff (n-6) 4 + 2 * coeff (n-7) 3 +
      coeff (n-1-u) 4 + coeff (n-1-v) 4 + coeff (n-1-w) 4 ≤
    3 * coeff (n-6) 4 + coeff (n-1-(u+v+w-12)) 4)

private def grid : Bool :=
  (List.range 11).all fun i => (List.range 5).all fun j =>
    (List.range 5).all fun l => (List.range 5).all fun m =>
      testThree (13+i) (6+j) (6+l) (6+m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem grid_ok : grid = true := by decide +kernel

private theorem three_prices {n u v w : ℕ}
    (hn : 13 ≤ n) (hn' : n ≤ 23)
    (hu : 6 ≤ u ∧ u ≤ 10) (hv : 6 ≤ v ∧ v ≤ 10) (hw : 6 ≤ w ∧ w ≤ 10) :
    n-5 ≤ R n ∧
    R n + (n-1-u).choose 4 + (n-1-v).choose 4 + (n-1-w).choose 4 ≤
    3 * (n-6).choose 4 + (n-1-(u+v+w-12)).choose 4 := by
  have h1 := List.all_eq_true.mp grid_ok (n-13) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (u-6) (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 (v-6) (List.mem_range.mpr (by omega))
  have h4 := List.all_eq_true.mp h3 (w-6) (List.mem_range.mpr (by omega))
  rw [show 13 + (n-13) = n by omega, show 6 + (u-6) = u by omega,
    show 6 + (v-6) = v by omega, show 6 + (w-6) = w by omega] at h4
  have eq : coeff = Nat.choose :=
    funext fun n => funext fun k => (Nat.choose_eq_descFactorial_div_factorial n k).symm
  unfold testThree at h4
  have h := of_decide_eq_true h4
  rw [eq] at h
  exact h

private theorem inclusion_three {α : Type} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
    A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) C
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [Finset.union_inter_distrib_right] at h2
  have h4 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  rw [h4] at h3
  omega

variable {n : ℕ}

private theorem union_size {A B : Vertex n} (h : A ≠ B) :
    6 ≤ (A.val ∪ B.val).card ∧ (A.val ∪ B.val).card ≤ 10 := by
  have h1 := Finset.card_union_add_card_inter A.val B.val
  have h2 := A.property
  have h3 := B.property
  have h4 : (A.val ∩ B.val).card < 5 := by
    by_contra! bad
    have e := Finset.eq_of_subset_of_card_le
      (show A.val ∩ B.val ⊆ A.val from Finset.inter_subset_left) (by omega)
    have f := Finset.eq_of_subset_of_card_le
      (show A.val ∩ B.val ⊆ B.val from Finset.inter_subset_right) (by omega)
    exact h (Subtype.ext (e.symm.trans f))
  omega

private theorem select_three (G : ColorFamily n) (hg : 2 < G.card)
    (hnone : ¬ ∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ G, I ⊆ A.val) :
    ∃ A ∈ G, ∃ B ∈ G, ∃ C ∈ G,
      A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ (A.val ∩ B.val ∩ C.val).card ≤ 3 := by
  obtain ⟨A,hA,B,hB,C,hC,hab,hac,hbc⟩ := Finset.two_lt_card.mp hg
  have h0 := Finset.card_union_add_card_inter A.val B.val
  have hu := union_size hab
  have h1 := A.property
  have h2 := B.property
  by_cases h : (A.val ∩ B.val).card = 4
  · have hx : ¬ ∀ D ∈ G, A.val ∩ B.val ⊆ D.val :=
      fun h' => hnone ⟨_,h,h'⟩
    push Not at hx
    obtain ⟨D,hD,hmiss⟩ := hx
    refine ⟨A,hA,B,hB,D,hD,hab,?_,?_,?_⟩
    · rintro rfl
      exact hmiss Finset.inter_subset_left
    · rintro rfl
      exact hmiss Finset.inter_subset_right
    · by_contra! hlarge
      have e := Finset.eq_of_subset_of_card_le
        (show A.val ∩ B.val ∩ D.val ⊆ A.val ∩ B.val from Finset.inter_subset_left) (by omega)
      exact hmiss (e ▸ (show A.val ∩ B.val ∩ D.val ⊆ D.val from Finset.inter_subset_right))
  · refine ⟨A,hA,B,hB,C,hC,hab,hac,hbc,?_⟩
    have := Finset.card_le_card
      (show A.val ∩ B.val ∩ C.val ⊆ A.val ∩ B.val from Finset.inter_subset_left)
    omega

private def outsideSet (x : Fin n) : Finset (Fin n) := Finset.univ.erase x

private def forbidden (x : Fin n) (A : Finset (Fin n)) :=
  ((outsideSet x) \ A).powersetCard 4

private theorem size_forbidden (x : Fin n) (A : Finset (Fin n)) (hx : x ∉ A) :
    (forbidden x A).card = (n-1-A.card).choose 4 := by
  have h : A ⊆ outsideSet x :=
    fun y hy => Finset.mem_erase.mpr ⟨fun e => hx (e ▸ hy),Finset.mem_univ _⟩
  rw [forbidden,Finset.card_powersetCard,Finset.card_sdiff_of_subset h]
  simp [outsideSet]

private theorem inter_forbidden (x : Fin n) (A B : Finset (Fin n)) :
    forbidden x A ∩ forbidden x B = forbidden x (A ∪ B) := by
  ext S
  simp only [forbidden, Finset.mem_inter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hA,h⟩,hB,_⟩
    refine ⟨?_,h⟩
    intro y hy
    obtain ⟨hu,ha⟩ := Finset.mem_sdiff.mp (hA hy)
    have hb := (Finset.mem_sdiff.mp (hB hy)).2
    exact Finset.mem_sdiff.mpr ⟨hu,by simp [ha,hb]⟩
  · rintro ⟨h,hc⟩
    refine ⟨⟨?_,hc⟩,?_,hc⟩
    · intro y hy
      obtain ⟨hu,hno⟩ := Finset.mem_sdiff.mp (h hy)
      exact Finset.mem_sdiff.mpr ⟨hu,fun ha => hno (Finset.mem_union_left B ha)⟩
    · intro y hy
      obtain ⟨hu,hno⟩ := Finset.mem_sdiff.mp (h hy)
      exact Finset.mem_sdiff.mpr ⟨hu,fun hb => hno (Finset.mem_union_right A hb)⟩

private theorem forbidden_lower {x : Fin n} {A B C : Vertex n}
    (hn : 13 ≤ n) (hn' : n ≤ 23) (ha : x ∉ A.val) (hb : x ∉ B.val) (hc : x ∉ C.val)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (ht : (A.val ∩ B.val ∩ C.val).card ≤ 3) :
    n-5 ≤ R n ∧
    R n ≤ (forbidden x A.val ∪ forbidden x B.val ∪ forbidden x C.val).card := by
  obtain ⟨hr,hbound⟩ := three_prices hn hn' (union_size hab) (union_size hac) (union_size hbc)
  refine ⟨hr,?_⟩
  have hw := inclusion_three A.val B.val C.val
  have hu := Finset.card_union_add_card_inter A.val B.val
  have hv := Finset.card_union_add_card_inter A.val C.val
  have hs := Finset.card_union_add_card_inter B.val C.val
  have h1 := A.property
  have h2 := B.property
  have h3 := C.property
  have hsize := Nat.choose_le_choose 4
    (show n-1-((A.val ∪ B.val).card+(A.val ∪ C.val).card+(B.val ∪ C.val).card-12)
      ≤ n-1-(A.val ∪ B.val ∪ C.val).card by omega)
  have h := inclusion_three (forbidden x A.val) (forbidden x B.val) (forbidden x C.val)
  simp only [inter_forbidden] at h
  rw [size_forbidden _ _ (by simp [ha,hb]),size_forbidden _ _ (by simp [ha,hc]),
      size_forbidden _ _ (by simp [hb,hc]),size_forbidden _ _ ha,size_forbidden _ _ hb,
      size_forbidden _ _ hc,size_forbidden _ _ (by simp [ha,hb,hc]),h1,h2,h3,
      show n-1-5 = n-6 by omega] at h
  omega

private theorem forbidden_upper (F : ColorFamily n) (hi : IsIntersecting F)
    {x : Fin n} {A B C : Vertex n} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (hxa : x ∉ A.val) (hxb : x ∉ B.val) (hxc : x ∉ C.val) :
    F.card + (forbidden x A.val ∪ forbidden x B.val ∪ forbidden x C.val).card ≤
      (n-1).choose 4 + (F.filter fun U => x ∉ U.val).card := by
  let inner := F.filter fun U => x ∈ U.val
  let trs := inner.image (fun U => U.val.erase x)
  have hinj : trs.card = inner.card := by
    apply Finset.card_image_iff.mpr
    intro U hU V hV he
    have hxU := (Finset.mem_filter.mp hU).2
    have hxV := (Finset.mem_filter.mp hV).2
    exact Subtype.ext ((Finset.insert_erase hxU).symm.trans
      ((congrArg (insert x) he).trans (Finset.insert_erase hxV)))
  have hgood : trs ⊆ (outsideSet x).powersetCard 4 := by
    intro S hS
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hS
    have hxU := (Finset.mem_filter.mp hU).2
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro y hy
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem hxU,U.property]
  have hbad (D : Vertex n) : forbidden x D.val ⊆ (outsideSet x).powersetCard 4 := by
    intro S hS
    obtain ⟨h,hc⟩ := Finset.mem_powersetCard.mp hS
    exact Finset.mem_powersetCard.mpr ⟨fun y hy => (Finset.mem_sdiff.mp (h hy)).1,hc⟩
  have hdisj {D : Vertex n} (hD : D ∈ F) (hxD : x ∉ D.val) :
      Disjoint trs (forbidden x D.val) := by
    apply Finset.disjoint_left.mpr
    intro S hS hbadS
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hU,hxU⟩ := Finset.mem_filter.mp hU
    have hsub := (Finset.mem_powersetCard.mp hbadS).1
    have hUD : KneserAdj U D := by
      apply Finset.disjoint_left.mpr
      intro i hi hD'
      have hix : i ≠ x := fun e => hxD (e ▸ hD')
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_erase.mpr ⟨hix,hi⟩))).2 hD'
    exact hxD ((hi hU hD hUD) ▸ hxU)
  have hunion := Finset.union_subset hgood (Finset.union_subset
    (Finset.union_subset (hbad A) (hbad B)) (hbad C))
  have he := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
        ⟨hdisj ha hxa,hdisj hb hxb⟩,hdisj hc hxc⟩),hinj,Finset.card_powersetCard,
    show (outsideSet x).card = n-1 by simp [outsideSet]] at he
  have hfold := Finset.card_filter_add_card_filter_not (s := F) (fun U : Vertex n => x ∈ U.val)
  unfold inner at he
  omega

/-- A cut admitting a small set of exceptions can be refined to an
ordinary charge of two, one common-core credit, or the specified loss. -/
theorem core_of_profile (plain : Profile) : CoreProfile := by
  intro n a hn hn' ha F hi
  have hz : 0 < loss n a := by
    subst a
    have ok : (List.range 11).all (fun i => decide (0 < loss (13+i) (13+i-5))) = true :=
      by decide +kernel
    have h := List.all_eq_true.mp ok (n-13) (List.mem_range.mpr (by omega))
    rw [show 13 + (n-13) = n by omega] at h
    exact of_decide_eq_true h
  rcases plain (by omega) (by omega) hz F hi with ⟨x,hx⟩ | hlarge
  · let G := F.filter fun A => x ∉ A.val
    by_cases ht : G.card ≤ 2
    · exact Or.inl ⟨x,ht⟩
    right
    by_cases hcr : ∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ G, I ⊆ A.val
    · obtain ⟨I,hI,h⟩ := hcr
      exact Or.inl ⟨x,I,hI,fun A hA hxA => h A (Finset.mem_filter.mpr ⟨hA,hxA⟩)⟩
    right
    obtain ⟨A,hA,B,hB,C,hC,hab,hac,hbc,ht'⟩ := select_three G (by omega) hcr
    obtain ⟨hA,hxA⟩ := Finset.mem_filter.mp hA
    obtain ⟨hB,hxB⟩ := Finset.mem_filter.mp hB
    obtain ⟨hC,hxC⟩ := Finset.mem_filter.mp hC
    obtain ⟨hl,hl'⟩ := forbidden_lower hn hn' hxA hxB hxC hab hac hbc ht'
    have hu := forbidden_upper F hi hA hB hC hxA hxB hxC
    omega
  · exact Or.inr (Or.inr ((Nat.add_le_add_left (min_le_left _ _) _).trans hlarge))

/-- Positive shortfall at base demand two, given the ordinary profile. -/
theorem lower_of_profile (plain : Profile) {n d : ℕ}
    (hn : 10 ≤ n) (hn' : n ≤ 31) (hd : d ≤ 8) :
    Credit.Bound 2 n (n-7+d) d 0 1 :=
  lower plain (core_of_profile plain) hn hn' hd


end K5.Numeric
