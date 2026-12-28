import K5.HMCross

/-! One-coordinate compression. A shift either removes a member of the
link, or converts a family without a center into a subfamily of a star.
In the second case the two single-coordinate sections are nonempty and
cross-intersecting. -/

namespace K5.HM

open Finset

variable {α : Type*} [DecidableEq α] {U : Finset α} {r : ℕ}
  {F G : Finset (Finset α)} {i j : α} {A B : Finset α}

def Uncentered (U : Finset α) (F : Finset (Finset α)) : Prop :=
  ∀ x ∈ U, ∃ A ∈ F, x ∉ A

theorem tw_replace (hi : i ∉ A) (hj : j ∈ A) : tw i j A = insert i (A.erase j) := by
  have hij : i ≠ j := fun e => hi (e.symm ▸ hj)
  ext x
  rw [mem_tw,mem_insert,mem_erase]
  by_cases hxi : x = i
  · simp [hxi,hj]
  by_cases hxj : x = j
  · simp [hxj,hij.symm,hi]
  rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  simp [hxi,hxj]

def link (F : Finset (Finset α)) (j : α) := F.filter fun A => j ∈ A

def mov (i j : α) (F : Finset (Finset α)) :=
  F.filter fun A => i ∉ A ∧ j ∈ A ∧ tw i j A ∉ F

def push (i j : α) (F : Finset (Finset α)) :=
  (F \ mov i j F) ∪ (mov i j F).image (tw i j)

theorem push_card : (push i j F).card = F.card := by
  have hd : Disjoint (F \ mov i j F) ((mov i j F).image (tw i j)) := by
    refine disjoint_left.mpr ?_
    intro X hx h
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp ha).2.2.2 (mem_sdiff.mp hx).1
  have hinj : Function.Injective (tw i j) :=
    Function.LeftInverse.injective (show Function.LeftInverse (tw i j) (tw i j)
      from fun X => tw_involutive X)
  rw [push, card_union_of_disjoint hd,card_image_of_injective _ hinj,
    card_sdiff_add_card_eq_card (show mov i j F ⊆ F from filter_subset _ _)]

theorem push_sub (hf : F ⊆ U.powersetCard r) (hi : i ∈ U) (hj : j ∈ U) :
    push i j F ⊆ U.powersetCard r := by
  intro X hx
  rcases mem_union.mp hx with h | h
  · exact hf (mem_sdiff.mp h).1
  obtain ⟨A,ha,rfl⟩ := mem_image.mp h
  exact tw_sub hi hj (hf (mem_filter.mp ha).1)

theorem push_dec (h : (mov i j F).Nonempty) : (link (push i j F) j).card < (link F j).card := by
  have hs : link (push i j F) j ⊆ F \ mov i j F := by
    intro X hx
    obtain ⟨hX,hjX⟩ := mem_filter.mp hx
    rcases mem_union.mp hX with hX | hX
    · exact hX
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hX
    rw [mem_tw,Equiv.swap_apply_right] at hjX
    exact ((mem_filter.mp ha).2.1 hjX).elim
  refine card_lt_card ⟨fun X hx => mem_filter.mpr ⟨(mem_sdiff.mp (hs hx)).1,
    (mem_filter.mp hx).2⟩,?_⟩
  obtain ⟨X,hx⟩ := h
  have hX := mem_filter.mp hx
  intro hh
  exact (mem_sdiff.mp (hs (hh (mem_filter.mpr ⟨hX.1,hX.2.2.1⟩)))).2 hx

theorem push_cross (hc : Cross F F) : Cross (push i j F) (push i j F) := by
  have old_new : ∀ X ∈ F \ mov i j F, ∀ Y ∈ mov i j F, ¬ Disjoint X (tw i j Y) := by
    intro X hx Y hy hd
    obtain ⟨hxF,hxm⟩ := mem_sdiff.mp hx
    obtain ⟨hyF,hiY,hjY,_⟩ := mem_filter.mp hy
    rw [tw_replace hiY hjY,disjoint_insert_right] at hd
    have hjX : j ∈ X := by
      by_contra hj
      exact hc X hxF Y hyF (by
        rw [← insert_erase hjY]
        exact disjoint_insert_right.mpr ⟨hj,hd.2⟩)
    have htw : tw i j X ∈ F := by
      by_contra hn
      exact hxm (mem_filter.mpr ⟨hxF,hd.1,hjX,hn⟩)
    apply hc (tw i j X) htw Y hyF
    rw [tw_replace hd.1 hjX]
    refine disjoint_insert_left.mpr ⟨hiY,?_⟩
    refine disjoint_left.mpr fun x hxx hxy => ?_
    obtain ⟨hne,hxx'⟩ := mem_erase.mp hxx
    exact disjoint_left.mp hd.2 hxx' (mem_erase.mpr ⟨hne,hxy⟩)
  intro X hx Y hy hd
  rcases mem_union.mp hx with xx | xx
  · rcases mem_union.mp hy with yy | yy
    · exact hc X (mem_sdiff.mp xx).1 Y (mem_sdiff.mp yy).1 hd
    obtain ⟨B,hb,rfl⟩ := mem_image.mp yy
    exact old_new X xx B hb hd
  obtain ⟨A,ha,rfl⟩ := mem_image.mp xx
  rcases mem_union.mp hy with yy | yy
  · exact old_new Y yy A ha hd.symm
  obtain ⟨B,hb,rfl⟩ := mem_image.mp yy
  exact hc A (mem_filter.mp ha).1 B (mem_filter.mp hb).1 ((disjoint_map _).mp hd)

theorem push_center (h : Uncentered U F) (h' : ¬ Uncentered U (push i j F)) :
    ∀ A ∈ F, i ∈ A ∨ j ∈ A := by
  unfold Uncentered at h'
  push Not at h'
  obtain ⟨x,hxu,hx⟩ := h'
  obtain ⟨X,hX,hxX⟩ := h x hxu
  have xeq : x = i := by
    by_cases hm : X ∈ mov i j F
    · have ht := hx (tw i j X) (mem_union_right _ (mem_image_of_mem _ hm))
      obtain ⟨_,hiX,hjX,_⟩ := mem_filter.mp hm
      rw [tw_replace hiX hjX] at ht
      exact (mem_insert.mp ht).resolve_right (fun he => hxX (mem_of_mem_erase he))
    · exact (hxX (hx X (mem_union_left _ (mem_sdiff.mpr ⟨hX,hm⟩)))).elim
  subst x
  intro A ha
  by_cases hm : A ∈ mov i j F
  · exact Or.inr (mem_filter.mp hm).2.2.1
  exact Or.inl (hx A (mem_union_left _ (mem_sdiff.mpr ⟨ha,hm⟩)))

def traces (F : Finset (Finset α)) (i : α) := F.image (fun A => A.erase i)

theorem traces_card (h : ∀ A ∈ F, i ∈ A) : (traces F i).card = F.card := by
  apply card_image_of_injOn
  intro A ha B hb eq
  change A.erase i = B.erase i at eq
  rw [← insert_erase (h A ha),← insert_erase (h B hb),eq]

theorem traces_sub (hf : F ⊆ U.powersetCard (r+1)) (h : ∀ A ∈ F, i ∈ A) :
    traces F i ⊆ (U.erase i).powersetCard r := by
  intro X hx
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hf ha)
  exact mem_powersetCard.mpr ⟨erase_subset_erase _ hs, by rw [card_erase_of_mem (h A ha),hc];omega⟩

theorem omit_sub (hf : F ⊆ U.powersetCard r) (h : ∀ A ∈ F, i ∉ A) :
    F ⊆ (U.erase i).powersetCard r := by
  intro A ha
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp (hf ha)
  exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr
    ⟨fun e => h A ha (e ▸ hx), hs hx⟩,hc⟩

theorem collapse (hn : 2*(r+1) < U.card) (hr : 1 ≤ r)
    (hf : F ⊆ U.powersetCard (r+1)) (hc : Cross F F) (hg : Uncentered U F)
    (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (hcover : ∀ A ∈ F, i ∈ A ∨ j ∈ A) :
    F.card + (U.card - (r+1) - 1).choose r ≤ (U.card-1).choose r + 1 := by
  let V := (U.erase i).erase j
  have hV : V.card = U.card - 2 := by
    unfold V
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hj⟩ : j ∈ U.erase i),card_erase_of_mem hi]
    omega
  let S := F.filter fun A => j ∉ A
  let T := F.filter fun A => i ∉ A
  let C := (link F i).filter fun A => j ∈ A
  have hs : ∀ A ∈ S, i ∈ A := fun A ha =>
    (hcover A (mem_filter.mp ha).1).resolve_right (mem_filter.mp ha).2
  have ht : ∀ A ∈ T, j ∈ A := fun A ha =>
    (hcover A (mem_filter.mp ha).1).resolve_left (mem_filter.mp ha).2
  have hST : Pair V r (traces S i) (traces T j) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · unfold V
      rw [erase_right_comm]
      exact traces_sub (omit_sub (Subset.trans (filter_subset _ _) hf)
        (fun A ha => (mem_filter.mp ha).2)) hs
    · exact traces_sub (omit_sub (Subset.trans (filter_subset _ _) hf)
        (fun A ha => (mem_filter.mp ha).2)) ht
    · obtain ⟨A,ha,hja⟩ := hg j hj
      exact ⟨A.erase i,mem_image_of_mem _ (show A ∈ S from mem_filter.mpr ⟨ha,hja⟩)⟩
    · obtain ⟨A,ha,hia⟩ := hg i hi
      exact ⟨A.erase j,mem_image_of_mem _ (show A ∈ T from mem_filter.mpr ⟨ha,hia⟩)⟩
    · intro A ha B hb hd
      obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨hXF,hjX⟩ := mem_filter.mp hx
      obtain ⟨hYF,hiY⟩ := mem_filter.mp hy
      apply hc X hXF Y hYF
      rw [← insert_erase (hs X hx), ← insert_erase (ht Y hy)]
      exact disjoint_insert_left.mpr ⟨by simp [hne,hiY],
        disjoint_insert_right.mpr ⟨fun h => hjX (mem_of_mem_erase h),hd⟩⟩
  have hc1 : ∀ A ∈ C, i ∈ A := fun A ha => (mem_filter.mp (mem_filter.mp ha).1).2
  have hc2 : ∀ A ∈ traces C i, j ∈ A := by
    intro A ha
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    exact mem_erase.mpr ⟨hne.symm,(mem_filter.mp hx).2⟩
  have hC : C.card ≤ V.card.choose (r-1) := by
    have hsub : traces C i ⊆ (U.erase i).powersetCard (r-1+1) := by
      rw [show r-1+1 = r by omega]
      exact traces_sub (Subset.trans (filter_subset _ _) (Subset.trans (filter_subset _ _) hf)) hc1
    have hu := card_le_card (traces_sub hsub hc2)
    rw [traces_card hc2,traces_card hc1,card_powersetCard] at hu
    exact hu
  have hsep : (link F i).filter (fun A => j ∉ A) = S := by
    ext A
    exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,hs A h⟩,(mem_filter.mp h).2⟩⟩
  have hf1 : (link F i).card + T.card = F.card := card_filter_add_card_filter_not _
  have hf2 : C.card + S.card = (link F i).card := by
    rw [← hsep]
    exact card_filter_add_card_filter_not _
  have bound := cross_bound (by omega) hST
  rw [traces_card hs,traces_card ht,show V.card-r = U.card - (r+1) -1 by omega] at bound
  have pascal : (U.card-1).choose r = V.card.choose (r-1) + V.card.choose r := by
    conv_lhs => rw [show U.card-1 = V.card+1 by omega,← Nat.sub_add_cancel hr]
    rw [Nat.choose_succ_succ, show (r-1).succ = r by omega]
  omega

end K5.HM
