import K5.Levels

/-! ## The last label on a narrow four-by-four chain -/

namespace K5.Pattern4

open Finset
open scoped Classical

variable {m t D : ℕ} (p : Pattern4 m t D)
variable {X Y U V : Finset (Fin m)}

/-- A fixed side uses the spare color if a singleton escapes the two columns. -/
private def escape (X : Finset (Fin m)) : Prop :=
  X.card = 4 ∧ ∃ i, ¬ p.A X i ⊆ p.recSet X

private noncomputable def varying (X Y : Finset (Fin m)) : Label t :=
  if p.Fixed X I ∧ p.a X ≠ p.a Y then diff (p.a X) (p.a Y)
  else if p.Fixed X J ∧ p.b X ≠ p.b Y then diff (p.b X) (p.b Y)
  else if Disjoint (p.a Y) (p.b Y) then uni (p.recSet Y)
  else ⟨11,p.S X,p.recSet Y,true⟩

/-- The rule for the last positions, using the first varying side if one exists. -/
noncomputable def finalLabel (X Y : Finset (Fin m)) : Label t :=
  if ¬ p.flat X then p.varying X Y
  else if ¬ p.flat Y then (p.varying Y X).rev
  else if p.escape X ∨ (Y.card = 4 ∧ ¬ p.escape Y) then uni (p.recSet X)
  else (uni (p.recSet Y)).rev

private theorem col_eq {B : Finset (Fin 4)} (hb : B.card = 2)
    (hx : 3 ≤ X.card) (hu : X ⊆ U) (hf : p.Fixed U B) :
    p.Q X B = p.Q U B := by
  apply eq_of_subset_of_card_le (p.qmono hu)
  exact hf.le.trans (p.qmin (by omega))

private theorem pair_eq (hx : 3 ≤ X.card) (hu : X ⊆ U) (hf : p.flat U) :
    p.a X = p.a U ∧ p.b X = p.b U :=
  ⟨p.col_eq card_I hx hu hf.1,p.col_eq card_J hx hu hf.2⟩

private theorem rank4 (h : p.High X Y) (hx : ¬ p.flat X) : X.card = 4 := by
  by_contra he
  exact hx (p.flat_three (by have := h.2.1; have := h.2.2.1;omega))

private theorem vary_a (h : p.High X Y) (hv : ¬ p.Fixed X I) :
    p.Fixed Y J ∧ p.a X = (p.S X ∪ p.S Y) \ p.b Y ∧
      (p.a X ∪ p.b Y).card = D+3 := by
  obtain ⟨hf,hs,he⟩ := p.variable_fill h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.2 card_I hv
  refine ⟨hf,he,?_⟩
  unfold a b
  rw [card_union_of_disjoint (p.cross h.1 (show Disjoint I J from disjoint_compl_right))]
  change (p.Q X I).card + (p.Q Y Iᶜ).card = _
  have := p.pair_total I
  unfold Fixed at hf
  omega

private theorem vary_b (h : p.High X Y) (hv : ¬ p.Fixed X J) :
    p.Fixed Y I ∧ p.b X = (p.S X ∪ p.S Y) \ p.a Y ∧
      (p.b X ∪ p.a Y).card = D+3 := by
  obtain ⟨hf,hs,he⟩ := p.variable_fill h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.2 card_J hv
  rw [compl_J] at hf he
  refine ⟨hf,he,?_⟩
  unfold a b
  rw [card_union_of_disjoint (p.cross h.1 (show Disjoint J I from disjoint_compl_left))]

  have := p.pair_total I
  unfold Fixed at hf
  unfold J at hs ⊢
  omega

private theorem both (h : p.High X Y) (hx : ¬ p.flat X) (hy : ¬ p.flat Y) :
    (p.Fixed X I ∧ p.Fixed Y I ∧ p.a X ≠ p.a Y) ∨
    (p.Fixed X J ∧ p.Fixed Y J ∧ p.b X ≠ p.b Y) := by
  have ex := p.rank4 h hx
  have ey := p.rank4 h.swap hy
  by_cases ha : p.Fixed X I
  · have hbx : ¬ p.Fixed X J := fun h' => hx ⟨ha,h'⟩
    have hay := (p.vary_b h hbx).1
    have hby : ¬ p.Fixed Y J := fun h' => hy ⟨hay,h'⟩
    have he := p.variable44 h.1 ex ey h.2.2.2.2.2 card_J hbx hby
    rw [compl_J] at he
    exact Or.inl ⟨ha,hay,he⟩
  · have hby := (p.vary_a h ha).1
    have hay : ¬ p.Fixed Y I := fun h' => hy ⟨h',hby⟩
    have hbx := (p.vary_a h.swap hay).1
    exact Or.inr ⟨hbx,hby,p.variable44 h.1 ex ey h.2.2.2.2.2 card_I ha hay⟩

private theorem vary_rev (h : p.High X Y) (hx : ¬ p.flat X) (hy : ¬ p.flat Y) :
    p.varying Y X = (p.varying X Y).rev := by
  rcases p.both h hx hy with ⟨hx',hy',he⟩ | ⟨hx',hy',he⟩
  · simp only [varying,hx',hy',he,Ne.symm he,ne_eq,not_false_eq_true,
      and_self,↓reduceIte,diff_rev he]
  · have na : ¬p.Fixed X I := fun e => hx ⟨e,hx'⟩
    have nb : ¬p.Fixed Y I := fun e => hy ⟨e,hy'⟩
    simp only [varying,na,nb,hx',hy',he,Ne.symm he,ne_eq,not_false_eq_true,
      and_self,false_and,↓reduceIte,diff_rev he]

private theorem vary_left (hx : ¬ p.flat X) (Y : Finset (Fin m)) :
    p.finalLabel X Y = p.varying X Y := by simp [finalLabel,hx]

private theorem vary_right (h : p.High X Y) (hx : ¬ p.flat X) :
    p.finalLabel Y X = (p.varying X Y).rev := by
  by_cases hy : p.flat Y
  · simp [finalLabel,hx,hy]
  · rw [p.vary_left hy,p.vary_rev h hx hy]

private theorem vary_top (h : p.High X Y) (hx : ¬ p.flat X) (hv : Y ⊆ V)
    (ht : p.High X V) : p.varying X Y = p.varying X V := by
  have ha : p.Fixed X I → p.a Y = p.a V := by
    intro ha
    exact p.col_eq card_I h.2.2.2.1 hv ((p.vary_b ht (fun hb => hx ⟨ha,hb⟩)).1)
  have hb : p.Fixed X J → p.b Y = p.b V := by
    intro hb
    exact p.col_eq card_J h.2.2.2.1 hv ((p.vary_a ht (fun ha => hx ⟨ha,hb⟩)).1)
  by_cases hf : p.flat V
  · have he := p.pair_eq h.2.2.2.1 hv hf
    simp only [varying,recSet,he.1,he.2]
  · rcases p.both ht hx hf with ⟨haf,_,he⟩ | ⟨hbf,_,he⟩
    · simp [varying,haf,ha haf,he]
    · have na : ¬p.Fixed X I := fun e => hx ⟨e,hbf⟩
      simp [varying,na,hbf,hb hbf,he]

private theorem flat_anchor {z : Fin t} (h : p.High X Y)
    (hf : p.flat X) (hg : p.flat Y) (hs : p.same X Y)
    (he : X.card = 4 ∨ Y.card = 4)
    (hu : X ⊆ U) (hv : Y ⊆ V) (ht : p.High U V)
    (hU : U.card = 4) (hV : V.card = 4)
    (hd : Disjoint (p.a X) (p.b X))
    (hz : z ∈ (p.S U ∪ p.S V) \ p.recSet X) (hex : p.Extra U V I z) :
    p.finalLabel X Y = uni (p.recSet X) ∧
    p.finalLabel Y X = (uni (p.recSet X)).rev ∧
    p.finalLabel U V = uni (p.recSet X) ∧
    p.finalLabel V U = (uni (p.recSet X)).rev := by
  have hvf : p.flat V := hex.2.2
  have hs' := p.pair_eq h.2.2.2.1 hv hvf
  have ea := hs.1.trans hs'.1
  have eb := hs.2.trans hs'.2
  have er : p.recSet X = p.recSet V := by rw [recSet,recSet,ea,eb]
  have hnz := (mem_sdiff.mp hz).2
  have hzn : ¬ p.escape V := by
    rintro ⟨_,i,hi⟩
    apply hi
    intro c hc
    rw [← er]
    by_contra hno
    have hc' : c ∈ (p.S U ∪ p.S V) \ p.recSet X :=
      mem_sdiff.mpr ⟨mem_union_right _ (p.qsub hc),hno⟩

    have hsiz : (p.recSet X).card = D+2 := by
      rw [recSet,card_union_of_disjoint hd]
      change (p.Q X I).card + (p.Q X J).card = _
      rw [hf.1,hf.2]
      exact p.pair_total I
    have hsub : p.recSet X ⊆ p.S U ∪ p.S V :=
      (p.rec_sub X).trans ((p.mono hu).trans subset_union_left)
    have hsmall : ((p.S U ∪ p.S V) \ p.recSet X).card ≤ 1 := by
      rw [card_sdiff_of_subset hsub,hsiz]
      have := ht.2.2.2.2.2
      omega
    have heq := card_le_one.mp hsmall _ hc' _ hz
    exact hex.2.1 i (heq ▸ hc)
  have hny : ¬ p.escape Y := by
    intro he'
    have eq := eq_of_subset_of_card_le hv (by rw [hV,he'.1])
    exact hzn (eq ▸ he')
  have hxx : X.card = 4 → p.escape X := by
    intro hx
    have eq := eq_of_subset_of_card_le hu (by rw [hU,hx])
    exact ⟨hx,0,fun he' => hnz (he' (eq.symm ▸ hex.1 0))⟩
  have h1 : p.escape X ∨ (Y.card = 4 ∧ ¬ p.escape Y) :=
    he.elim (fun e => Or.inl (hxx e)) (fun e => Or.inr ⟨e,hny⟩)
  have h2 : ¬(p.escape Y ∨ (X.card = 4 ∧ ¬ p.escape X)) := by tauto
  have hxy : p.finalLabel X Y = uni (p.recSet X) := by simp only [finalLabel,hf,hg,h1,
    not_true_eq_false,↓reduceIte]
  have hyx : p.finalLabel Y X = (uni (p.recSet X)).rev := by
    simp only [finalLabel,hf,hg,h2,not_true_eq_false,↓reduceIte]
  refine ⟨hxy,hyx,?_⟩
  by_cases huf : p.flat U
  · have eq := p.pair_eq h.2.1 hu huf
    have er' : p.recSet X = p.recSet U := by rw [recSet,recSet,eq.1,eq.2]
    have hzu : p.escape U := ⟨hU,0,fun he' => hnz (er'.symm ▸ he' (hex.1 0))⟩
    rw [er']
    simp [finalLabel,huf,hvf,hzu,hzn]
  · rw [p.vary_left huf,p.vary_right ht huf]
    have ha : p.Fixed U I → p.a U = p.a V :=
      fun e => (p.col_eq card_I h.2.1 hu e).symm.trans ea
    have hb : p.Fixed U J → p.b U = p.b V :=
      fun e => (p.col_eq card_J h.2.1 hu e).symm.trans eb
    have he' : Disjoint (p.a V) (p.b V) := by rw [← ea,← eb]; exact hd
    have hna : ¬(p.Fixed U I ∧ p.a U ≠ p.a V) := fun e => e.2 (ha e.1)
    have hnb : ¬(p.Fixed U J ∧ p.b U ≠ p.b V) := fun e => e.2 (hb e.1)
    rw [er]
    simp only [varying,hna,hnb,he',↓reduceIte,and_self]

private theorem flat_spec (h : p.High X Y) (l : p.last X Y)
    (hf : p.flat X) (hg : p.flat Y)
    (hu : X ⊆ U) (hv : Y ⊆ V) (hd : Disjoint U V)
    (hU : U.card = 4) (hV : V.card = 4) (hl : (p.S U ∪ p.S V).card ≤ D+3) :
    Disjoint (p.a X) (p.b X) ∧
    p.finalLabel Y X = (p.finalLabel X Y).rev ∧
    p.finalLabel X Y = p.finalLabel U V ∧
    (p.finalLabel X Y = uni (p.recSet X) ∨ p.finalLabel X Y = (uni (p.recSet X)).rev) := by
  obtain ⟨hs,_,he⟩ := (l.resolve_left (not_not.mpr hf)).resolve_left (not_not.mpr hg)
  obtain ⟨X',hx,hx'⟩ := exists_subset_card_eq h.2.1
  obtain ⟨Y',hy,hy'⟩ := exists_subset_card_eq h.2.2.2.1
  have ex := p.pair_eq hx'.ge hx hf
  have ey := p.pair_eq hy'.ge hy hg
  obtain ⟨hdis,_,_,z,hz,e⟩ := p.coincident44 hd hU hV hl card_I (hx.trans hu) hx'
    (hy.trans hv) hy' (ex.1.trans (hs.1.trans ey.1.symm))
      (ex.2.trans (hs.2.trans ey.2.symm))
  change Disjoint (p.a X') (p.b X') at hdis
  change z ∈ (p.S U ∪ p.S V) \ (p.a X' ∪ p.b X') at hz
  rw [ex.1,ex.2] at hdis hz
  refine ⟨hdis,?_⟩
  have ht : p.High U V := ⟨hd,by omega,hU.le,by omega,hV.le,hl⟩
  rcases e with e|e
  · obtain ⟨ha,hb,hc,_⟩ := p.flat_anchor h hf hg hs he hu hv ht hU hV hdis hz e
    exact ⟨by rw [ha,hb],ha.trans hc.symm,Or.inl ha⟩
  · have eq : p.recSet X = p.recSet Y := by rw [recSet,recSet,hs.1,hs.2]
    rw [hs.1,hs.2] at hdis hz
    rw [union_comm] at hz
    obtain ⟨ha,hb,_,he'⟩ := p.flat_anchor h.swap hg hf ⟨hs.1.symm,hs.2.symm⟩ he.symm
      hv hu ht.swap hV hU hdis hz e
    exact ⟨by rw [ha,hb,Label.rev_rev],hb.trans he'.symm,Or.inr (by rw [eq,hb])⟩


theorem final_rev (h : p.High X Y) (l : p.last X Y) (ht : p.Top44 X Y) :
    p.finalLabel Y X = (p.finalLabel X Y).rev := by
  by_cases hx : p.flat X
  · by_cases hy : p.flat Y
    · obtain ⟨U,V,hu,hv,hd,hU,hV,hl⟩ := ht
      exact (p.flat_spec h l hx hy hu hv hd hU hV hl).2.1
    · rw [p.vary_left hy,p.vary_right h.swap hy,Label.rev_rev]
  · rw [p.vary_left hx,p.vary_right h hx]

theorem final_top (h : p.High X Y) (l : p.last X Y)
    (hu : X ⊆ U) (hv : Y ⊆ V) (hd : Disjoint U V)
    (hU : U.card = 4) (hV : V.card = 4) (hl : (p.S U ∪ p.S V).card ≤ D+3) :
    p.finalLabel X Y = p.finalLabel U V := by
  have ht : p.High U V := ⟨hd,by omega,hU.le,by omega,hV.le,hl⟩
  by_cases hx : p.flat X
  · by_cases hy : p.flat Y
    · exact (p.flat_spec h l hx hy hu hv hd hU hV hl).2.2.1
    · have e := eq_of_subset_of_card_le hv (by rw [hV,p.rank4 h.swap hy])
      subst V
      rw [p.vary_right h.swap hy,p.vary_right ht.swap hy,p.vary_top h.swap hy hu ht.swap]
  · have e := eq_of_subset_of_card_le hu (by rw [hU,p.rank4 h hx])
    subst U
    rw [p.vary_left hx,p.vary_left hx,p.vary_top h hx hv ht]

private theorem rec_disj_size (h : p.flat Y) (hd : Disjoint (p.a Y) (p.b Y)) :
    (p.recSet Y).card = D+2 := by
  rw [recSet,card_union_of_disjoint hd,a,b,h.1,h.2]
  exact p.pair_total I

private theorem dir_flat (h : p.High X Y) (hx : ¬ p.flat X)
    (ha : ¬(p.Fixed X I ∧ p.a X ≠ p.a Y))
    (hb : ¬(p.Fixed X J ∧ p.b X ≠ p.b Y)) :
    p.flat Y := by
  by_contra hy
  rcases p.both h hx hy with ⟨e,_,he⟩|⟨e,_,he⟩
  · exact ha ⟨e,he⟩
  · exact hb ⟨e,he⟩

private theorem dir_incl (h : p.High X Y)
    (ha : ¬(p.Fixed X I ∧ p.a X ≠ p.a Y))
    (hb : ¬(p.Fixed X J ∧ p.b X ≠ p.b Y)) (hd : Disjoint (p.a Y) (p.b Y)) :
    p.recSet Y ⊆ p.recSet X := by
  apply union_subset_union
  · by_cases e : p.Fixed X I
    · exact (show p.a X = p.a Y from by by_contra ne; exact ha ⟨e,ne⟩).ge
    · rw [(p.vary_a h e).2.1]
      exact fun c hc => mem_sdiff.mpr ⟨mem_union_right _ (p.qsub hc),disjoint_left.mp hd hc⟩
  · by_cases e : p.Fixed X J
    · exact (show p.b X = p.b Y from by by_contra ne; exact hb ⟨e,ne⟩).ge
    · rw [(p.vary_b h e).2.1]
      exact fun c hc => mem_sdiff.mpr ⟨mem_union_right _ (p.qsub hc),disjoint_left.mp hd.symm hc⟩

private theorem dir_sub (h : p.High X Y) :
    (p.varying X Y).left ⊆ p.S X ∧ (p.varying X Y).right ⊆ p.S Y := by
  unfold varying
  split
  · exact ⟨sdiff_subset.trans p.qsub,sdiff_subset.trans p.qsub⟩
  next ha =>
    split
    · exact ⟨sdiff_subset.trans p.qsub,sdiff_subset.trans p.qsub⟩
    next hb =>
      split
      next hd => exact ⟨(p.dir_incl h ha hb hd).trans (p.rec_sub X),empty_subset _⟩
      next => exact ⟨Subset.rfl,p.rec_sub _⟩

theorem final_sub (h : p.High X Y) (l : p.last X Y) (ht : p.Top44 X Y) :
    (p.finalLabel X Y).left ⊆ p.S X ∧ (p.finalLabel X Y).right ⊆ p.S Y := by
  by_cases hx : p.flat X
  · by_cases hy : p.flat Y
    · obtain ⟨U,V,hu,hv,hd,hU,hV,hl⟩ := ht
      have he := (p.flat_spec h l hx hy hu hv hd hU hV hl).2.2.2
      obtain ⟨hs,_,_⟩ := (l.resolve_left (not_not.mpr hx)).resolve_left (not_not.mpr hy)
      rcases he with he|he
      · rw [he]
        exact ⟨p.rec_sub _,empty_subset _⟩
      · rw [he,show p.recSet X = p.recSet Y by rw [recSet,recSet,hs.1,hs.2]]
        exact ⟨empty_subset _,p.rec_sub _⟩
    · rw [p.vary_right h.swap hy]
      exact (p.dir_sub h.swap).symm
  · rw [p.vary_left hx]
    exact p.dir_sub h

private theorem lift_right (h : p.High X Y) (hx : ¬ p.flat X) :
    D+3 ≤ (p.recSet X ∪ p.recSet Y).card := by
  by_cases ha : p.Fixed X I
  · have hb : ¬ p.Fixed X J := fun e => hx ⟨ha,e⟩
    rw [← (p.vary_b h hb).2.2]
    exact card_le_card (union_subset_union subset_union_right subset_union_left)
  · rw [← (p.vary_a h ha).2.2]
    exact card_le_card (union_subset_union subset_union_left subset_union_right)

private theorem complete_diff (s u v : Finset (Fin t)) (hs : u ⊆ s) :
    s ∪ v ⊆ s ∪ (diff u v).supp := by
  intro c hc
  rcases mem_union.mp hc with hc|hc
  · exact mem_union_left _ hc
  · by_cases h : c ∈ u
    · exact mem_union_left _ (hs h)
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hc,h⟩))

theorem final_card (h : p.High X Y) (_l : p.last X Y) (_ht : p.Top44 X Y)
    (hx : ¬ p.flat X) :
    D+3 ≤ (p.recSet X ∪ (p.finalLabel X Y).supp).card := by
  rw [p.vary_left hx]
  unfold varying
  split
  next ha =>
    have hb : ¬ p.Fixed X J := fun e => hx ⟨ha.1,e⟩
    rw [← (p.vary_b h hb).2.2]
    exact card_le_card ((union_subset_union subset_union_right Subset.rfl).trans
      (complete_diff (p.recSet X) (p.a X) (p.a Y) subset_union_left))
  next =>
    split
    next hb =>
      have ha : ¬ p.Fixed X I := fun e => hx ⟨e,hb.1⟩
      rw [← (p.vary_a h ha).2.2]
      exact card_le_card ((union_subset_union subset_union_left Subset.rfl).trans
        (complete_diff (p.recSet X) (p.b X) (p.b Y) subset_union_right))
    next =>
      split
      · simpa [uni,Label.supp] using p.lift_right h hx
      · exact (p.lift_right h hx).trans
          (card_le_card (union_subset_union Subset.rfl subset_union_right))


/-- Classification of the last label. In the one-sided positive case at
least one record is disjoint on every pair of three-element faces. -/
def FinalKind (X Y : Finset (Fin m)) (j : Label t) : Prop :=
  (j.kind = 11 ∧ D+3 ≤ j.supp.card) ∨
  (j = diff (p.a X) (p.a Y) ∧ p.Fixed X I ∧ p.Fixed Y I ∧ p.a X ≠ p.a Y) ∨
  (j = diff (p.b X) (p.b Y) ∧ p.Fixed X J ∧ p.Fixed Y J ∧ p.b X ≠ p.b Y) ∨
  (j.kind = 10 ∧ D+2 ≤ j.supp.card ∧
    ∀ U ⊆ X, ∀ V ⊆ Y, U.card = 3 → V.card = 3 →
      Disjoint (p.a U) (p.b U) ∨ Disjoint (p.a V) (p.b V))

private theorem disj_mono (hd : Disjoint (p.a X) (p.b X)) (hu : U ⊆ X) :
    Disjoint (p.a U) (p.b U) :=
  hd.mono (p.qmono hu) (p.qmono hu)

private theorem dir_kind (h : p.High X Y) (hx : ¬ p.flat X) :
    p.FinalKind X Y (p.varying X Y) := by
  unfold varying
  split
  next ha =>
    have hb : ¬ p.Fixed X J := fun e => hx ⟨ha.1,e⟩
    exact Or.inr (Or.inl ⟨rfl,ha.1,(p.vary_b h hb).1,ha.2⟩)
  next ha =>
    split
    next hb =>
      have na : ¬ p.Fixed X I := fun e => hx ⟨e,hb.1⟩
      exact Or.inr (Or.inr (Or.inl ⟨rfl,hb.1,(p.vary_a h na).1,hb.2⟩))
    next hb =>
      split
      next hd =>
        have hs := p.rec_disj_size (p.dir_flat h hx ha hb) hd
        exact Or.inr (Or.inr (Or.inr ⟨rfl,by simp [Label.supp,uni,hs],
          fun _ _ _ hv _ _ => Or.inr (p.disj_mono hd hv)⟩))
      next =>
        exact Or.inl ⟨rfl,(p.lift_right h hx).trans
          (card_le_card (union_subset_union (p.rec_sub _) Subset.rfl))⟩

private theorem kind_reverse {j : Label t} (h : p.FinalKind X Y j) :
    p.FinalKind Y X j.rev := by
  rcases h with ⟨hk,hc⟩|⟨he,hx,hy,ha⟩|⟨he,hx,hy,hb⟩|⟨hk,hc,hd⟩
  · exact Or.inl ⟨hk,by simpa using hc⟩
  · exact Or.inr (Or.inl ⟨by rw [he,diff_rev ha],hy,hx,ha.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [he,diff_rev hb],hy,hx,hb.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hk,by simpa using hc,
      fun U hu V hv hU hV => (hd V hv U hu hV hU).symm⟩))

theorem final_kind (h : p.High X Y) (l : p.last X Y) (ht : p.Top44 X Y) :
    p.FinalKind X Y (p.finalLabel X Y) := by
  by_cases hx : p.flat X
  · by_cases hy : p.flat Y
    · obtain ⟨U,V,hu,hv,hd,hU,hV,hl⟩ := ht
      obtain ⟨hdis,_,_,he⟩ := p.flat_spec h l hx hy hu hv hd hU hV hl
      have hs := p.rec_disj_size hx hdis
      refine Or.inr (Or.inr (Or.inr ⟨?_,?_,fun _ hu _ _ _ _ =>
        Or.inl (p.disj_mono hdis hu)⟩))
      · rcases he with he|he <;> rw [he] <;> rfl
      · rcases he with he|he <;> rw [he] <;> simp [uni,Label.supp,Label.rev,hs]
    · rw [p.vary_right h.swap hy]
      exact p.kind_reverse (p.dir_kind h.swap hy)
  · rw [p.vary_left hx]
    exact p.dir_kind h hx


end K5.Pattern4
