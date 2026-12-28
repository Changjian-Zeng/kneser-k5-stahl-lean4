import K5.Deep
import K5.HMShift
import K5.Prices
import K5.Weighted.Restriction

/-! Large diversity under restriction. If the restricted family has low
diversity, two distinct four-sets forced by lost members exclude large
parts of the surviving star. -/

namespace K5

open Finset

namespace DeepRestriction

variable {n : ℕ} {G : ColorFamily n} {U : Finset (Fin n)} {x : Fin n}

/-- If diversity survives, relabel the points and apply the diversity bound. -/
private theorem retained (hi : IsIntersecting G) (hu : U.card ≤ 60) (hv : 13 ≤ U.card)
    (hg : ∀ x ∈ U, U.card - 4 <
      ((G.filter fun A => A.val ⊆ U).filter fun A => x ∉ A.val).card) :
    (G.filter fun A => A.val ⊆ U).card ≤ F U.card := by
  let e := (U.orderEmbOfFin rfl).toEmbedding
  let R : ColorFamily U.card := univ.filter fun A => liftVertex e A ∈ G
  have hm : univ.map e = U := map_orderEmbOfFin_univ U rfl
  have he : R.map (liftVertex e) = G.filter fun A => A.val ⊆ U := by
    ext A
    constructor
    · intro ha
      obtain ⟨B,hb,rfl⟩ := mem_map.mp ha
      refine mem_filter.mpr ⟨(mem_filter.mp hb).2,?_⟩
      change B.val.map e ⊆ U
      exact (map_subset_map.mpr (subset_univ B.val)).trans hm.le
    · intro ha
      obtain ⟨ha,hs⟩ := mem_filter.mp ha
      have hm' : A.val ∈ (univ.map e).powersetCard 5 := by
        rw [hm]
        exact mem_powersetCard.mpr ⟨hs,A.property⟩
      rw [powersetCard_map] at hm'
      obtain ⟨B,hb,eb⟩ := mem_map.mp hm'
      let C : Vertex U.card := ⟨B,(mem_powersetCard.mp hb).2⟩
      have ec : liftVertex e C = A := Subtype.ext eb
      exact mem_map.mpr ⟨C,mem_filter.mpr ⟨mem_univ _,ec.symm ▸ ha⟩,ec⟩
  have hr : IsIntersecting R := by
    intro A B ha hb h
    exact (liftVertex e).injective
      (hi (mem_filter.mp ha).2 (mem_filter.mp hb).2 ((disjoint_map e).mpr h))
  have hx : ∀ i, U.card - 4 < (R.filter fun A => i ∉ A.val).card := by
    intro i
    have h := hg (e i) (U.orderEmbOfFin_mem rfl i)
    rw [← he,filter_map,card_map] at h
    change U.card - 4 < (R.filter fun A => e i ∉ A.val.map e).card at h
    simpa only [mem_map'] using h
  have hl := deep_loss hv hu R hr hx
  rw [← he,card_map]
  unfold F
  omega

/-- A completed four-trace of a member avoiding the center. -/
private def Block (G : ColorFamily n) (U : Finset (Fin n)) (x : Fin n)
    (L : Finset (Fin n)) : Prop :=
  L ⊆ U.erase x ∧ L.card = 4 ∧ ∃ B ∈ G, x ∉ B.val ∧ B.val ∩ U ⊆ L

private theorem trace_size {B : Vertex n} (h : ¬ B.val ⊆ U) : (B.val ∩ U).card ≤ 4 := by
  have hs : B.val ∩ U ⊂ B.val := ⟨inter_subset_left,fun he => h (he.trans inter_subset_right)⟩
  have := card_lt_card hs
  rw [B.property] at this
  omega

/-- More exceptional members are lost than there are deleted points.
Those containing any prescribed four-set have at most one possible
completion for each deleted point. -/
private theorem blocks (hv : 7 ≤ U.card) (hx : x ∈ U)
    (hg : n-3 ≤ (G.filter fun A => x ∉ A.val).card)
    (hl : ((G.filter fun A => A.val ⊆ U).filter fun A => x ∉ A.val).card ≤ U.card-4) :
    ∃ L M, Block G U x L ∧ Block G U x M ∧ ¬ L ⊆ M := by
  let H := (G.filter fun A => x ∉ A.val).filter fun A => ¬ A.val ⊆ U
  have hs : n - U.card < H.card := by
    have hc := card_filter_add_card_filter_not (s := G.filter fun A => x ∉ A.val)
      (fun A => A.val ⊆ U)
    have eq : ((G.filter fun A => x ∉ A.val).filter fun A => A.val ⊆ U) =
        ((G.filter fun A => A.val ⊆ U).filter fun A => x ∉ A.val) := by
      ext A
      simp [and_comm,and_left_comm]
    rw [eq] at hc
    have hu := card_le_univ U
    rw [Fintype.card_fin] at hu
    unfold H
    omega
  obtain ⟨B,hB⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hs)
  obtain ⟨hb,hn⟩ := mem_filter.mp hB
  obtain ⟨hb,hxb⟩ := mem_filter.mp hb
  have hw := card_erase_of_mem hx
  have hb' : B.val ∩ U ⊆ U.erase x :=
    subset_erase.mpr ⟨inter_subset_right,fun hr => hxb (mem_inter.mp hr).1⟩
  obtain ⟨L,hbl,hlw,el⟩ := exists_subsuperset_card_eq hb' (trace_size hn) (by omega)
  let T := (univ \ U).image fun y => insert y L
  have ht : T.card < (H.image Subtype.val).card := by
    rw [card_image_of_injective _ Subtype.val_injective]
    apply lt_of_le_of_lt card_image_le
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    exact hs
  obtain ⟨A,ha,hat⟩ := exists_mem_notMem_of_card_lt_card ht
  obtain ⟨C,hC,rfl⟩ := mem_image.mp ha
  obtain ⟨hc,hn'⟩ := mem_filter.mp hC
  obtain ⟨hc,hxc⟩ := mem_filter.mp hc
  have hne : ¬ L ⊆ C.val := by
    intro he
    obtain ⟨i,hi,hiu⟩ := not_subset.mp hn'
    have hil : i ∉ L := fun h => hiu ((erase_subset x U) (hlw h))
    apply hat
    refine mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hiu⟩,?_⟩
    exact eq_of_subset_of_card_le (insert_subset hi he)
      (by rw [card_insert_of_notMem hil,el,C.property])
  obtain ⟨r,hr,hrc⟩ := not_subset.mp hne
  have hc' : C.val ∩ U ⊆ (U.erase x).erase r := subset_erase.mpr
    ⟨subset_erase.mpr ⟨inter_subset_right,fun h => hxc (mem_inter.mp h).1⟩,
      fun h => hrc (mem_inter.mp h).1⟩
  have := card_erase_of_mem (hlw hr)
  obtain ⟨M,hcm,hmw,em⟩ := exists_subsuperset_card_eq hc' (trace_size hn') (by omega)
  exact ⟨L,M,⟨hlw,el,B,hb,hxb,hbl⟩,⟨hmw.trans (erase_subset _ _),em,C,hc,hxc,hcm⟩,
    fun he => (notMem_erase _ _) (hmw (he hr))⟩

private theorem arithmetic {v z : ℕ} (hv : 7 ≤ v)
    (hb : z + 2*(v-5).choose 4 ≤ (v-1).choose 4 + (v-6).choose 4 + (v-4)) :
    z ≤ F v := by
  have a := Nat.choose_succ_succ (v-5) 3
  have b := Nat.choose_succ_succ (v-6) 3
  have c := Nat.choose_succ_succ (v-6) 2
  have d := Nat.choose_succ_succ (v-5) 1
  have e := Nat.choose_succ_succ (v-6) 1
  rw [show (v-5).succ = v-4 by omega] at a d
  rw [show (v-6).succ = v-5 by omega] at b c e
  rw [Nat.choose_one_right] at d e
  simp only [Nat.reduceSucc] at a b c d e
  unfold F
  omega

/-- The two forbidden regions of the star overlap in at most
`(v-6).choose 4` members. -/
private theorem forbidden {L M : Finset (Fin n)} (hx : x ∈ U)
    (hl : Block G U x L) (hm : Block G U x M) (hne : ¬ L ⊆ M) :
    2*(U.card-5).choose 4 ≤
      (((U.erase x \ L).powersetCard 4) ∪ ((U.erase x \ M).powersetCard 4)).card +
        (U.card-6).choose 4 := by
  let W := U.erase x
  have hw : W.card = U.card-1 := card_erase_of_mem hx
  have ca : (W \ L).card = U.card-5 := by
    rw [card_sdiff_of_subset hl.1,hw,hl.2.1]
    omega
  have cb : (W \ M).card = U.card-5 := by
    rw [card_sdiff_of_subset hm.1,hw,hm.2.1]
    omega
  obtain ⟨r,hr,hr'⟩ := not_subset.mp hne
  have hs : (W \ L) ∩ (W \ M) ⊂ (W \ M) := by
    refine (ssubset_iff_of_subset inter_subset_right).mpr
      ⟨r,mem_sdiff.mpr ⟨hl.1 hr,hr'⟩,?_⟩
    exact fun hg => (mem_sdiff.mp (mem_inter.mp hg).1).2 hr
  have hsize := card_lt_card hs
  have hu := card_union_add_card_inter ((W \ L).powersetCard 4) ((W \ M).powersetCard 4)
  rw [← powersetCard_inter,card_powersetCard,card_powersetCard,card_powersetCard,ca,cb] at hu
  rw [two_mul,← hu]
  exact Nat.add_le_add_left (Nat.choose_le_choose _ (by omega)) _

private theorem dropped (hi : IsIntersecting G) (hv : 7 ≤ U.card) (hx : x ∈ U)
    (hg : n-3 ≤ (G.filter fun A => x ∉ A.val).card)
    (hl : ((G.filter fun A => A.val ⊆ U).filter fun A => x ∉ A.val).card ≤ U.card-4) :
    (G.filter fun A => A.val ⊆ U).card ≤ F U.card := by
  obtain ⟨L,M,hL,hM,hne⟩ := blocks hv hx hg hl
  let R := G.filter fun A => A.val ⊆ U
  let S := R.filter fun A => x ∈ A.val
  let H := S.image Subtype.val
  have hs : H ⊆ U.powersetCard (4+1) := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact mem_powersetCard.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).2,B.property⟩
  have hxH : ∀ A ∈ H, x ∈ A := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hb).2
  have avoids {N : Finset (Fin n)} (hn : Block G U x N) :
      Disjoint (HM.traces H x) ((U.erase x \ N).powersetCard 4) := by
    obtain ⟨B,hb,hxb,hbn⟩ := hn.2.2
    apply disjoint_left.mpr
    intro A ha hn'
    obtain ⟨T,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨C,hc,rfl⟩ := mem_image.mp ht
    obtain ⟨hc,hxc⟩ := mem_filter.mp hc
    obtain ⟨hc,hcu⟩ := mem_filter.mp hc
    have hd : Disjoint C.val B.val := by
      apply disjoint_left.mpr
      intro i hci hbi
      have he : i ≠ x := fun e => hxb (e ▸ hbi)
      have h' := (mem_powersetCard.mp hn').1 (mem_erase.mpr ⟨he,hci⟩)
      exact (mem_sdiff.mp h').2 (hbn (mem_inter.mpr ⟨hbi,hcu hci⟩))
    exact hxb ((hi hc hb hd) ▸ hxc)
  have hf := forbidden hx hL hM hne
  have hsub : HM.traces H x ∪
      ((U.erase x \ L).powersetCard 4 ∪ (U.erase x \ M).powersetCard 4) ⊆
      (U.erase x).powersetCard 4 :=
    union_subset (HM.traces_sub hs hxH)
      (union_subset (powersetCard_mono sdiff_subset) (powersetCard_mono sdiff_subset))
  have bound := card_le_card hsub
  have hH : H.card = S.card := card_image_of_injective _ Subtype.val_injective
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨avoids hL,avoids hM⟩),
    HM.traces_card hxH,hH,card_powersetCard,card_erase_of_mem hx] at bound
  have htotal : S.card + (R.filter fun A => x ∉ A.val).card = R.card :=
    card_filter_add_card_filter_not _
  change (R.filter fun A => x ∉ A.val).card ≤ U.card-4 at hl
  change R.card ≤ F U.card
  exact arithmetic hv (by omega)

end DeepRestriction

/-- A family with at least `n-3` members avoiding each point retains
the large-diversity size bound on every sufficiently large restriction. -/
theorem restrict_deep_general {n : ℕ} (G : ColorFamily n)
    (hi : IsIntersecting G) (h : ∀ x, n-3 ≤ (G.filter fun A => x ∉ A.val).card)
    (U : Finset (Fin n)) (hv : 13 ≤ U.card) (hu : U.card ≤ 60) :
    (G.filter fun A => A.val ⊆ U).card ≤ F U.card := by
  by_cases hg : ∀ x ∈ U, U.card - 4 <
      ((G.filter fun A => A.val ⊆ U).filter fun A => x ∉ A.val).card
  · exact DeepRestriction.retained hi hu hv hg
  push Not at hg
  obtain ⟨x,hx,hl⟩ := hg
  exact DeepRestriction.dropped hi (by omega) hx (h x) hl

/-- Specialization to the parameter range of the graph count. -/
theorem restrict_deep {n : ℕ} (_hn : 48 ≤ n) (hu : n ≤ 60) (G : ColorFamily n)
    (hi : IsIntersecting G) (h : ∀ x, n-3 ≤ (G.filter fun A => x ∉ A.val).card)
    (U : Finset (Fin n)) (hv : 41 ≤ U.card) :
    (G.filter fun A => A.val ⊆ U).card ≤ F U.card := by
  have hc := card_le_univ U
  rw [Fintype.card_fin] at hc
  exact restrict_deep_general G hi h U (by omega) (hc.trans hu)

end K5

