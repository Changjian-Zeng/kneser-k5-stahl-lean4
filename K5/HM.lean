import K5.Core.Basic
import K5.HMShift

/-! A proof of the Hilton–Milner bound. Compress only away from one
fixed point, then split the resulting family at that point. -/

namespace K5.HM

open Finset

variable {α : Type*} [DecidableEq α] {U : Finset α} {r : ℕ}
  {F G : Finset (Finset α)} {i j : α}

def Bound (U : Finset α) (r : ℕ) (F : Finset (Finset α)) : Prop :=
  F.card + (U.card-r-1).choose (r-1) ≤ (U.card-1).choose (r-1) + 1

theorem boundary (hn : U.card = 2*(r+1))
    (hf : F ⊆ U.powersetCard (r+1)) (hc : Cross F F) : Bound U (r+1) F := by
  let G := F.image (fun A => U \ A)
  have hg : G ⊆ U.powersetCard (r+1) := by
    intro A ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    obtain ⟨hs,hb'⟩ := mem_powersetCard.mp (hf hb)
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs,hb'];omega⟩
  have hd : Disjoint F G := by
    refine disjoint_left.mpr ?_
    intro A ha h
    obtain ⟨B,hb,rfl⟩ := mem_image.mp h
    exact hc _ ha _ hb (disjoint_left.mpr fun x hx hxb => (mem_sdiff.mp hx).2 hxb)
  have he : G.card = F.card := by
    refine card_image_of_injOn fun A ha B hb h => ?_
    have hA := (mem_powersetCard.mp (hf ha)).1
    have hB := (mem_powersetCard.mp (hf hb)).1
    change U \ A = U \ B at h
    ext x
    have := Finset.ext_iff.mp h x
    simp only [mem_sdiff] at this
    exact ⟨fun hx => by by_contra h; exact (this.mpr ⟨hA hx,h⟩).2 hx,
      fun hx => by by_contra h; exact (this.mp ⟨hB hx,h⟩).2 hx⟩
  have hb := card_le_card (union_subset hf hg)
  rw [card_union_of_disjoint hd,he,card_powersetCard] at hb
  have symm : (U.card-1).choose (r+1) = (U.card-1).choose r := by
    have ht := Nat.choose_symm (show r ≤ U.card-1 by omega)
    rwa [show U.card-1-r = r+1 by omega] at ht
  have val : U.card.choose (r+1) = (U.card-1).choose r + (U.card-1).choose (r+1) := by
    conv_lhs => rw [show U.card = (U.card-1)+1 by omega]
    rw [Nat.choose_succ_succ]
  unfold Bound
  rw [show U.card-(r+1)-1 = r by omega, Nat.add_sub_cancel, Nat.choose_self]
  omega

def Fixed (U : Finset α) (j : α) (F : Finset (Finset α)) : Prop :=
  ∀ i ∈ U, ∀ A ∈ F, i ∉ A → j ∈ A → insert i (A.erase j) ∈ F

def deletion (F : Finset (Finset α)) (j : α) := F.filter fun A => j ∉ A

theorem deletion_uncentered (hn : 2*(r+1) < U.card) (hf : F ⊆ U.powersetCard (r+1))
    (hg : Uncentered U F) (hsh : Fixed U j F) :
    Uncentered (U.erase j) (deletion F j) := by
  intro i hi
  obtain ⟨_,hiu⟩ := mem_erase.mp hi
  obtain ⟨A,ha,hia⟩ := hg i hiu
  by_cases hja : j ∈ A
  · obtain ⟨x,hxu,hx⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert i A).card < U.card by
        rw [card_insert_of_notMem hia,(mem_powersetCard.mp (hf ha)).2]; omega)
    rw [mem_insert,not_or] at hx
    exact ⟨_,mem_filter.mpr ⟨hsh x hxu A ha hx.2 hja,
      by simp [show j ≠ x from fun h => hx.2 (h ▸ hja)]⟩,by simp [Ne.symm hx.1,hia]⟩
  exact ⟨A,mem_filter.mpr ⟨ha,hja⟩,hia⟩

theorem link_cross (hn : 2*(r+1) < U.card) (hf : F ⊆ U.powersetCard (r+1))
    (hc : Cross F F) (hsh : Fixed U j F) :
    Cross (traces (link F j) j) (traces (link F j) j) := by
  intro A ha B hb hd
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨hxF,hjx⟩ := mem_filter.mp hx
  obtain ⟨hyF,hjy⟩ := mem_filter.mp hy
  obtain ⟨i,hiu,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (X ∪ Y).card < U.card from (card_union_le X Y).trans_lt (by
      rw [(mem_powersetCard.mp (hf hxF)).2,(mem_powersetCard.mp (hf hyF)).2]; omega))
  rw [mem_union,not_or] at hi
  apply hc _ (hsh i hiu X hxF hi.1 hjx) Y hyF
  refine disjoint_insert_left.mpr ⟨hi.2,disjoint_left.mpr fun x hx hy => ?_⟩
  exact disjoint_left.mp hd hx (mem_erase.mpr ⟨(mem_erase.mp hx).1,hy⟩)

/-- A centered link must meet some member of the deletion missing its center. -/
theorem link_center (hr : 1 ≤ r) (hg : Uncentered U F) (hf : F ⊆ U.powersetCard (r+1))
    (hG : G ⊆ U.powersetCard r) (hcross : Cross G F) (hi : i ∈ U) (hcent : ∀ A ∈ G, i ∈ A) :
    G.card + (U.card - (r+1) - 1).choose (r-1) ≤ (U.card-1).choose (r-1) := by
  obtain ⟨B,hB,hiB⟩ := hg _ hi
  obtain ⟨hbu,hbc⟩ := mem_powersetCard.mp (hf hB)
  have hb : B ⊆ U.erase i := fun x h => mem_erase.mpr ⟨fun e => hiB (e ▸ h),hbu h⟩
  let S := ((U.erase i) \ B).powersetCard (r-1)
  have hs : S ⊆ (U.erase i).powersetCard (r-1) := by
    intro X hx
    obtain ⟨hxu,hxc⟩ := mem_powersetCard.mp hx
    exact mem_powersetCard.mpr ⟨hxu.trans sdiff_subset,hxc⟩
  have hG' : G ⊆ U.powersetCard (r-1+1) := by rwa [Nat.sub_add_cancel hr]
  have hd : Disjoint (traces G i) S := by
    refine disjoint_left.mpr ?_
    intro X hx hsX
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hx
    apply hcross A ha B hB
    rw [← insert_erase (hcent _ ha)]
    exact disjoint_insert_left.mpr ⟨hiB,disjoint_left.mpr fun x h h' =>
      (mem_sdiff.mp ((mem_powersetCard.mp hsX).1 h)).2 h'⟩
  have h := card_le_card (union_subset (traces_sub hG' hcent) hs)
  rw [card_union_of_disjoint hd,traces_card hcent,card_powersetCard] at h
  rw [card_powersetCard,card_sdiff_of_subset hb,card_erase_of_mem hi,hbc,
    show U.card-1-(r+1) = U.card-(r+1)-1 by omega] at h
  exact h

def Claim (U : Finset α) (r : ℕ) : Prop :=
  ∀ F, F ⊆ U.powersetCard r → Cross F F → Uncentered U F → Bound U r F

theorem fixed_bound (hn : 2*(r+1) < U.card) (hr : 1 ≤ r)
    (hj : j ∈ U) (ih : Claim (U.erase j) (r+1)) (ih' : Claim (U.erase j) r)
    (hf : F ⊆ U.powersetCard (r+1)) (hc : Cross F F) (hg : Uncentered U F)
    (hsh : Fixed U j F) : Bound U (r+1) F := by
  let V := U.erase j
  have hv : V.card = U.card-1 := card_erase_of_mem hj
  let D := deletion F j
  let T := traces (link F j) j
  have hd : D ⊆ V.powersetCard (r+1) :=
    omit_sub (Subset.trans (filter_subset _ _) hf) fun A ha => (mem_filter.mp ha).2
  have hgd : Uncentered V D := deletion_uncentered hn hf hg hsh
  have hcd : Cross D D := fun X hx Y hy => hc X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1
  have hbd := ih _ hd hcd hgd
  unfold Bound at hbd
  rw [Nat.add_sub_cancel] at hbd
  have hlj : ∀ A ∈ link F j, j ∈ A := fun A ha => (mem_filter.mp ha).2
  have ht : T ⊆ V.powersetCard r := traces_sub (Subset.trans (filter_subset _ _) hf) hlj
  have hct : Cross T D := by
    intro A ha B hb hd'
    obtain ⟨X,hx,rfl⟩ := mem_image.mp ha
    apply hc X (mem_filter.mp hx).1 B (mem_filter.mp hb).1
    rw [← insert_erase (hlj _ hx)]
    exact disjoint_insert_left.mpr ⟨(mem_filter.mp hb).2,hd'⟩
  have hbt : T.card + (V.card - (r+1) - 1).choose (r-1) ≤ (V.card-1).choose (r-1) := by
    by_cases hgt : Uncentered V T
    · have b := ih' _ ht (link_cross hn hf hc hsh) hgt
      unfold Bound at b
      have pascal : (V.card-r-1).choose (r-1) =
          (V.card-(r+1)-1).choose (r-1) + (V.card-(r+1)-1).choose (r-2) ∨ r = 1 := by
        by_cases hr' : r = 1
        · exact Or.inr hr'
        left
        conv_lhs =>
          rw [show V.card-r-1 = (V.card-(r+1)-1)+1 by omega,show r-1 = r-2+1 by omega]
        rw [Nat.choose_succ_succ,show (r-2).succ = r-1 by omega,add_comm]
      rcases pascal with h | h
      · have := Nat.choose_pos (show r-2 ≤ V.card-(r+1)-1 by omega)
        unfold V at h this ⊢
        omega
      · subst r
        obtain ⟨A,ha⟩ : T.Nonempty := by
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
          obtain ⟨Y,hy,_⟩ := hgt x hx
          exact ⟨Y,hy⟩
        obtain ⟨x,hx⟩ := card_eq_one.mp (mem_powersetCard.mp (ht ha)).2
        obtain ⟨Y,hy,hxy⟩ := hgt x ((mem_powersetCard.mp (ht ha)).1 (by simp [hx]))
        exact (link_cross hn hf hc hsh A ha Y hy (by simp [hx,hxy])).elim
    · unfold Uncentered at hgt
      push Not at hgt
      obtain ⟨i,hi,h⟩ := hgt
      exact link_center hr hgd hd ht hct hi h
  have hpart : T.card + D.card = F.card := by
    unfold T
    rw [traces_card hlj]
    exact card_filter_add_card_filter_not _
  have pascal (m : ℕ) (hm : 1 ≤ m) :
      m.choose r = (m-1).choose (r-1) + (m-1).choose r := by
    conv_lhs => rw [← Nat.sub_add_cancel hm,← Nat.sub_add_cancel hr]
    rw [Nat.choose_succ_succ,show (r-1).succ = r by omega]
  unfold Bound
  rw [Nat.add_sub_cancel,← hv, pascal V.card (by omega),
    show U.card-(r+1)-1 = V.card-(r+1) by omega, pascal (V.card-(r+1)) (by omega)]
  unfold V at hbt ⊢
  omega

theorem hilton_milner (hn : 2*r ≤ U.card) (hr : 1 ≤ r) : Claim U r := by
  suffices h : ∀ n, ∀ V : Finset α, V.card = n → ∀ k, 2*k ≤ n → 1 ≤ k → Claim V k from
    h U.card U rfl r hn hr
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V hv k hk hk'
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    by_cases he : n = 2*(s+1)
    · exact fun _ hf hc _ => boundary (hv.trans he) hf hc
    have hV : 2*(s+1) < V.card := by omega
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < V.card by omega)
    by_cases hs : s = 0
    · subst s
      intro A ha hc hg
      obtain ⟨X,hx,_⟩ := hg j hj
      obtain ⟨i,hi⟩ := card_eq_one.mp (mem_powersetCard.mp (ha hx)).2
      obtain ⟨Y,hy,hiy⟩ := hg i ((mem_powersetCard.mp (ha hx)).1 (by simp [hi]))
      exact (hc X hx Y hy (by simp [hi,hiy])).elim
    have hv' := card_erase_of_mem hj
    have ih1 := ih _ (show (V.erase j).card < n by omega) _ rfl (s+1) (by omega) (by omega)
    have ih2 := ih _ (show (V.erase j).card < n by omega) _ rfl s (by omega) (by omega)
    intro G
    generalize hw : (link G j).card = w
    induction w using Nat.strongRecOn generalizing G with
    | ind w rec =>
      intro hf hc hg
      by_cases hsh : Fixed V j G
      · exact fixed_bound hV (by omega) hj ih1 ih2 hf hc hg hsh
      unfold Fixed at hsh
      push Not at hsh
      obtain ⟨i,hi,A,ha,hia,hja,hnot⟩ := hsh
      have hmov : (mov i j G).Nonempty :=
        ⟨A,mem_filter.mpr ⟨ha,hia,hja,by rwa [tw_replace hia hja]⟩⟩
      by_cases hge : Uncentered V (push i j G)
      · have hlt : (link (push i j G) j).card < w := hw ▸ push_dec hmov
        have res := rec _ hlt _ rfl (push_sub hf hi hj) (push_cross hc) hge
        unfold Bound at *
        rwa [push_card] at res
      · exact collapse hV (by omega) hf hc hg hi hj (fun e => hia (e.symm ▸ hja))
          (push_center hg hge)

end K5.HM

namespace K5

/-- The Hilton–Milner bound for a five-uniform family without a center. -/
theorem hm_bound {n : ℕ} (hn : 11 ≤ n) (F : ColorFamily n) (hi : IsIntersecting F)
    (h : ∀ x : Fin n, 1 ≤ (F.filter fun A => x ∉ A.val).card) :
    F.card + (n-6).choose 4 ≤ (n-1).choose 4 + 1 := by
  let G := F.image Subtype.val
  have hg : G ⊆ (Finset.univ : Finset (Fin n)).powersetCard 5 := by
    intro X hx
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,A.property⟩
  have hc : HM.Cross G G := by
    intro X hx Y hy hd
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hy
    have e := hi ha hb hd
    subst B
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < A.val.card by rw [A.property]; decide)
    exact Finset.disjoint_left.mp hd hx hx
  have hu : HM.Uncentered Finset.univ G := by
    intro x _
    obtain ⟨A,ha⟩ := Finset.card_pos.mp (h x)
    obtain ⟨hf,hnx⟩ := Finset.mem_filter.mp ha
    exact ⟨_,Finset.mem_image_of_mem _ hf,hnx⟩
  have hb := HM.hilton_milner (U := Finset.univ) (r := 5)
    (by rw [Finset.card_univ,Fintype.card_fin]; omega) (by decide) G hg hc hu
  unfold HM.Bound at hb
  have hG : G.card = F.card := Finset.card_image_of_injOn Subtype.val_injective.injOn
  rwa [hG,Finset.card_univ,Fintype.card_fin,show n-5-1 = n-6 by omega] at hb

end K5
