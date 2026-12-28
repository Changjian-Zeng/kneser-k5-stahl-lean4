import K5.HMShift
import K5.Weighted.Restriction

namespace K5.Twelve

open Finset

def Cap11 : Prop :=
  ∀ (F : ColorFamily 11), IsIntersecting F →
    (∀ x : Fin 11, 3 ≤ (F.filter fun A => x ∉ A.val).card) → F.card ≤ 201

def Cap12 : Prop :=
  ∀ (F : ColorFamily 12), IsIntersecting F → ∀ a : ℕ,
    (∀ x : Fin 12, a ≤ (F.filter fun A => x ∉ A.val).card) →
      F.card + (if 9 ≤ a then 42 else if 8 ≤ a then 37 else if 3 ≤ a then 28
        else if 2 ≤ a then 23 else if 1 ≤ a then 14 else 0) ≤ 330

variable {n : ℕ}

def pull (e : Fin 11 ↪ Fin n) (F : ColorFamily n) : ColorFamily 11 :=
  univ.filter fun A => liftVertex e A ∈ F

theorem pull_mem {e : Fin 11 ↪ Fin n} {F : ColorFamily n} {A : Vertex 11} :
    A ∈ pull e F ↔ liftVertex e A ∈ F := by simp [pull]

theorem pull_int {e : Fin 11 ↪ Fin n} {F : ColorFamily n} (hi : IsIntersecting F) :
    IsIntersecting (pull e F) := by
  intro A B ha hb hd
  exact (liftVertex e).injective (hi (pull_mem.mp ha) (pull_mem.mp hb) ((disjoint_map _).mpr hd))

private theorem lost_bound {x : Fin 11} {X : Finset (Fin 11)} (hx : x ∉ X)
    (hc : X.card ≤ 4) (F : ColorFamily 11) (ha : (F.filter fun A => x ∉ A.val).card < 3)
    (hh : ∀ A ∈ F, ¬ Disjoint A.val X) : F.card ≤ 197 := by
  let G := F.filter fun A => x ∈ A.val
  let U := (univ : Finset (Fin 11)).erase x
  have hu : U.card = 10 := by simp [U]
  have hxu : X ⊆ U := fun y hy => mem_erase.mpr ⟨fun h => hx (h ▸ hy),mem_univ _⟩
  let H := G.image Subtype.val
  have hs : H ⊆ (univ : Finset (Fin 11)).powersetCard (4+1) := by
    intro A ha'
    obtain ⟨V,_,rfl⟩ := mem_image.mp ha'
    exact mem_powersetCard.mpr ⟨subset_univ _,V.property⟩
  have hxH : ∀ A ∈ H, x ∈ A := by
    intro A ha'
    obtain ⟨V,hv,rfl⟩ := mem_image.mp ha'
    exact (mem_filter.mp hv).2
  let W := (U \ X).powersetCard 4
  have hw : W ⊆ U.powersetCard 4 := by
    intro A ha'
    obtain ⟨hA,hA'⟩ := mem_powersetCard.mp ha'
    exact mem_powersetCard.mpr ⟨hA.trans sdiff_subset,hA'⟩
  have hd : Disjoint (HM.traces H x) W := by
    refine disjoint_left.mpr ?_
    intro A hA hwA
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hb
    apply hh V (mem_filter.mp hv).1
    rw [← insert_erase (mem_filter.mp hv).2]
    exact disjoint_insert_left.mpr ⟨hx,disjoint_left.mpr fun i hi hiX =>
      (mem_sdiff.mp ((mem_powersetCard.mp hwA).1 hi)).2 hiX⟩
  have bound := card_le_card (union_subset (HM.traces_sub hs hxH) hw)
  have hid : H.card = G.card := card_image_of_injective _ Subtype.val_injective
  rw [card_union_of_disjoint hd,HM.traces_card hxH,hid] at bound
  have hwl : 15 ≤ W.card := by
    unfold W
    rw [card_powersetCard,card_sdiff_of_subset hxu,hu]
    exact (show 15 = Nat.choose 6 4 by decide).le.trans (Nat.choose_le_choose _ (by omega))
  have hup : (U.powersetCard 4).card = 210 := by rw [card_powersetCard,hu];decide
  have hsp : G.card + (F.filter fun A => x ∉ A.val).card = F.card :=
    card_filter_add_card_filter_not _
  change G.card + W.card ≤ (U.powersetCard 4).card at bound
  omega

/-- An original family of diversity at least three has at most 201
members on any eleven points, even if its diversity falls on restriction. -/
theorem restriction_cap (cap : Cap11) (e : Fin 11 ↪ Fin n) (F : ColorFamily n)
    (hi : IsIntersecting F) (ha : ∀ x : Fin n, 3 ≤ (F.filter fun A => x ∉ A.val).card) :
    (pull e F).card ≤ 201 := by
  by_cases hg : ∀ x : Fin 11, 3 ≤ ((pull e F).filter fun A => x ∉ A.val).card
  · exact cap _ (pull_int hi) hg
  push Not at hg
  obtain ⟨x,hx⟩ := hg
  let B := ((pull e F).filter fun A => x ∉ A.val).map (liftVertex e)
  have hb : B.card < 3 := by unfold B; rwa [card_map]
  obtain ⟨A,ha',hab⟩ := exists_mem_notMem_of_card_lt_card (hb.trans_le (ha (e x)))
  obtain ⟨hAF,hxa⟩ := mem_filter.mp ha'
  let X := univ.filter (fun i => e i ∈ A.val)
  have hxX : x ∉ X := by simp [X,hxa]
  have hs : X.map e ⊆ A.val := by
    intro j hj
    obtain ⟨i,hi',rfl⟩ := mem_map.mp hj
    exact (mem_filter.mp hi').2
  have hc : X.card ≤ 4 := by
    by_contra! hlt
    have he : X.map e = A.val := eq_of_subset_of_card_le hs (by rw [card_map,A.property];omega)
    let V : Vertex 11 := ⟨X,by rw [← card_map e,he,A.property]⟩
    have hv : liftVertex e V = A := Subtype.ext he
    exact hab (mem_map.mpr ⟨V,mem_filter.mpr ⟨pull_mem.mpr (hv.symm ▸ hAF),hxX⟩,hv⟩)
  have hit : ∀ Z ∈ pull e F, ¬ Disjoint Z.val X := by
    intro Z hz hd
    have hd' : Disjoint (liftVertex e Z).val A.val := by
      refine disjoint_left.mpr ?_
      intro i hi' ha''
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi'
      exact disjoint_left.mp hd hj (mem_filter.mpr ⟨mem_univ j,ha''⟩)
    have hZ := hi (pull_mem.mp hz) hAF hd'
    rw [hZ] at hd'
    obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < A.val.card by rw [A.property];decide)
    exact disjoint_left.mp hd' hi' hi'
  exact (lost_bound hxX hc _ hx hit).trans (by decide)

end K5.Twelve
