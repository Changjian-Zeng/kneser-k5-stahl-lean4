import K5.GainBase

/-! Selecting four exceptions for a strengthened shadow estimate. -/

namespace K5.Gain

open Finset

variable {n : ℕ} {A B C : Vertex n}

private theorem erase_sub (h : (A.val \ B.val).card ≤ 1)
    {i : Fin n} (hi : i ∈ A.val \ B.val) : A.val.erase i ⊆ B.val := by
  intro j hj
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  by_contra hn
  exact hne (card_le_one.mp h j (mem_sdiff.mpr ⟨hj,hn⟩) i hi)

/-- A family of diameter one has a common four-set or lives on six points. -/
private theorem far (G : ColorFamily n) (hg : 8 ≤ G.card)
    (hno : ¬∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ G, I ⊆ A.val) :
    ∃ A ∈ G, ∃ B ∈ G, 2 ≤ (A.val \ B.val).card := by
  by_contra! h
  obtain ⟨A,ha,B,hb,hab⟩ := one_lt_card.mp (by omega : 1 < G.card)
  have hu := card_sdiff_add_card A.val B.val
  have he := card_sdiff_add_card_inter A.val B.val
  have ht := h A ha B hb
  have hv : 0 < (A.val \ B.val).card := by
    apply card_pos.mpr
    obtain ⟨i,hi,hj⟩ := not_subset.mp (show ¬ A.val ⊆ B.val from
      fun hs => hab (Subtype.ext (eq_of_subset_of_card_le hs (by rw [A.property,B.property]))))
    exact ⟨i,mem_sdiff.mpr ⟨hi,hj⟩⟩
  rw [B.property] at hu
  rw [A.property] at he
  have ei : (A.val ∩ B.val).card = 4 := by omega
  have eu : (A.val ∪ B.val).card = 6 := by omega
  have hn : ¬∀ C ∈ G, A.val ∩ B.val ⊆ C.val := fun he => hno ⟨_,ei,he⟩
  push Not at hn
  obtain ⟨C,hc,hnc⟩ := hn
  have outside {D : Vertex n} (hd : D ∈ G) {i : Fin n} (hi : i ∈ D.val)
      (hu : i ∉ A.val ∪ B.val) : D.val.erase i = A.val ∩ B.val := by
    have s {V : Vertex n} (hv : V ∈ G) (hiv : i ∉ V.val) : D.val.erase i ⊆ V.val :=
      erase_sub (Nat.le_of_lt_succ (h D hd V hv)) (mem_sdiff.mpr ⟨hi,hiv⟩)
    apply eq_of_subset_of_card_le (subset_inter (s ha (fun h => hu (mem_union_left _ h)))
      (s hb (fun h => hu (mem_union_right _ h))))
    rw [ei,card_erase_of_mem hi,D.property]
  have cs : C.val ⊆ A.val ∪ B.val := by
    intro i hi
    by_contra hn
    apply hnc
    rw [← outside hc hi hn]
    exact erase_subset _ _
  have hs : G.image Subtype.val ⊆ (A.val ∪ B.val).powersetCard 5 := by
    intro X hx
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hx
    refine mem_powersetCard.mpr ⟨?_,D.property⟩
    intro i hi
    by_contra hn
    apply hnc
    rw [← outside hd hi hn]
    exact erase_sub (Nat.le_of_lt_succ (h D hd C hc))
      (mem_sdiff.mpr ⟨hi,fun hh => hn (cs hh)⟩)
  have hl := card_le_card hs
  rw [card_image_of_injective _ Subtype.val_injective,card_powersetCard,eu,
    show Nat.choose 6 5 = 6 by decide] at hl
  omega

def useful (A B C : Vertex n) : Prop :=
  (2 ≤ (A.val \ C.val).card ∨ 2 ≤ (B.val \ C.val).card) ∧ A ≠ C ∧ B ≠ C

private theorem reversed (h : (A.val \ B.val).card ≤ 1) : (B.val \ A.val).card ≤ 1 := by
  have h1 := card_sdiff_add_card A.val B.val
  have h2 := card_sdiff_add_card B.val A.val
  rw [B.property] at h1
  rw [A.property,union_comm] at h2
  omega

/-- Among sets close to both endpoints, one omitted point can be chosen
from each prescribed pair in the two differences. These choices determine
the entire set, even when the initial distance is larger than two. -/
private theorem common_bound (G : ColorFamily n) (h : 2 ≤ (A.val \ B.val).card) :
    (G.filter fun C => (A.val \ C.val).card ≤ 1 ∧ (B.val \ C.val).card ≤ 1).card ≤ 4 := by
  have hr : 2 ≤ (B.val \ A.val).card := by
    by_contra! hn
    have := reversed (Nat.le_of_lt_succ hn)
    omega
  obtain ⟨I,hi,ei⟩ := exists_subset_card_eq h
  obtain ⟨J,hj,ej⟩ := exists_subset_card_eq hr
  let T := (I ×ˢ J).image fun p => (A.val.erase p.1 ∪ B.val.erase p.2)
  have ht : T.card ≤ 4 := card_image_le.trans (by rw [card_product,ei,ej])
  let S := G.filter fun C => (A.val \ C.val).card ≤ 1 ∧ (B.val \ C.val).card ≤ 1
  have hs : S.image Subtype.val ⊆ T := by
    intro X hx
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨_,ha,hb⟩ := mem_filter.mp hc
    have miss {K : Finset (Fin n)} {V W : Vertex n} (hk : K ⊆ V.val \ W.val)
        (ek : K.card = 2) (hw : (W.val \ C.val).card ≤ 1) :
        ∃ i ∈ K, i ∈ V.val \ C.val := by
      obtain ⟨i,hik,hic⟩ := exists_mem_notMem_of_card_lt_card
        (show (C.val \ W.val).card < K.card by have := reversed hw;omega)
      obtain ⟨hiv,hiw⟩ := mem_sdiff.mp (hk hik)
      exact ⟨i,hik,mem_sdiff.mpr ⟨hiv,fun hh => hic (mem_sdiff.mpr ⟨hh,hiw⟩)⟩⟩
    obtain ⟨i,hii,hic⟩ := miss hi ei hb
    obtain ⟨j,hjj,hjc⟩ := miss hj ej ha
    refine mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hii,hjj⟩,?_⟩
    let V := A.val.erase i ∪ B.val.erase j
    have hsub : A.val ∪ B.val ⊆ insert i (insert j V) := by
      intro z hz
      by_cases zi : z = i
      · simp [zi]
      by_cases zj : z = j
      · simp [zj]
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      rcases mem_union.mp hz with hz|hz
      · exact mem_union_left _ (mem_erase.mpr ⟨zi,hz⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨zj,hz⟩)
    apply eq_of_subset_of_card_le (union_subset (erase_sub ha hic) (erase_sub hb hjc))
    change C.val.card ≤ V.card
    have hh := card_sdiff_add_card A.val B.val
    rw [B.property] at hh
    have := card_le_card hsub
    have := card_insert_le i (insert j V)
    have := card_insert_le j V
    rw [C.property]
    omega
  have hl := (card_le_card hs).trans ht
  rwa [card_image_of_injective _ Subtype.val_injective] at hl

open Classical in
theorem select (G : ColorFamily n) (hg : 8 ≤ G.card)
    (hno : ¬∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ G, I ⊆ A.val) :
    ∃ A ∈ G, ∃ B ∈ G, ∃ C ∈ G, ∃ E ∈ G,
      2 ≤ (A.val \ B.val).card ∧ useful A B C ∧ useful A B E ∧ C ≠ E := by
  obtain ⟨A,ha,B,hb,h⟩ := far G hg hno
  let S := G.filter (useful A B)
  let T := G.filter fun C => (A.val \ C.val).card ≤ 1 ∧ (B.val \ C.val).card ≤ 1
  have ht : T.card ≤ 4 := common_bound G h
  have hs : G ⊆ S ∪ (T ∪ {A,B}) := by
    intro C hc
    by_cases hac : A = C
    · simp [hac]
    by_cases hbc : B = C
    · simp [hbc]
    by_cases he : 2 ≤ (A.val \ C.val).card ∨ 2 ≤ (B.val \ C.val).card
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,he,hac,hbc⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hc,by omega⟩))
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le T {A,B}
  have hp := card_insert_le A {B}
  rw [card_singleton] at hp
  obtain ⟨C,hc,E,he,hce⟩ := one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨hc,hu⟩ := mem_filter.mp hc
  obtain ⟨he,hv⟩ := mem_filter.mp he
  exact ⟨A,ha,B,hb,C,hc,E,he,h,hu,hv,hce⟩

end K5.Gain

