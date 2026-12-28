import K5.GainShadow
import K5.HMShift

/-! The extra gain for exceptions without a common four-set. The four
selected exceptions suffice whenever there are at least eight of them. -/

namespace K5

open Finset

namespace Gain

variable {n : ℕ}

private theorem arithmetic {a b c : ℕ} (hn : 10 ≤ n)
    (ha : 2*(n-6).choose 4 ≤ a + (n-8).choose 4)
    (hb : a + (n-7).choose 3 ≤ b + (n-9).choose 3)
    (hc : b + (n-8).choose 2 ≤ c + (n-10).choose 2) :
    (n-6).choose 4 + 2*(n-7).choose 3 + ((n-9)^2 - (n-10).choose 2) ≤ c := by
  have v := Nat.choose_succ_succ (n-7) 3
  have w := Nat.choose_succ_succ (n-8) 3
  have x := Nat.choose_succ_succ (n-8) 2
  have y := Nat.choose_succ_succ (n-9) 2
  have z := Nat.choose_succ_succ (n-9) 1
  rw [show (n-7).succ = n-6 by omega] at v
  rw [show (n-8).succ = n-7 by omega] at w x
  rw [show (n-9).succ = n-8 by omega] at y z
  rw [Nat.choose_one_right] at z
  simp only [Nat.reduceSucc] at v w x y z
  have d := Nat.choose_succ_right_eq (n-9) 1
  rw [Nat.choose_one_right,Nat.mul_sub_left_distrib,mul_one,show (1:ℕ)+1=2 by rfl] at d
  have e := Nat.choose_le_choose 2 (show n-10 ≤ n-9 by omega)
  have hp := Nat.mul_le_mul_left (n-9) (show 1 ≤ n-9 by omega)
  rw [mul_one] at hp
  rw [pow_two]
  omega

theorem gain_le (hn : 10 ≤ n) : extraGain n ≤ (n-9)^2 - (n-10).choose 2 := by
  have h1 := Nat.choose_succ_succ (n-10) 1
  have h2 := Nat.choose_succ_succ (n-9) 1
  rw [show (n-10).succ = n-9 by omega,Nat.choose_one_right] at h1
  rw [Nat.choose_one_right] at h2
  simp only [Nat.reduceSucc] at h1 h2
  unfold extraGain
  apply (min_le_right _ _).trans
  change (n-9)^2 + 2*(n-9) - (n-9).succ.choose 2 - 1 ≤ _
  omega

theorem shadow (hn : 10 ≤ n) (G : ColorFamily n) (x : Fin n) (hg : 8 ≤ G.card)
    (hx : ∀ A ∈ G, x ∉ A.val)
    (hno : ¬∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ G, I ⊆ A.val) :
    (n-6).choose 4 + 2*(n-7).choose 3 + ((n-9)^2 - (n-10).choose 2) ≤
      (G.biUnion (ban x)).card := by
  obtain ⟨A,ha,B,hb,C,hc,E,he,h,hu,hv,hce⟩ := select G hg hno
  have a := pair_count (hx A ha) (hx B hb) h
  have b := three (hx A ha) (hx B hb) (hx C hc) hu
  have c := four (by omega) (hx A ha) (hx B hb) (hx C hc) (hx E he) hv hce
  apply (arithmetic hn a b c).trans
  exact card_le_card (union_subset (union_subset (union_subset (subset_biUnion_of_mem _ ha)
    (subset_biUnion_of_mem _ hb)) (subset_biUnion_of_mem _ hc)) (subset_biUnion_of_mem _ he))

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

end Gain

/-- A uniform estimate, without a distance-three branch or an upper limit
on the order. The gain has no minimum with a cubic term. -/
theorem gain_price_general {n : ℕ} (hn : 10 ≤ n) (F : ColorFamily n)
    (hi : IsIntersecting F) (x : Fin n) (ha : 8 ≤ (F.filter fun A => x ∉ A.val).card) :
    (∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val) ∨
    F.card + ((n-6).choose 4 + 2*(n-7).choose 3 + ((n-9)^2 - (n-10).choose 2)) ≤
      (n-1).choose 4 + (F.filter fun A => x ∉ A.val).card := by
  by_cases hc : ∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val
  · exact Or.inl hc
  right
  have h := Gain.shadow hn (F.filter fun A => x ∉ A.val) x ha
    (fun _ h => (mem_filter.mp h).2) (by
      rintro ⟨I,hI,hs⟩
      exact hc ⟨I,hI,fun A ha hx => hs A (mem_filter.mpr ⟨ha,hx⟩)⟩)
  exact (Nat.add_le_add_left h _).trans (Gain.upper F hi x)

/-- Specialization to the orders and threshold of the four-class estimate. -/
theorem gain_price {n : ℕ} (hn : 15 ≤ n) (_hu : n ≤ 23) (F : ColorFamily n)
    (hi : IsIntersecting F) (x : Fin n) (ha : 9 ≤ (F.filter fun A => x ∉ A.val).card) :
    (∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → J ⊆ A.val) ∨
    F.card + ((n-6).choose 4 + 2*(n-7).choose 3 + extraGain n) ≤
      (n-1).choose 4 + (F.filter fun A => x ∉ A.val).card := by
  have h := gain_price_general (by omega) F hi x (by omega)
  exact h.imp_right fun hh => (Nat.add_le_add_left
    (Nat.add_le_add_left (Gain.gain_le (by omega : 10 ≤ n)) _) _).trans hh

end K5

