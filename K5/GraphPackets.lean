import K5.Prices
import K5.Weighted.Shortfall

/-!
## Enlarging a class with a small exceptional part

A selected exceptional member supplies five edges from its center.
On a restriction to the zero points, the number of covered vertices is
bounded below by the number of retained edges times a common slope.
-/

namespace K5.GraphBound

open Finset

variable {n : ℕ}

def lift (T : Finset (Finset (Fin n))) : ColorFamily n :=
  univ.filter fun A => A.val ∈ T

theorem mem_lift {T : Finset (Finset (Fin n))} {A : Vertex n} :
    A ∈ lift T ↔ A.val ∈ T := by simp [lift]

theorem lift_card {T : Finset (Finset (Fin n))} (h : ∀ A ∈ T, A.card = 5) :
    (lift T).card = T.card := by
  have he : (lift T).image Subtype.val = T := by
    ext A
    constructor
    · intro ha
      obtain ⟨U,hu,rfl⟩ := mem_image.mp ha
      exact mem_lift.mp hu
    · intro ha
      exact mem_image.mpr ⟨⟨A,h A ha⟩,mem_lift.mpr ha,rfl⟩
  exact (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg card he)

def within (V : Finset (Fin n)) : ColorFamily n := univ.filter fun A => A.val ⊆ V

theorem within_card (V : Finset (Fin n)) : (within V).card = V.card.choose 5 := by
  have he : within V = lift (V.powersetCard 5) := by
    ext A
    simp [within,mem_lift,mem_powersetCard,A.property]
  rw [he,lift_card (fun A h => (mem_powersetCard.mp h).2),card_powersetCard]

def cover (V : Finset (Fin n)) (E : Finset (Finset (Fin n))) : ColorFamily n :=
  (within V).filter fun A => ∃ e ∈ E, e ⊆ A.val

def spokes (x : Fin n) (B : Finset (Fin n)) := B.image fun i => ({x,i} : Finset (Fin n))

variable {x : Fin n} {V B : Finset (Fin n)}

theorem mem_spokes {A : Vertex n} :
    A ∈ cover V (spokes x B) ↔ A.val ⊆ V ∧ x ∈ A.val ∧ ¬Disjoint A.val B := by
  simp only [cover,within,mem_filter,mem_univ,true_and,spokes,exists_mem_image,
    insert_subset_iff,singleton_subset_iff,disjoint_left]
  constructor
  · rintro ⟨h,i,hi,hx,ha⟩
    exact ⟨h,hx,fun he => he ha hi⟩
  · rintro ⟨h,hx,hnd⟩
    push Not at hnd
    obtain ⟨i,ha,hb⟩ := hnd
    exact ⟨h,i,hb,hx,ha⟩

private theorem at_card (hv : x ∈ V) :
    ((within V).filter fun A => x ∈ A.val).card = (V.card-1).choose 4 := by
  have he : ((within V).filter fun A => x ∉ A.val) = within (V.erase x) := by
    ext A
    simp only [within,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨ha,hx⟩ i hi
      exact mem_erase.mpr ⟨fun he => hx (he ▸ hi),ha hi⟩
    · intro ha
      exact ⟨fun i hi => (mem_erase.mp (ha hi)).2,fun hx => (mem_erase.mp (ha hx)).1 rfl⟩
  have hc := card_filter_add_card_filter_not (s := within V) (fun A => x ∈ A.val)
  have hpos := card_pos.mpr (show V.Nonempty from ⟨x,hv⟩)
  have hm := Nat.choose_succ_succ (V.card-1) 4
  rw [show (V.card-1).succ = V.card by omega] at hm
  rw [he,within_card,within_card,card_erase_of_mem hv] at hc
  change V.card.choose 5 = (V.card-1).choose 4 + (V.card-1).choose 5 at hm
  omega

theorem cover_count (hv : x ∈ V) (hb : x ∉ B) :
    (cover V (spokes x B)).card =
      (V.card-1).choose 4 - (V.card-(V ∩ B).card-1).choose 4 := by
  let X := (within V).filter fun A => x ∈ A.val
  have he : cover V (spokes x B) = X.filter fun A => ¬Disjoint A.val B := by
    ext A
    simp [mem_spokes,X,within,and_assoc]
  have hn : (X.filter fun A => ¬¬Disjoint A.val B) =
      ((within (V \ B)).filter fun A => x ∈ A.val) := by
    ext A
    simp only [X,within,mem_filter,mem_univ,true_and,not_not]
    constructor
    · rintro ⟨⟨ha,hx⟩,hd⟩
      exact ⟨fun i hi => mem_sdiff.mpr ⟨ha hi,disjoint_left.mp hd hi⟩,hx⟩
    · rintro ⟨ha,hx⟩
      exact ⟨⟨fun i hi => (mem_sdiff.mp (ha hi)).1,hx⟩,
        disjoint_left.mpr fun i hi => (mem_sdiff.mp (ha hi)).2⟩
  have hc := card_filter_add_card_filter_not (s := X) (fun A => ¬Disjoint A.val B)
  rw [← he,hn,at_card (mem_sdiff.mpr ⟨hv,hb⟩),card_sdiff,inter_comm B V] at hc
  unfold X at hc
  rw [at_card hv] at hc
  omega

private def fast (v k : ℕ) := v.descFactorial k / k.factorial

private theorem concave {v a : ℕ} (h : 41 ≤ v) (hu : v ≤ 60) (ha : a ≤ 5) :
    a * (H v - 1) ≤ 5 * ((v-1).choose 4 - (v-a-1).choose 4) := by
  have hc : (List.range 20).all (fun i => (List.range 6).all fun j =>
      decide (j * (fast (41+i-1) 4 - fast (41+i-6) 4) ≤
        5 * (fast (41+i-1) 4 - fast (41+i-j-1) 4))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp hc (v-41) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 a (List.mem_range.mpr (by omega))
  rw [show 41+(v-41) = v by omega] at h2
  have h3 := of_decide_eq_true h2
  rw [show fast = Nat.choose from funext fun n => funext fun k =>
    (Nat.choose_eq_descFactorial_div_factorial n k).symm] at h3
  simpa [H] using h3

def edgeCount (V : Finset (Fin n)) (E : Finset (Finset (Fin n))) :=
  (E.filter fun e => e ⊆ V).card

theorem cover_slope (hx : x ∉ B) (hb : B.card = 5)
    (hv : 41 ≤ V.card) (hu : V.card ≤ 60) :
    edgeCount V (spokes x B) * (H V.card - 1) ≤ 5 * (cover V (spokes x B)).card := by
  by_cases h : x ∈ V
  · have hsub : ((spokes x B).filter fun e => e ⊆ V) ⊆ spokes x (V ∩ B) := by
      intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨i,mem_inter.mpr ⟨hs (by simp),hi⟩,rfl⟩
    rw [cover_count h hx]
    have hl : edgeCount V (spokes x B) ≤ (V ∩ B).card :=
      (card_le_card hsub).trans card_image_le
    exact (Nat.mul_le_mul_right _ hl).trans
      (concave hv hu ((card_le_card inter_subset_right).trans hb.le))
  · have he : ((spokes x B).filter fun e => e ⊆ V) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨he,hs⟩ := mem_filter.mp he
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact h (hs (by simp))
    simp [edgeCount,he]

/-- The untouched family, or the exceptions to an enlarged class of spokes. -/
structure Packet (n : ℕ) where
  big : Bool
  edges : Finset (Finset (Fin n))
  rest : ColorFamily n

def Packet.full (p : Packet n) := cover univ p.edges ∪ p.rest

def Good (V : Finset (Fin n)) (G : ColorFamily n) (p : Packet n) : Prop :=
  (∀ a ∈ p.edges, a.card = 2) ∧
  p.edges.card ≤ 5 ∧ G ⊆ p.full ∧
  p.full.card ≤ (if p.big then F n else H n + (n-4)) ∧
  (p.rest ∩ within V).card ≤ n-4 + (if p.big then F V.card else 0) ∧
  edgeCount V p.edges * (H V.card-1) ≤ 5 * (cover V p.edges).card

theorem packet (hn : 48 ≤ n) (hv : 41 ≤ V.card) (hu : V.card ≤ 60)
    (G : ColorFamily n) (hi : IsIntersecting G)
    (hc : ∀ x : Fin n, 1 ≤ (G.filter fun A => x ∉ A.val).card)
    (cap : (∀ x : Fin n, n-3 ≤ (G.filter fun A => x ∉ A.val).card) →
      ∀ U : Finset (Fin n), 41 ≤ U.card → (G.filter fun A => A.val ⊆ U).card ≤ F U.card) :
    ∃ p, Good V G p := by
  by_cases hbig : ∀ x : Fin n, n-3 ≤ (G.filter fun A => x ∉ A.val).card
  · have ha := cap hbig univ (by simp; omega)
    simp at ha
    have hb := cap hbig V hv
    have he : G ∩ within V = G.filter fun A => A.val ⊆ V := by
      ext A
      simp [within]
    refine ⟨⟨true,∅,G⟩,?_,?_,?_,?_,?_,?_⟩
    · simp
    · simp
    · exact subset_union_right
    · simpa [Packet.full,cover] using ha
    · simp [he]
      omega
    · simp [edgeCount]
  push Not at hbig
  obtain ⟨x,hx⟩ := hbig
  obtain ⟨A,hA⟩ := card_pos.mp (hc x)
  obtain ⟨hG,hxA⟩ := mem_filter.mp hA
  have hs := A.property
  let E := spokes x A.val
  let R := G.filter fun B => x ∉ B.val
  have hR : R.card ≤ n-4 := by unfold R;omega
  refine ⟨⟨false,E,R⟩,?_,?_,?_,?_,?_,cover_slope hxA hs hv hu⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hxi : x ≠ i := fun e => hxA (e.symm ▸ hi)
    simp [hxi]
  · exact card_image_le.trans hs.le
  · intro B hb
    by_cases hxb : x ∈ B.val
    · apply mem_union_left
      exact mem_spokes.mpr ⟨subset_univ _,hxb,fun hd => hxA ((hi hb hG hd) ▸ hxb)⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hb,hxb⟩)
  · have he : (cover univ E).card = H n - 1 := by
      unfold E
      rw [cover_count (mem_univ x) hxA,univ_inter,hs,card_univ,Fintype.card_fin]
      simp [H,show n-5-1 = n-6 by omega]
    change (cover univ E ∪ R).card ≤ H n + (n-4)
    apply (card_union_le _ _).trans
    omega
  · exact (card_le_card inter_subset_left).trans (by simpa using hR)


end K5.GraphBound
