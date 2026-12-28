import K5.Pattern
import Mathlib.Combinatorics.Hall.Finite

namespace K5.Pattern
open Finset
variable {m t : ℕ}

abbrev Side (m : ℕ) := Finset (Fin m)
abbrev Flags (m : ℕ) := Finset (Side m)

structure Opposed (X Y : Flags m) : Prop where
  sizeX : ∀ x ∈ X, 2 ≤ x.card ∧ x.card ≤ 4
  sizeY : ∀ y ∈ Y, 2 ≤ y.card ∧ y.card ≤ 4
  linX : ∀ x ∈ X, ∀ y ∈ X, x ⊆ y ∨ y ⊆ x
  linY : ∀ x ∈ Y, ∀ y ∈ Y, x ⊆ y ∨ y ⊆ x
  cross : ∀ x ∈ X, ∀ y ∈ Y, Disjoint x y

def Special (p : Pattern m t) (X Y : Flags m) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, x.card = 4 ∧ y.card = 4 ∧ (p.S x ∪ p.S y).card = 5

def Hall {ι : Type} (s : ι → Finset (Fin t)) (J : Finset ι) : Prop :=
  ∀ U ⊆ J, U.card ≤ (U.biUnion s).card

theorem Hall.matching {ι : Type} {s : ι → Finset (Fin t)} {J : Finset ι}
    (h : Hall s J) : ∃ f : ↥J ↪ Fin t, ∀ j, f j ∈ s j.val := by
  classical
  suffices hh : ∀ B : Finset ↥J, B.card ≤ (B.biUnion fun j => s j.val).card by
    obtain ⟨f,hf,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hh
    exact ⟨⟨f,hf⟩,he⟩
  intro B
  have hs : B.image Subtype.val ⊆ J := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact j.property
  have hh := h _ hs
  rwa [card_image_of_injective _ Subtype.val_injective, image_biUnion] at hh

theorem Opposed.separate {X Y : Flags m} (h : Opposed X Y) : Disjoint X Y := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have e := disjoint_self.mp (h.cross x hx x hy)
  have := (h.sizeX x hx).1
  simp [e] at this

private theorem length_bound {X : Flags m}
    (hs : ∀ x ∈ X, 2 ≤ x.card ∧ x.card ≤ 4)
    (hc : ∀ x ∈ X, ∀ y ∈ X, x ⊆ y ∨ y ⊆ x) :
    X.card ≤ 3 ∧ (2 ≤ X.card → ∃ x ∈ X, 3 ≤ x.card) ∧
    (3 ≤ X.card → ∃ x ∈ X, x.card = 4) := by
  have he : (X.image Finset.card).card = X.card := by
    apply card_image_of_injOn
    intro a ha b hb hab
    exact (hc a ha b hb).elim (fun h => eq_of_subset_of_card_le h (ge_of_eq hab))
      (fun h => (eq_of_subset_of_card_le h (le_of_eq hab)).symm)
  have count (k : ℕ) (h : ∀ x ∈ X, x.card ≤ k) : X.card ≤ k+1-2 := by
    have sub : X.image Finset.card ⊆ Finset.Icc 2 k := by
      intro i hi
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨(hs x hx).1,h x hx⟩
    have := card_le_card sub
    rwa [he,Nat.card_Icc] at this
  refine ⟨count 4 (fun x hx => (hs x hx).2),?_,?_⟩
  · intro h
    by_contra! hn
    have := count 2 (fun x hx => Nat.le_of_lt_succ (hn x hx))
    omega
  · intro h
    by_contra! hn
    have := count 3 (fun x hx => by have := hs x hx; have := hn x hx; omega)
    omega

/-- Every ordinary pair of chains has distinct representatives. -/
theorem hall_ordinary (p : Pattern m t) {X Y : Flags m} (h : Opposed X Y)
    (he : ¬ Special p X Y) : Hall p.S (X ∪ Y) := by
  intro U hu
  let A := U ∩ X
  let B := U ∩ Y
  have ha : A ⊆ X := inter_subset_right
  have hb : B ⊆ Y := inter_subset_right
  have hs : U.card ≤ A.card + B.card := by
    have sub : U ⊆ A ∪ B := fun z hz => (mem_union.mp (hu hz)).elim
      (fun hx => mem_union_left _ (mem_inter.mpr ⟨hz,hx⟩))
      (fun hy => mem_union_right _ (mem_inter.mpr ⟨hz,hy⟩))
    exact (card_le_card sub).trans (card_union_le _ _)
  obtain ⟨h1,h2,h3⟩ := length_bound (X:=A) (fun x hx => h.sizeX x (ha hx))
    (fun x hx y hy => h.linX x (ha hx) y (ha hy))
  obtain ⟨k1,k2,k3⟩ := length_bound (X:=B) (fun y hy => h.sizeY y (hb hy))
    (fun x hx y hy => h.linY x (hb hx) y (hb hy))
  have sub {x y : Side m} (hx : x ∈ A) (hy : y ∈ B) :
      p.S x ∪ p.S y ⊆ U.biUnion p.S := union_subset
    (subset_biUnion_of_mem p.S (mem_inter.mp hx).1)
    (subset_biUnion_of_mem p.S (mem_inter.mp hy).1)
  by_cases h6 : 6 ≤ U.card
  · obtain ⟨x,hx,ex⟩ := h3 (by omega)
    obtain ⟨y,hy,ey⟩ := k3 (by omega)
    have hh := p.five (h.cross _ (ha hx) _ (hb hy)) (by omega) ey.ge
    have ne : (p.S x ∪ p.S y).card ≠ 5 := fun e => he ⟨x,ha hx,y,hb hy,ex,ey,e⟩
    exact le_trans (by omega) (card_le_card (sub hx hy))
  by_cases h5 : 5 ≤ U.card
  · by_cases k : 3 ≤ B.card
    · obtain ⟨x,hx,ex⟩ := h2 (by omega)
      obtain ⟨y,hy,ey⟩ := k3 k
      exact le_trans (by omega : U.card ≤ 5)
        ((p.five (h.cross _ (ha hx) _ (hb hy)) ex ey.ge).trans (card_le_card (sub hx hy)))
    · obtain ⟨x,hx,ex⟩ := h3 (by omega)
      obtain ⟨y,hy,ey⟩ := k2 (by omega)
      have hh := p.five (h.cross _ (ha hx) _ (hb hy)).symm ey ex.ge
      rw [union_comm] at hh
      exact le_trans (by omega : U.card ≤ 5) (hh.trans (card_le_card (sub hx hy)))
  by_cases hz : U.card = 0
  · omega
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  have hc := (mem_union.mp (hu hx)).elim (h.sizeX x) (h.sizeY x)
  exact le_trans (by omega : U.card ≤ 4)
    ((p.four hc.1).trans (card_le_card (subset_biUnion_of_mem p.S hx)))

end K5.Pattern
