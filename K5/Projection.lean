import K5.Core.Basic
import Mathlib.Tactic.Linarith

/-! Projection for four marked points. Each color witnessed outside
the marked points occurs on at most five singleton supports. Counting
these incidences leaves an unused coordinate for the projection. -/

namespace K5

open Finset

namespace Project

variable {m t D : ℕ}

/-- Colors seen on one or more unmarked vertices. -/
def seen (actual : Finset (Fin m) → Finset (Fin t)) : Finset (Fin t) :=
  univ.biUnion actual

theorem room (hm : 6 ≤ m) (ht : t = m + D - 5)
    (S actual : Finset (Fin m) → Finset (Fin t))
    (hsep : ∀ {X Y}, Disjoint X Y → Disjoint (actual X) (S Y))
    (hs : ∀ {X : Finset (Fin m)}, X.card = 1 → D+1 ≤ (S X).card)
    (hw : ∀ X c, c ∈ actual X → ∃ Y : Finset (Fin m), Y.card = 5 ∧ c ∈ actual Y) :
    (seen actual).card < m-1 := by
  let occ (c : Fin t) := univ.filter fun i : Fin m => c ∈ S {i}
  let A := seen actual
  have hbound (c : Fin t) (hc : c ∈ A) : (occ c).card ≤ 5 := by
    obtain ⟨X,_,hx⟩ := mem_biUnion.mp hc
    obtain ⟨Y,hy,hcy⟩ := hw X c hx
    refine (card_le_card (show occ c ⊆ Y from ?_)).trans hy.le
    intro i hi
    by_contra hnot
    have hd : Disjoint Y {i} := disjoint_singleton_right.mpr hnot
    exact disjoint_left.mp (hsep hd) hcy (mem_filter.mp hi).2
  have hsum : (∑ c, (occ c).card) = ∑ i : Fin m, (S {i}).card := by
    unfold occ
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp
  have h1 : m * (D+1) ≤ ∑ i : Fin m, (S {i}).card := by
    simpa using sum_le_sum (s := univ) (g := fun i : Fin m => (S {i}).card)
      (f := fun _ => D+1) (fun i _ => hs (X := {i}) (card_singleton _))
  rw [← hsum,← sum_add_sum_compl A] at h1
  have h2 : (∑ c ∈ A, (occ c).card) ≤ A.card * 5 := by
    simpa using sum_le_sum hbound
  have h3 : (∑ c ∈ Aᶜ, (occ c).card) ≤ (t-A.card)*m := by
    have hg (c : Fin t) (_ : c ∈ Aᶜ) : (occ c).card ≤ m :=
      (card_le_univ _).trans (Fintype.card_fin m).le
    simpa [card_compl] using sum_le_sum hg
  have h4 := h1.trans (Nat.add_le_add h2 h3)
  have hle : A.card ≤ t := (card_le_univ _).trans (Fintype.card_fin t).le
  by_contra! h
  change m-1 ≤ A.card at h
  have he : m ≤ A.card+1 := by omega
  have hta : t-A.card + A.card + 5 = m+D := by omega
  have h5 := Nat.mul_le_mul_right (m-5) he
  have h6 : m-5+5 = m := by omega
  nlinarith [congrArg (· * m) hta,congrArg (· * m) h6,congrArg (· * A.card) h6]

end Project

/-- Collapse the excess coordinates to one unused retained color.
No actual color changes its fiber, and at most D−4 elements of
any support are lost in passing to its image. -/
theorem projection {m t D : ℕ} (hm : 6 ≤ m) (ht : t = m + D - 5) (hd : 4 ≤ D)
    (S actual : Finset (Fin m) → Finset (Fin t))
    (hsep : ∀ {X Y}, Disjoint X Y → Disjoint (actual X) (S Y))
    (hs : ∀ {X : Finset (Fin m)}, X.card = 1 → D+1 ≤ (S X).card)
    (hw : ∀ X c, c ∈ actual X → ∃ Y : Finset (Fin m), Y.card = 5 ∧ c ∈ actual Y) :
    ∃ π : Fin t → Fin (m-1),
      (∀ X c, c ∈ actual X → ∀ z, π z = π c → z = c) ∧
      (∀ U : Finset (Fin t), U.card ≤ (U.image π).card + (D-4)) := by
  let A := Project.seen actual
  have ha : A.card < m-1 := Project.room hm ht S actual hsep hs hw
  obtain ⟨Y,hAY,hy⟩ := exists_superset_card_eq ha.le
    (show m-1 ≤ Fintype.card (Fin t) by rw [Fintype.card_fin]; omega)
  obtain ⟨u,huy,hua⟩ := exists_mem_notMem_of_card_lt_card (show A.card < Y.card by omega)
  let e := equivFinOfCardEq hy
  let π : Fin t → Fin (m-1) := fun c => if h : c ∈ Y then e ⟨c,h⟩ else e ⟨u,huy⟩
  have he {c : Fin t} (hc : c ∈ Y) : π c = e ⟨c,hc⟩ := dite_eq_left hc
  have hi {c z : Fin t} (hc : c ∈ Y) (hz : z ∈ Y) (h : π z = π c) : z = c := by
    rw [he hc,he hz] at h
    exact congrArg Subtype.val (e.injective h)
  refine ⟨π,?_,?_⟩
  · intro X c hc z h
    have hca : c ∈ A := mem_biUnion.mpr ⟨X,mem_univ _,hc⟩
    by_cases hz : z ∈ Y
    · exact hi (hAY hca) hz h
    · have hzu : π z = π u := by rw [he huy]; exact dite_eq_right hz
      exact (hua ((hi (hAY hca) huy (hzu.symm.trans h)).symm ▸ hca)).elim
  · intro U
    have hs : ((U ∩ Y).image π).card = (U ∩ Y).card :=
      card_image_of_injOn fun _ hx _ hy h => hi (mem_inter.mp hy).2 (mem_inter.mp hx).2 h
    have hc := card_le_card (image_mono (show U ∩ Y ⊆ U from inter_subset_left) (f := π))
    rw [hs] at hc
    have hl := card_union_add_card_inter U Y
    have hu := card_le_univ (U ∪ Y)
    rw [Fintype.card_fin] at hu
    omega

end K5
