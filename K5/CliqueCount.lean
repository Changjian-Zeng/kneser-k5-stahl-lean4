import K5.CliqueBase
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Common-neighbor counting in the complement of a family of forbidden pairs. -/

namespace K5.Clique

open Finset

variable {α : Type*} [DecidableEq α]
variable (U : Finset α) (E : Finset (Finset α))

def family (j : ℕ) := (U.powersetCard j).filter fun X => ∀ a ∈ E, ¬ a ⊆ X

def neighbors (X : Finset α) :=
  U.filter fun x => x ∉ X ∧ ∀ a ∈ E, ¬ a ⊆ insert x X

variable {U E} {j : ℕ} {X : Finset α} {x : α}

private theorem size (h : X ∈ family U E j) : X.card = j :=
  (mem_powersetCard.mp (mem_filter.mp h).1).2

private theorem grow (h : X ∈ family U E j) (hx : x ∈ neighbors U E X) :
    insert x X ∈ family U E (j+1) := by
  obtain ⟨hx,hx',hs⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx ?_,?_⟩,hs⟩
  · exact (mem_powersetCard.mp (mem_filter.mp h).1).1
  · rw [card_insert_of_notMem hx',size h]

private theorem shrink (h : X ∈ family U E (j+1)) (hx : x ∈ X) :
    X.erase x ∈ family U E j ∧ x ∈ neighbors U E (X.erase x) := by
  obtain ⟨hp,hi⟩ := mem_filter.mp h
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  refine ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans hs,?_⟩,
    fun a ha h' => hi a ha (h'.trans (erase_subset _ _))⟩,
    mem_filter.mpr ⟨hs hx,notMem_erase _ _,?_⟩⟩
  · rw [card_erase_of_mem hx,hc,Nat.add_sub_cancel]
  · rw [insert_erase hx]; exact hi

/-- Double-count the incidences, with an arbitrary weight on the smaller set. -/
private theorem flags (U : Finset α) (E : Finset (Finset α)) (j : ℕ) (f : Finset α → ℕ) :
    (∑ A ∈ family U E j, (neighbors U E A).card * f A) =
      ∑ B ∈ family U E (j+1), ∑ y ∈ B, f (B.erase y) := by
  have hw (A : Finset α) : (neighbors U E A).card * f A =
      ∑ _ ∈ neighbors U E A, f A := by simp
  simp_rw [hw]
  rw [sum_sigma' (family U E j) (neighbors U E) (fun A _ => f A),
      sum_sigma' (family U E (j+1)) (fun A => A) (fun B y => f (B.erase y))]
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩) (fun b _ => ⟨b.1.erase b.2,b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hx,hy⟩ := mem_sigma.mp ha
    exact mem_sigma.mpr ⟨grow hx hy,mem_insert_self _ _⟩
  · intro b hb
    obtain ⟨hx,hy⟩ := mem_sigma.mp hb
    exact mem_sigma.mpr (shrink hx hy)
  · rintro ⟨A,x⟩ ha
    have hx : x ∉ A := (mem_filter.mp (mem_sigma.mp ha).2).2.1
    simp only [erase_insert hx]
  · rintro ⟨B,x⟩ hb
    have hx : x ∈ B := (mem_sigma.mp hb).2
    simp only [insert_erase hx]
  · rintro ⟨A,x⟩ ha
    have hx : x ∉ A := (mem_filter.mp (mem_sigma.mp ha).2).2.1
    simp only [erase_insert hx]

private theorem degrees (U : Finset α) (E : Finset (Finset α)) (j : ℕ) :
    (∑ A ∈ family U E j, (neighbors U E A).card) = (j+1) * (family U E (j+1)).card := by
  have h := flags U E j (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  rw [h]
  calc
    _ = ∑ _ ∈ family U E (j+1), (j+1) := sum_congr rfl fun _ ha => size ha
    _ = _ := by simp [Nat.mul_comm]

/-- A point extending two distinct deletions of an independent set
extends the whole set. Any obstruction would be a forbidden pair containing
both deleted points, already inside the set. -/
private theorem two_deletions (h : ∀ a ∈ E, a.card = 2) (hi : X ∈ family U E j)
    {y z : α} (hy : y ∈ X) (hz : z ∈ X) (hne : y ≠ z)
    (ha : x ∈ neighbors U E (X.erase y)) (hb : x ∈ neighbors U E (X.erase z)) :
    x ∈ neighbors U E X := by
  obtain ⟨xu,xy,fy⟩ := mem_filter.mp ha
  obtain ⟨_,xz,fz⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨xu,?_,?_⟩
  · intro hx
    apply hne
    exact (show x = y from by by_contra ne; exact xy (mem_erase.mpr ⟨ne,hx⟩)).symm.trans
      (by by_contra ne; exact xz (mem_erase.mpr ⟨ne,hx⟩))
  · intro a ea hs
    have must {w : α} (f : ∀ a ∈ E, ¬a ⊆ insert x (X.erase w)) : w ∈ a := by
      by_contra hn
      apply f a ea
      intro i hi'
      rcases mem_insert.mp (hs hi') with rfl|hmem
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hn (e ▸ hi'),hmem⟩)
    have e : ({y,z} : Finset α) = a := eq_of_subset_of_card_le
      (insert_subset (must fy) (singleton_subset_iff.mpr (must fz)))
      (by rw [h a ea,card_pair hne])
    apply (mem_filter.mp hi).2 a ea
    rw [← e]
    exact insert_subset hy (singleton_subset_iff.mpr hz)

private theorem local_bound (h : ∀ a ∈ E, a.card = 2) (hi : X ∈ family U E (j+1)) :
    (∑ y ∈ X, (neighbors U E (X.erase y)).card) ≤ U.card + j*(neighbors U E X).card := by
  simp only [neighbors,card_filter]
  rw [sum_comm,Finset.mul_sum,show U.card = ∑ _ ∈ U, 1 by simp,← sum_add_distrib]
  refine sum_le_sum ?_
  intro x hx
  rw [← card_filter]
  by_cases ho : x ∉ X ∧ ∀ a ∈ E, ¬a ⊆ insert x X
  · rw [ite_eq_left ho]
    exact (card_filter_le _ _).trans (by rw [size hi,Nat.mul_one,Nat.add_comm])
  · rw [ite_eq_right ho,mul_zero,add_zero]
    apply card_le_one.mpr
    intro y hy z hz
    by_contra ne
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    exact ho (mem_filter.mp (two_deletions h hi hy hz ne (mem_filter.mpr ⟨hx,ey⟩)
      (mem_filter.mpr ⟨hx,ez⟩))).2

/-- A division-free recurrence between three consecutive clique counts. -/
theorem recurrence (h : ∀ a ∈ E, a.card = 2) (U : Finset α) (j : ℕ) :
    ((j+1) * (family U E (j+1)).card)^2 ≤
    (family U E j).card * (U.card * (family U E (j+1)).card +
      j*((j+2)*(family U E (j+2)).card)) := by
  have cs := sum_mul_sq_le_sq_mul_sq (family U E j)
    (fun _ => (1 : ℕ)) (fun A => (neighbors U E A).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at cs
  rw [degrees] at cs
  apply cs.trans
  apply Nat.mul_le_mul_left
  simp only [pow_two]
  rw [flags U E j (fun A => (neighbors U E A).card)]
  calc
    _ ≤ ∑ B ∈ family U E (j+1), (U.card + j*(neighbors U E B).card) :=
      sum_le_sum fun _ hb => local_bound h hb
    _ = _ := by
      rw [sum_add_distrib,← Finset.mul_sum,degrees,sum_const,nsmul_eq_mul,Nat.cast_id,
        Nat.mul_comm _ U.card]

end K5.Clique

