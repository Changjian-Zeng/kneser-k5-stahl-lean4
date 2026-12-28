import K5.Weighted.Shortfall

/-! # Incidences through a distinguished point -/

namespace K5

open Finset

variable {n : ℕ}

private def through (x : Fin n) : ColorFamily n :=
  univ.filter fun A => x ∈ A.val

private theorem through_card (x : Fin n) : (through x).card = (n-1).choose 4 := by
  rw [← incidenceCount_eq_choose x]
  simp [incidenceCount,through]

private theorem pair_card (x y : Fin n) (hne : y ≠ x) :
    ((through x).filter fun A => y ∈ A.val).card = (n-2).choose 3 := by
  let B := ({y,x} : Finset (Fin n))
  have hb : B.card = 2 := by simp [B,hne]
  have he : ((through x).filter fun A => y ∈ A.val).image Subtype.val =
      (univ.powersetCard 5).filter fun T => B ⊆ T := by
    ext T
    simp [through,B,mem_powersetCard,insert_subset_iff,singleton_subset_iff,and_comm,and_assoc]
  rw [← card_image_of_injective _ Subtype.val_injective,he,
    card_filter_powersetCard_subset B univ 5 (subset_univ B) (by omega)]
  simp [hb]

private theorem through_demand {d : ℕ} (w : PointWeight n) (hw : (∑ i,w i) = d)
    (x : Fin n) :
    (∑ A ∈ through x, weightedDemand 1 w A) =
      (1+w x)*(n-1).choose 4 + (d-w x)*(n-2).choose 3 := by
  unfold PointWeight at w
  have hs : (∑ i ∈ univ.erase x, w i) = d-w x := by
    have := sum_erase_add univ w (mem_univ x)
    omega
  have hA (A : Vertex n) (ha : A ∈ through x) :
      weightedDemand 1 w A = (1+w x) +
        ∑ y ∈ univ.erase x, if y ∈ A.val then w y else 0 := by
    have hx := (mem_filter.mp ha).2
    have h := sum_erase_add univ (fun y => if y ∈ A.val then w y else 0) (mem_univ x)
    simp only [hx,↓reduceIte] at h
    rw [show (∑ y, if y ∈ A.val then w y else 0) = A.val.sum w by simp] at h
    unfold weightedDemand
    omega
  rw [sum_congr rfl hA,sum_add_distrib,sum_comm,sum_const,through_card,← hs,sum_mul]
  congr 1
  · simp [Nat.mul_comm]
  · refine sum_congr rfl fun y hy => ?_
    rw [← sum_filter,sum_const,pair_card x y (mem_erase.mp hy).1]
    simp [Nat.mul_comm]

/-- Each colour occurrence through `x` pays for one unit of its local demand. -/
theorem point_required {n d t : ℕ} (_hn : 13 ≤ n) (w : PointWeight n)
    (P : PaletteAssignment n t) (hw : (∑ i,w i)=d)
    (hz : shortfall (weightedDemand 1 w) P = 0) (x : Fin n) :
    (1+w x)*(n-1).choose 4 + (d-w x)*(n-2).choose 3 ≤
      ∑ c, ((colorClass P c).filter fun A => x ∈ A.val).card := by
  rw [← through_demand w hw x]
  calc
    _ ≤ ∑ A ∈ through x, (P A).card := by
      apply sum_le_sum
      intro A _
      have hs := single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
        (fun _ _ => Nat.zero_le _) (mem_univ A)
      unfold shortfall at hz
      omega
    _ = ∑ A ∈ through x, ∑ c, if c ∈ P A then 1 else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [← card_filter]
      congr 1
      ext A
      simp [through,colorClass,and_comm]

/-- A class contributes through `x` only on pairs through `x,y` and on
the exceptions to the star at `y`. -/
theorem point_incidence {n : ℕ} (_hn : 13 ≤ n) (G : ColorFamily n)
    (x y : Fin n) (hne : y ≠ x) :
    (G.filter fun A => x ∈ A.val).card ≤
      (n-2).choose 3 + (G.filter fun A => y ∉ A.val).card := by
  rw [← pair_card x y hne,← card_filter_add_card_filter_not (s := G.filter fun A => x ∈ A.val)
    (fun A => y ∈ A.val)]
  apply Nat.add_le_add
  · apply card_le_card
    intro A ha
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,h'⟩
  · apply card_le_card
    intro A ha
    obtain ⟨h,h'⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,h'⟩

end K5
