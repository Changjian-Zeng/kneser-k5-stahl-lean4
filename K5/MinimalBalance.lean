import K5.Generic

/-!
# Minimal positive dependencies

Starting from an arbitrary positive relation, restrict to a minimal
nonempty supporting family. A linear dependence on a proper subset
would allow a pivot eliminating at least one coefficient while
preserving all coefficients outside the subset.
-/

namespace K5

open Finset

variable {ι κ : Type} [DecidableEq ι]

private theorem balance_pivot (V : ι → κ → ℝ) {D E : Finset ι} (he : E ⊂ D)
    (u : ι → ℝ) (hu : ∀ i ∈ D, 0 < u i) (hb : ∑ i ∈ D, u i • V i = 0)
    (g : ι → ℝ) (hg : ∑ i ∈ E, g i • V i = 0) (hp : ∃ i ∈ E, 0 < g i) :
    ∃ (B : Finset ι) (w : ι → ℝ), B ⊂ D ∧ B.Nonempty ∧
      (∀ i ∈ B, 0 < w i) ∧ ∑ i ∈ B, w i • V i = 0 := by
  let G := E.filter fun i => 0 < g i
  obtain ⟨i,hi,hgi⟩ := hp
  obtain ⟨j,hj,hmin⟩ := exists_min_image G (fun i => u i / g i) ⟨i,mem_filter.mpr ⟨hi,hgi⟩⟩
  obtain ⟨hje,hgj⟩ := mem_filter.mp hj
  let δ := u j / g j
  have hδ : 0 < δ := div_pos (hu _ (he.1 hje)) hgj
  let a := fun i => if i ∈ E then g i else 0
  let w := fun i => u i - δ * a i
  have hw (k) (hk : k ∈ D) : 0 ≤ w k := by
    apply sub_nonneg.mpr
    by_cases h : k ∈ E
    · rw [show a k = g k by simp [a,h]]
      by_cases h' : 0 < g k
      · exact (le_div_iff₀ h').mp (hmin k (mem_filter.mpr ⟨h,h'⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos hδ.le (le_of_not_gt h')).trans (hu _ hk).le
    · simp [a,h,(hu _ hk).le]
  let B := D.filter fun k => 0 < w k
  have hB : B ⊂ D := by
    apply (ssubset_iff_of_subset (filter_subset _ D)).mpr
    have hj0 : w j = 0 := by simp [w,a,hje,δ,div_mul_cancel₀ _ hgj.ne']
    exact ⟨j,he.1 hje,fun hh => (mem_filter.mp hh).2.ne' hj0⟩
  obtain ⟨k,hk,hke⟩ := exists_of_ssubset he
  have hk' : k ∈ B := by
    exact mem_filter.mpr ⟨hk,by simpa [w,a,hke] using hu _ hk⟩
  refine ⟨B,w,hB,⟨k,hk'⟩,fun k h => (mem_filter.mp h).2,?_⟩
  have ha : ∑ i ∈ D, a i • V i = 0 := by
    calc
      _ = ∑ i ∈ E, a i • V i := by
        symm
        exact sum_subset he.1 fun i _ h => by simp [a,h]
      _ = ∑ i ∈ E, g i • V i := sum_congr rfl fun i h => by simp [a,h]
      _ = 0 := hg
  rw [sum_subset hB.1]
  · simp only [w,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hb,ha,smul_zero,sub_zero]
  · intro i hi hin
    have hi' : ¬ 0 < w i := fun h => hin (mem_filter.mpr ⟨hi,h⟩)
    rw [le_antisymm (le_of_not_gt hi') (hw _ hi),zero_smul]

/-- Every positive relation contains a positive relation on a minimal
family. All its proper subfamilies are independent. -/
theorem minimal_balance (V : ι → κ → ℝ) (C : Finset ι) (hc : C.Nonempty)
    (w : ι → ℝ) (hw : ∀ i ∈ C, 0 < w i) (hb : ∑ i ∈ C, w i • V i = 0) :
    ∃ (D : Finset ι) (u : ι → ℝ), D ⊆ C ∧ D.Nonempty ∧
      (∀ i ∈ D, 0 < u i) ∧ (∑ i ∈ D, u i • V i = 0) ∧
      (∀ E : Finset ι, E ⊂ D → LinearIndependent ℝ (fun i : ↥E => V i.val)) := by
  classical
  let T := C.powerset.filter fun D => D.Nonempty ∧
    ∃ u : ι → ℝ, (∀ i ∈ D, 0 < u i) ∧ ∑ i ∈ D, u i • V i = 0
  have ht : C ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hc,w,hw,hb⟩
  obtain ⟨D,hD,hmin⟩ := exists_min_image T Finset.card ⟨C,ht⟩
  obtain ⟨hsub,hn,u,hu,hzero⟩ := mem_filter.mp hD
  have hd := mem_powerset.mp hsub
  refine ⟨D,u,hd,hn,hu,hzero,?_⟩
  intro E he
  have imposs (g : ι → ℝ) (hg : ∑ i ∈ E, g i • V i = 0) (hp : ∃ i ∈ E, 0 < g i) : False := by
    obtain ⟨B,v,hB,hBn,hv,hv0⟩ := balance_pivot V he u hu hzero g hg hp
    have hbt : B ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (hB.1.trans hd),hBn,v,hv,hv0⟩
    exact (Nat.not_le_of_lt (card_lt_card hB)) (hmin B hbt)
  change LinearIndepOn ℝ V ↑E
  apply linearIndepOn_finset_iff.mpr
  intro g hg i hi
  by_contra hg'
  rcases lt_or_gt_of_ne hg' with h | h
  · apply imposs (fun j => -g j) _ ⟨i,hi,neg_pos.mpr h⟩
    simp [sum_neg_distrib,hg]
  · exact imposs g hg ⟨i,hi,h⟩

end K5
