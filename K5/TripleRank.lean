import K5.Core.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# A triple-incidence rank bound

For a 2-intersecting family of five-sets the triple incidence rows
are linearly independent over the rationals. The proof uses the
binomial basis of polynomials of degree at most three. It does not
assume a bound on the size of the family.
-/

namespace K5

namespace TripleRank

variable {n : ℕ} {U : Finset (Fin n)} {F : ColorFamily n}

def row (r : ℕ) (U : Finset (Fin n)) (A : ↥F) : ↥(U.powersetCard r) → ℚ :=
  fun T => if T.val ⊆ A.val.val then 1 else 0

/-- Count the `r`-subsets of a member that extend a prescribed test set. -/
private theorem extensions {r : ℕ} (B : Vertex n) (hB : B.val ⊆ U)
    (J : Finset (Fin n)) (hJ : J.card ≤ r) (a : ℚ) :
    (∑ T ∈ U.powersetCard r, if J ⊆ T ∧ T ⊆ B.val then a else 0) =
      ((5-J.card).choose (r-J.card) : ℚ) * (if J ⊆ B.val then a else 0) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have he : (U.powersetCard r).filter (fun T => J ⊆ T ∧ T ⊆ B.val) =
      (B.val.powersetCard r).filter (fun T => J ⊆ T) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.2.2,h.1.2⟩,h.2.1⟩, fun h =>
      ⟨⟨h.1.1.trans hB,h.1.2⟩,h.2,h.1.1⟩⟩
  rw [he]
  by_cases hj : J ⊆ B.val
  · rw [Finset.card_filter_powersetCard_subset J B.val r hj hJ, B.property, ite_eq_left hj]
  · have hn : (B.val.powersetCard r).filter (fun T => J ⊆ T) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T hT
      obtain ⟨ht,hjt⟩ := Finset.mem_filter.mp hT
      exact hj (hjt.trans (Finset.mem_powersetCard.mp ht).1)
    simp [hn,hj]

/-- A relation in degree `r` also annihilates all lower degrees. -/
private theorem lower {r : ℕ} (hr : r ≤ 5) (hU : ∀ A ∈ F, A.val ⊆ U) (g : ↥F → ℚ)
    (hg : (∑ B, g B • row r U B) = 0) (J : Finset (Fin n)) (hJ : J.card ≤ r) :
    (∑ B : ↥F, if J ⊆ B.val.val then g B else 0) = 0 := by
  have h0 : (∑ T ∈ U.powersetCard r, ∑ B : ↥F,
      if J ⊆ T ∧ T ⊆ B.val.val then g B else 0) = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    by_cases hj : J ⊆ T
    · have h := congrFun hg ⟨T,hT⟩
      simpa [Finset.sum_apply, Pi.smul_apply, row, hj, mul_ite] using h
    · simp [hj]
  rw [Finset.sum_comm] at h0
  have h1 : ((5-J.card).choose (r-J.card) : ℚ) *
      (∑ B : ↥F, if J ⊆ B.val.val then g B else 0) = 0 := by
    rw [Finset.mul_sum]
    refine Eq.trans ?_ h0
    exact Finset.sum_congr rfl fun B _ =>
      (extensions B.val (hU _ B.property) J hJ (g B)).symm
  apply (mul_eq_zero.mp h1).resolve_left
  exact_mod_cast (Nat.choose_pos (show r-J.card ≤ 5-J.card by omega)).ne'

theorem moment {r : ℕ} (hr : r ≤ 5) (hU : ∀ A ∈ F, A.val ⊆ U) (g : ↥F → ℚ)
    (hg : (∑ B, g B • row r U B) = 0) (A : ↥F) (i : ℕ) (hi : i ≤ r) :
    (∑ B : ↥F, (((A.val.val ∩ B.val.val).card.choose i : ℕ) : ℚ) * g B) = 0 := by
  have h0 : (∑ J ∈ A.val.val.powersetCard i, ∑ B : ↥F,
      if J ⊆ B.val.val then g B else 0) = 0 := by
    refine Finset.sum_eq_zero fun J hJ => lower hr hU g hg J ?_
    exact (Finset.mem_powersetCard.mp hJ).2.le.trans hi
  rw [Finset.sum_comm] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun B _ => ?_
  have he : (A.val.val.powersetCard i).filter (fun J => J ⊆ B.val.val) =
      (A.val.val ∩ B.val.val).powersetCard i := by
    ext J
    simp [Finset.mem_powersetCard, Finset.subset_inter_iff, and_assoc, and_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, he, Finset.card_powersetCard]

/-- The polynomial method in the binomial basis. Only its vanishing
criterion and its action on the binomial moments need specialization. -/
theorem bound {r l : ℕ} (_hU : ∀ A ∈ F, A.val ⊆ U)
    (hi : ∀ A ∈ F, ∀ B ∈ F, l ≤ (A.val ∩ B.val).card)
    (p : ℕ → ℚ) (hdiag : p 5 = 1) (hoff : ∀ i, l ≤ i → i < 5 → p i = 0)
    (hz : ∀ g : ↥F → ℚ, (∑ B, g B • row r U B) = 0 → ∀ A : ↥F,
      (∑ B : ↥F, p (A.val.val ∩ B.val.val).card * g B) = 0) :
    F.card ≤ U.card.choose r := by
  have hlin : LinearIndependent ℚ (row (F:=F) r U) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg A
    have h0 := hz g hg A
    rw [Finset.sum_eq_single A] at h0
    · rw [Finset.inter_self, A.val.property, hdiag, one_mul] at h0
      exact h0
    · intro B _ hne
      have hlow := hi A.val A.property B.val B.property
      have hhigh : (A.val.val ∩ B.val.val).card < 5 := by
        by_contra! hn
        have hA := Finset.eq_of_subset_of_card_le
          (show A.val.val ∩ B.val.val ⊆ A.val.val from Finset.inter_subset_left)
          (A.val.property.le.trans hn)
        have hB := Finset.eq_of_subset_of_card_le
          (show A.val.val ∩ B.val.val ⊆ B.val.val from Finset.inter_subset_right)
          (B.val.property.le.trans hn)
        exact hne (Subtype.ext (Subtype.ext (hB.symm.trans hA)))
      rw [hoff _ hlow hhigh,zero_mul]
    · simp
  have h := hlin.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard] at h
  exact h

/-- A cubic isolating the diagonal of the intersection matrix. -/
private def cubic (j : ℕ) : ℚ :=
  (j.choose 3 : ℚ) - 2 * (j.choose 2 : ℚ) + 3 * (j.choose 1 : ℚ) - 4 * (j.choose 0 : ℚ)

end TripleRank

open TripleRank

/-- The triple-incidence bound for a 2-intersecting family avoiding one point. -/
theorem triple_rank {n : ℕ} (F : ColorFamily n) (x : Fin n)
    (hx : ∀ A ∈ F, x ∉ A.val) (hi : ∀ A ∈ F, ∀ B ∈ F, 2 ≤ (A.val ∩ B.val).card) :
    F.card ≤ (n-1).choose 3 := by
  let U := (Finset.univ : Finset (Fin n)).erase x
  have hU : ∀ A ∈ F, A.val ⊆ U := by
    intro A hA j hj
    exact Finset.mem_erase.mpr ⟨fun he => hx A hA (he ▸ hj),Finset.mem_univ _⟩
  rw [← show U.card = n-1 by simp [U]]
  refine bound hU hi cubic (by decide +kernel) ?_ ?_
  · intro i h₁ h₂
    have hcases : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide +kernel
  · intro g hg A
    have h := moment (by decide) hU g hg A
    unfold cubic
    simp only [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
    simp

end K5
