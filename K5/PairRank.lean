import K5.TripleRank

namespace K5

open TripleRank

/-- The quadratic in the binomial basis taking values 0,0,1 at 3,4,5. -/
private def quadratic (j : ℕ) : ℚ :=
  (j.choose 2 : ℚ) - 3 * (j.choose 1 : ℚ) + 6 * (j.choose 0 : ℚ)

/-- The pair-incidence bound for a 3-intersecting family of five-sets. -/
theorem pair_rank {n : ℕ} (F : ColorFamily n)
    (hi : ∀ A ∈ F, ∀ B ∈ F, 3 ≤ (A.val ∩ B.val).card) : F.card ≤ n.choose 2 := by
  have hU : ∀ A ∈ F, A.val ⊆ Finset.univ := fun A _ => Finset.subset_univ A.val
  refine le_trans (b := (Finset.univ : Finset (Fin n)).card.choose 2) ?_ (by simp)
  refine bound hU hi quadratic (by decide +kernel) ?_ ?_
  · intro i h₁ h₂
    have hcases : i = 3 ∨ i = 4 := by omega
    rcases hcases with rfl | rfl <;> decide +kernel
  · intro g hg A
    have h := moment (by decide) hU g hg A
    unfold quadratic
    simp only [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h 0 (by decide), h 1 (by decide), h 2 (by decide)]
    simp

end K5
