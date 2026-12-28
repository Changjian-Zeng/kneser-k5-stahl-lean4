import K5.Resolved

/-!
# The effect of the four-point theorem on the test interval

A failure would have at least five distinct positive weights.
Its largest entry is therefore at least four units below the total.
The test at that smaller individual bound suffices by adding stars.
-/

namespace K5

open Finset
open scoped Classical

/-- The base-demand conclusion for arbitrary weights supported on four points. -/
def FourSupport : Prop :=
  ∀ {n : ℕ}, 10 ≤ n → ∀ (w : PointWeight n),
    (Finset.univ.filter fun i : Fin n => w i ≠ 0).card ≤ 4 →
    ∀ P : PaletteAssignment n (n-9+∑ i,w i),
      Separated P → shortfall (weightedDemand 1 w) P = 0 → False

/-- At least four positive entries survive deleting any single point. -/
theorem four_other_weights {n : ℕ} (w : PointWeight n)
    (hw : 5 ≤ (univ.filter fun i : Fin n => w i ≠ 0).card) (x : Fin n) :
    w x + 4 ≤ ∑ i, w i := by
  let F := univ.filter fun i : Fin n => w i ≠ 0
  have hs : F.erase x ⊆ univ.erase x := erase_subset_erase _ (subset_univ _)
  have he : 4 ≤ (F.erase x).card := by
    change 5 ≤ F.card at hw
    by_cases h : x ∈ F
    · rw [card_erase_of_mem h]
      omega
    · rw [erase_eq_of_notMem h]
      omega
  have hl : 4 ≤ ∑ i ∈ univ.erase x, w i := by
    calc
      _ ≤ (F.erase x).card := he
      _ = ∑ _i ∈ F.erase x, 1 := by simp
      _ ≤ ∑ i ∈ F.erase x, w i := sum_le_sum fun i hi =>
        by have hii := (mem_filter.mp (mem_of_mem_erase hi)).2; omega
      _ ≤ _ := sum_le_sum_of_subset hs
  have h := sum_erase_add univ (fun i => w i) (mem_univ x)
  omega

/-- An order-dependent single test controls every admissible weight row. -/
theorem support_equivalence (h : FourSupport) :
    Full ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 60 → Test n (maxWeight n - 4) := by
  constructor
  · exact fun hf _ hn _ => hf.test (by omega) _
  intro ht n hn w q r hr h5
  refine exact_of_base (k:=9) hn (by decide) w q r hr h5 (fun _ => one_reduce hn ?_)
  intro m e h12 _ h79 _ he
  apply Credit.of_no_loss
  intro v P hv hp hz
  by_cases hm : m = 12
  · subst m
    exact Twelve.reduce small_twelve (D:=e) (by omega) v P hv hp hz
  by_cases hs : (univ.filter fun i : Fin m => v i ≠ 0).card ≤ 4
  · have H := h (show 10 ≤ m by omega) v hs
    rw [hv] at H
    exact H P hp hz
  have ha := four_other_weights v (by omega)
  have h60 : m ≤ 60 := by
    by_contra! h61
    have hmax : maxWeight m ≤ 4 := by
      have hh : ∀ j : Fin 80, 60 < j.val → maxWeight j.val ≤ 4 := by decide +kernel
      exact hh ⟨m,by omega⟩ h61
    have hc : 5 ≤ (univ.filter fun i : Fin m => v i ≠ 0).card := by omega
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun i : Fin m => v i ≠ 0).card by omega)
    have hi' := (mem_filter.mp hi).2
    have := ha i
    omega
  have hi (i : Fin m) : v i ≤ maxWeight m - 4 := by have := ha i; omega
  have := from_test (by omega) (ht m (by omega) h60) v hi P hp hz
  omega

/-- Equivalently, one may use a common multiplicity of 71. -/
theorem support_fixed_equivalence (h : FourSupport) :
    Full ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 60 → Test n 14 := by
  constructor
  · exact fun hf _ hn _ => hf.test (by omega) _
  intro ht
  apply (support_equivalence h).mpr
  intro n hn hu t P hP
  have hmax := maxWeight_le (show 12 ≤ n by omega)
  exact Test.mono (p:=maxWeight n-4) (q:=14) (ht n hn hu) (by omega) (by omega) P hP

end K5
