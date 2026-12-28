import K5.Finite

/-! # A single weight pattern at the last unit of the point bound -/

namespace K5
open Finset
open scoped Classical

def spike {n : ℕ} (x : Fin n) (U : Finset (Fin n)) : PointWeight n :=
  fun i => if i = x then 9 else if i ∈ U then 1 else 0

theorem spike_sum {n : ℕ} (x : Fin n) (U : Finset (Fin n)) (hu : U.card = 4)
    (hx : x ∉ U) : ∑ i, spike x U i = 13 := by
  have h (i : Fin n) : spike x U i = (if i = x then 9 else 0) + (if i ∈ U then 1 else 0) := by
    by_cases he : i = x <;> simp [spike,he,hx]
  simp_rw [h]
  simp [sum_add_distrib,hu]

theorem spike_shape {n : ℕ} (w : PointWeight n) (hw : ∑ i,w i = 13)
    (hs : 5 ≤ (univ.filter fun i : Fin n => w i ≠ 0).card)
    (x : Fin n) (hx : w x = 9) :
    ∃ U : Finset (Fin n), U.card = 4 ∧ x ∉ U ∧ w = spike x U := by
  let T := univ.filter fun i : Fin n => w i ≠ 0
  let U := T.erase x
  have hT : x ∈ T := mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hc : 4 ≤ U.card := by
    change 5 ≤ T.card at hs
    unfold U
    rw [card_erase_of_mem hT]
    omega
  have hxU : x ∉ U := notMem_erase _ _
  have hl : ∀ i ∈ U, 1 ≤ w i := fun i hi => Nat.one_le_iff_ne_zero.mpr
    (mem_filter.mp (mem_of_mem_erase hi)).2
  have hsum : (∑ i ∈ U, w i) = 4 := by
    have hh := sum_erase_add T (fun i => w i) hT
    have he : ∑ i ∈ T, w i = 13 := (sum_filter_of_ne (fun i _ h => h)).trans hw
    change (∑ i ∈ U,w i) + w x = _ at hh
    omega
  have hu : U.card = 4 := by
    have hh := sum_le_sum (s:=U) (f:=fun _ => 1) hl
    simp only [sum_const,smul_eq_mul,mul_one,hsum] at hh
    omega
  refine ⟨U,hu,hxU,?_⟩
  apply funext
  intro i
  by_cases hi : i = x
  · simp [spike,hi,hx]
  by_cases hv : i ∈ U
  · have hh := sum_le_sum (s:=U.erase i) (f:=fun _ => 1)
      (g:=fun j => w j) (fun j hj => hl j (mem_of_mem_erase hj))
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hv,hu] at hh
    have := sum_erase_add U (fun j => w j) hv
    have := hl i hv
    simp [spike,hi,hv]
    omega
  have hw0 : w i = 0 := by
    by_contra hh
    exact hv (mem_erase.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hh⟩⟩)
  simp [spike,hi,hv,hw0]

end K5
