import K5.MatchBase

/-! Pair selection for the thirteen-point transversal template. The counts
are over ordered pairs, and there is no need to pad a short list of marks. -/

namespace K5.Prefix

open Finset

private theorem degree_aggregate (R : ColorFamily 13) (J : Finset (Fin 13)) :
    (∑ x ∈ J, deg R x) = ∑ A ∈ R, (J ∩ A.val).card := by
  simp only [deg,card_filter]
  rw [sum_comm]
  simp only [← card_filter,filter_mem_eq_inter]

private theorem degree_total (R : ColorFamily 13) :
    (∑ x, deg R x) = 5 * R.card := by
  rw [degree_aggregate]
  simp [fun A : Vertex 13 => A.property,Nat.mul_comm]

private theorem codegree_aggregate (R : ColorFamily 13) (J : Finset (Fin 13)) (x : Fin 13) :
    (∑ y ∈ J, codeg R x y) = ∑ A ∈ R with x ∈ A.val, (J ∩ A.val).card := by
  have h := degree_aggregate (R.filter fun A => x ∈ A.val) J
  simpa only [deg,codeg,filter_filter] using h

private theorem codegree_total (R : ColorFamily 13) (x : Fin 13) :
    (∑ y, codeg R x y) = 5 * deg R x := by
  rw [codegree_aggregate]
  simp [deg,fun A : Vertex 13 => A.property,Nat.mul_comm]

private theorem diagonal (R : ColorFamily 13) (x : Fin 13) : codeg R x x = deg R x := by
  simp [codeg,deg]

private theorem codegree_square (R : ColorFamily 13) (J : Finset (Fin 13)) :
    (∑ x ∈ J, ∑ y ∈ J, codeg R x y) = ∑ A ∈ R, (J ∩ A.val).card^2 := by
  simp_rw [codegree_aggregate,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,Nat.cast_id,pow_two]

private def excess (R : ColorFamily 13) (x y : Fin 13) :=
  R.card + deg R x + deg R y - (29 + 3*codeg R x y)

/-- If every ordered pair fails the strict threshold, each row has a
precisely determined total excess. -/
private theorem row (R : ColorFamily 13)
    (h : ∀ x y, x ≠ y → 29 + 3*codeg R x y ≤ R.card + deg R x + deg R y) (x : Fin 13) :
    348 + deg R x + (∑ y ∈ univ.erase x, excess R x y) = 17*R.card := by
  have he : (∑ y ∈ univ.erase x, (29 + 3*codeg R x y + excess R x y)) =
      ∑ y ∈ univ.erase x, (R.card + deg R x + deg R y) := by
    apply sum_congr rfl
    intro y hy
    exact Nat.add_sub_of_le (h x y (mem_erase.mp hy).1.symm)
  have hu := sum_erase_add univ (deg R) (mem_univ x)
  have hv := sum_erase_add univ (codeg R x) (mem_univ x)
  rw [degree_total] at hu
  rw [codegree_total,diagonal] at hv
  have hc : (univ.erase x).card = 12 := by simp
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,hc,nsmul_eq_mul,Nat.cast_id] at he
  omega

theorem pair21 (R : ColorFamily 13) (hr : R.card ≤ 21) :
    ∃ x y : Fin 13, x ≠ y ∧ 8*(R.card + deg R x + deg R y) < 231 + 8*3*codeg R x y := by
  by_contra! hn
  have h (x y : Fin 13) (hxy : x ≠ y) : 29 + 3*codeg R x y ≤ R.card + deg R x + deg R y := by
    have := hn x y hxy
    omega
  have rows := row R h
  have he : R.card = 21 := by have := rows 0; omega
  have hx : ∃ x, 9 ≤ deg R x := by
    by_contra! hh
    have hle := sum_le_sum (s := univ) (g := fun _ => 8)
      (fun x _ => Nat.le_of_lt_succ (hh x))
    rw [degree_total,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_id] at hle
    omega
  obtain ⟨x,hx⟩ := hx
  have hrow := rows x
  have hd : deg R x = 9 := by omega
  have hz : (∑ y ∈ univ.erase x, excess R x y) = 0 := by omega
  have residue (y : Fin 13) (hy : y ≠ x) : deg R y + 1 = 3*codeg R x y := by
    have := sum_eq_zero_iff.mp hz y (mem_erase.mpr ⟨hy,mem_univ _⟩)
    unfold excess at this
    have := h x y hy.symm
    omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (univ.erase x).card by simp)
  have hyx := (mem_erase.mp hy).1
  have hsub : (univ.erase y).erase x ⊆ univ.erase y := erase_subset _ _
  have hpos : ∀ z ∈ (univ.erase y).erase x, 1 ≤ excess R y z := by
    intro z hz
    obtain ⟨hzx,hz⟩ := mem_erase.mp hz
    have hzy := (mem_erase.mp hz).1
    have := residue y hyx
    have := residue z hzx
    have := h y z hzy.symm
    unfold excess
    omega
  have hsum := (sum_le_sum hpos).trans (sum_le_sum_of_subset hsub)
  have hc : ((univ.erase y).erase x).card = 11 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyx.symm,mem_univ _⟩)]
    simp
  rw [sum_const,nsmul_eq_mul,hc,Nat.cast_id] at hsum
  have := rows y
  omega

/-- Summing over the twelve ordered pairs in a specified four-set.
A mark meeting it in `j` points contributes at most eighteen units. -/
theorem pair19 (J : Finset (Fin 13)) (hj : J.card = 4) (R : ColorFamily 13)
    (hr : R.card ≤ 19) :
    ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ 8*(R.card + deg R x + deg R y) < 231 + 8*3*codeg R x y := by
  by_contra! hn
  have rowJ (x : Fin 13) (hx : x ∈ J) :
      3*29 + 3*(∑ y ∈ J, codeg R x y) ≤
        3*R.card + 5*deg R x + ∑ y ∈ J, deg R y := by
    have hrow : (∑ y ∈ J.erase x, (29 + 3*codeg R x y)) ≤
        ∑ y ∈ J.erase x, (R.card + deg R x + deg R y) := by
      apply sum_le_sum
      intro y hy
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      have := hn x hx y hy hne.symm
      omega
    have hu := sum_erase_add J (deg R) hx
    have hv := sum_erase_add J (codeg R x) hx
    rw [diagonal] at hv
    have hc : (J.erase x).card = 3 := by rw [card_erase_of_mem hx,hj]
    simp only [sum_add_distrib,← Finset.mul_sum,sum_const,hc,nsmul_eq_mul,Nat.cast_id] at hrow
    omega
  have hs := sum_le_sum rowJ
  rw [sum_add_distrib,sum_const,← Finset.mul_sum,codegree_square,sum_add_distrib,
    sum_add_distrib,sum_const,← Finset.mul_sum,sum_const,hj] at hs
  simp only [nsmul_eq_mul,Nat.cast_id,degree_aggregate] at hs
  have per (A : Vertex 13) (_ : A ∈ R) :
      9*(J ∩ A.val).card ≤ 6 + 3*(J ∩ A.val).card^2 := by
    have hle := (card_le_card (show J ∩ A.val ⊆ J from inter_subset_left)).trans hj.le
    have hx : (J ∩ A.val).card = 0 ∨ (J ∩ A.val).card = 1 ∨ (J ∩ A.val).card = 2 ∨
        (J ∩ A.val).card = 3 ∨ (J ∩ A.val).card = 4 := by omega
    rcases hx with e|e|e|e|e <;> rw [e] <;> decide
  have hp := sum_le_sum per
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← Finset.mul_sum] at hp
  omega

end K5.Prefix

