import K5.BalanceCompact

/-! A discrete extension into the upper half of a cross-polytope.
Adjacent vertices change their threshold faces on at most twice
the ambient number of levels. -/

namespace K5.Balance

open Finset

variable {N d m : ℕ}

def face (u : Fin m → ℤ) (j : ℕ) : Face m :=
  (univ.filter fun i => (j : ℤ) < u i, univ.filter fun i => u i < -(j : ℤ))

def extVec (N : ℕ) (u : Fin d → ℤ) : Fin (d+1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) (((2*N : ℕ) : ℤ) - (Tucker.norm u : ℤ)) u

theorem valid (u : Fin d → ℤ) (j : ℕ) (hj : j ∈ range N) : Good (face (extVec N u) j) := by
  rw [mem_range] at hj
  constructor
  · refine disjoint_left.mpr fun i hi hj' => ?_
    have a : (j : ℤ) < extVec N u i := (mem_filter.mp hi).2
    have b : extVec N u i < -(j : ℤ) := (mem_filter.mp hj').2
    omega
  · by_contra! h
    have hn (i : Fin (d+1)) : (extVec N u i).natAbs ≤ j := by
      have he : i ∉ (face (extVec N u) j).1 ∪ (face (extVec N u) j).2 := by rw [h];simp
      simp only [face,mem_union,mem_filter,mem_univ,true_and] at he
      omega
    have hb : Tucker.norm u ≤ j := by
      apply Finset.sup_le_iff.mpr
      intro i _
      simpa [extVec] using hn i.succ
    have hl := hn 0
    simp only [extVec, Fin.cons_zero] at hl
    omega

theorem nested (u : Fin m → ℤ) {j k : ℕ} (h : k ≤ j) : face u j ≤ face u k := by
  constructor <;> intro i hi <;> simp only [face,mem_filter,mem_univ,true_and] at hi ⊢ <;> omega

theorem extVec_adj {u v : Fin d → ℤ} (h : ∀ i, (u i-v i).natAbs ≤ 1) :
    ∀ i, (extVec N u i - extVec N v i).natAbs ≤ 1 := by
  have h1 : Tucker.norm u ≤ Tucker.norm v + 1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    have hi : (v i).natAbs ≤ Tucker.norm v := le_sup (f := fun j => (v j).natAbs) (mem_univ i)
    have := h i
    omega
  have h2 : Tucker.norm v ≤ Tucker.norm u + 1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    have hi : (u i).natAbs ≤ Tucker.norm u := le_sup (f := fun j => (u j).natAbs) (mem_univ i)
    have := h i
    omega
  intro i
  cases i using Fin.cases with
  | zero => simp only [extVec,Fin.cons_zero];omega
  | succ j => simpa [extVec] using h j

theorem extVec_neg {u : Fin d → ℤ} (hu : ∀ i, (u i).natAbs ≤ 2*N)
    (hb : ∃ i, (u i).natAbs = 2*N) :
    extVec N (fun i => -u i) = (fun i => -extVec N u i) := by
  obtain ⟨i,hi⟩ := hb
  have he : Tucker.norm u = 2*N := by
    exact le_antisymm (Finset.sup_le_iff.mpr fun j _ => hu j)
      (hi ▸ (show (u i).natAbs ≤ Tucker.norm u from le_sup (f := fun j => (u j).natAbs) (mem_univ i)))
  have hn : Tucker.norm (fun i => -u i) = Tucker.norm u := by simp [Tucker.norm]
  funext j
  cases j using Fin.cases with
  | zero => simp [extVec,hn,he]
  | succ k => simp [extVec]

theorem face_neg (u : Fin m → ℤ) (j : ℕ) :
    face (fun i => -u i) j = (face u j).swap := by
  apply Prod.ext <;> ext i <;>
    simp only [face,Prod.snd_swap,Prod.fst_swap,mem_filter,mem_univ,true_and] <;> omega

def levels (u : Fin m → ℤ) := univ.image fun i => (u i).natAbs

theorem changed {u v : Fin m → ℤ} (h : ∀ i, (u i-v i).natAbs ≤ 1) :
    ((range N).filter fun j => face u j ≠ face v j).card ≤ 2*m := by
  have hs : ((range N).filter fun j => face u j ≠ face v j) ⊆ levels u ∪ levels v := by
    intro j hj
    by_contra hnot
    simp only [levels,mem_union,mem_image,mem_univ,true_and,not_or,not_exists] at hnot
    apply (mem_filter.mp hj).2
    apply Prod.ext <;> ext i <;>
      simp only [face,mem_filter,mem_univ,true_and] <;>
      have a := hnot.1 i <;> have b := hnot.2 i <;> have c := h i <;> omega
  have hc (x : Fin m → ℤ) : (levels x).card ≤ m :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin])
  exact (card_le_card hs).trans ((card_union_le _ _).trans (by have := hc u;have := hc v;omega))

noncomputable def total (N : ℕ) (V : Face m → Fin d → ℝ) (u : Fin m → ℤ) (i : Fin d) :=
  ∑ j ∈ range N, V (face u j) i

theorem fluctuation (V : Face m → Fin d → ℝ) {K : ℝ} (hk : 0 ≤ K)
    (hV : ∀ p i, |V p i| ≤ K) {u v : Fin m → ℤ} (h : ∀ i, (u i-v i).natAbs ≤ 1)
    (i : Fin d) : |total N V u i - total N V v i| ≤ (2*(m:ℝ))*(2*K) := by
  unfold total
  rw [← sum_sub_distrib]
  let S := (range N).filter fun j => face u j ≠ face v j
  have he : (∑ j ∈ range N, (V (face u j) i - V (face v j) i)) =
      ∑ j ∈ S, (V (face u j) i - V (face v j) i) := by
    symm
    exact sum_filter_of_ne (fun j _ hh he => hh (by rw [he,sub_self]))
  rw [he]
  have hbound (j : ℕ) : |V (face u j) i - V (face v j) i| ≤ 2*K := by
    exact (abs_sub _ _).trans (by linarith [hV (face u j) i,hV (face v j) i])
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => 2*K)
    (fun j _ => hbound j)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show S.card ≤ 2*m from changed h)

end K5.Balance
