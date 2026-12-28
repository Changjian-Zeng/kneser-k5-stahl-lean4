import K5.BalanceGrid

/-! Barycentric zero for odd vector labels on signed pairs. The only
topological input besides the discrete cubical lemma is compactness
of a finite-dimensional box of weights. -/

namespace K5

namespace Balance

open Finset

variable {d : ℕ}

noncomputable def arg (hd : 1 ≤ d) (r : Fin d → ℝ) : Fin d :=
  (exists_max_image univ r ⟨⟨0,hd⟩,mem_univ _⟩).choose

theorem arg_max (hd : 1 ≤ d) (r : Fin d → ℝ) (i : Fin d) : r i ≤ r (arg hd r) :=
  (exists_max_image univ r ⟨⟨0,hd⟩,mem_univ _⟩).choose_spec.2 i (mem_univ _)

noncomputable def pick (hd : 1 ≤ d) (r : Fin d → ℝ) := arg hd (fun i => |r i|)

noncomputable def label (hd : 1 ≤ d) (r : Fin d → ℝ) : ℤ :=
  let i := pick hd r
  if 0 < r i then (i.val : ℤ)+1 else -((i.val : ℤ)+1)

theorem label_bound (hd : 1 ≤ d) (r : Fin d → ℝ) :
    1 ≤ (label hd r).natAbs ∧ (label hd r).natAbs ≤ d := by
  have := (pick hd r).isLt
  unfold label
  dsimp only
  split <;> omega

theorem label_neg (hd : 1 ≤ d) (r s : Fin d → ℝ) (h : ∀ i, s i = -r i)
    (hn : 0 < |r (pick hd r)|) : label hd s = -label hd r := by
  have he : pick hd s = pick hd r := by simp [pick,h]
  unfold label
  dsimp only
  rw [he,h]
  split_ifs <;> first | omega | exfalso; exact (abs_pos.mp hn) (by linarith)

theorem label_opposite (hd : 1 ≤ d) (r s : Fin d → ℝ) {B : ℝ}
    (hr : B < |r (pick hd r)|) (hs : ∀ i, |r i-s i| ≤ B)
    (he : label hd r + label hd s = 0) : False := by
  unfold label at he
  dsimp only at he
  have eq : pick hd r = pick hd s := Fin.ext (by split_ifs at he <;> omega)
  rw [← eq] at he
  have h := abs_le.mp (hs (pick hd r))
  split_ifs at he <;> first | omega | rw [lt_abs] at hr; rcases hr with h'|h' <;> linarith

private theorem tucker_zero (hd : 1 ≤ d) (V : Face (d+1) → Fin d → ℝ)
    (ho : ∀ p, Good p → ∀ i, V p.swap i = -V p i) : Balanced V := by
  by_contra h
  obtain ⟨ε,hε,hsep⟩ := uniform V h
  let K : ℝ := ∑ p, ∑ i, |V p i|
  have hk : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hV (p : Face (d+1)) (i : Fin d) : |V p i| ≤ K := by
    refine (single_le_sum (f := fun j => |V p j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans ?_
    exact single_le_sum (f := fun q => ∑ j, |V q j|)
      (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _)) (mem_univ p)
  let B := (2*((d+1 : ℕ) : ℝ))*(2*K)
  have hb : 0 ≤ B := by unfold B;positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B / ε)
  have hn : 0 < N := by exact_mod_cast ((div_nonneg hb hε.le).trans_lt hN)
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  have hlarge := (div_lt_iff₀ hε).mp hN
  let f (u : Fin d → ℤ) := face (extVec N u)
  let R (u : Fin d → ℤ) := total N V (extVec N u)
  have high (u : Fin d → ℤ) : B < |R u (pick hd (R u))| := by
    have hw : hist N (f u) ∈ weights (d+1) := by
      refine hist_weights hn (f u) (valid u) ?_
      intro i _ j _
      rcases le_total j i with h | h
      · exact Or.inl (nested _ h)
      · exact Or.inr (nested _ h)
    have hu : ‖value V (hist N (f u))‖ ≤ (N:ℝ)⁻¹ * |R u (pick hd (R u))| := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
      intro i
      rw [Real.norm_eq_abs,value_hist,abs_mul,abs_of_pos (inv_pos.mpr hn')]
      exact mul_le_mul_of_nonneg_left (arg_max hd (fun j => |R u j|) i) (by positivity)
    have hl := mul_le_mul_of_nonneg_left ((hsep _ hw).trans hu) hn'.le
    rw [← mul_assoc,mul_inv_cancel₀ hn'.ne',one_mul] at hl
    exact hlarge.trans_le hl
  have hanti (u : Fin d → ℤ) (hu : ∀ i, (u i).natAbs ≤ 2*N)
      (he : ∃ i, (u i).natAbs = 2*N) : label hd (R (fun i => -u i)) = -label hd (R u) := by
    refine label_neg hd _ _ ?_ (hb.trans_lt (high u))
    intro i
    unfold R total
    rw [extVec_neg hu he,← sum_neg_distrib]
    exact sum_congr rfl fun j hj => by rw [face_neg,ho _ (valid u j hj)]
  obtain ⟨u,v,_,_,hadj,hh⟩ := Schrijver.cubical_tucker_lemma hd
    (show 1 ≤ 2*N by omega) (fun u => label hd (R u)) (fun u _ => label_bound hd _) hanti
  exact label_opposite hd _ _ (high u) (fluctuation V hk hV (extVec_adj hadj)) hh

end Balance

/-- Some chain of signed faces carries a convex combination of odd
vector labels equal to zero. The coefficients are positive on the
displayed chain. -/
theorem tucker_balance {m : ℕ} {κ : Type} [Fintype κ] (hm : 2 ≤ m)
    (hk : Fintype.card κ + 1 = m)
    (V : Finset (Fin m) → Finset (Fin m) → κ → ℝ)
    (ho : ∀ A B, Disjoint A B → (A ∪ B).Nonempty → ∀ i, V B A i = -V A B i) :
    ∃ (C : Finset (Finset (Fin m) × Finset (Fin m)))
      (w : (Finset (Fin m) × Finset (Fin m)) → ℝ),
      (∀ p ∈ C, Disjoint p.1 p.2 ∧ (p.1 ∪ p.2).Nonempty) ∧
      (∀ p ∈ C, ∀ q ∈ C, p ≤ q ∨ q ≤ p) ∧ (∀ p ∈ C, 0 < w p) ∧
      (∑ p ∈ C, w p) = 1 ∧ (∀ i, ∑ p ∈ C, w p * V p.1 p.2 i = 0) := by
  subst m
  let e := (Fintype.equivFin κ).symm
  let W : Balance.Face (Fintype.card κ+1) → Fin (Fintype.card κ) → ℝ :=
    fun p i => V p.1 p.2 (e i)
  obtain ⟨C,w,hc,hcc,hw,hs,hv⟩ := Balance.tucker_zero (by omega) W
    (fun p hp i => ho p.1 p.2 hp.1 hp.2 (e i))
  refine ⟨C,w,hc,hcc,hw,hs,fun i => ?_⟩
  obtain ⟨j,rfl⟩ := e.surjective i
  exact hv j

end K5
