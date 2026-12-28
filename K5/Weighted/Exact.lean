import K5.Weighted.Lowering

namespace K5.Stahl

variable {n t : ℕ}

theorem lower_many (hn : 10 ≤ n) (D : Vertex n → ℕ) (k : ℕ)
    (P : PaletteAssignment n t) (hp : IsWeightedColoring (fun A => D A + k) P) :
    2*k ≤ t ∧ ∃ Q : PaletteAssignment n (t-2*k), IsWeightedColoring D Q := by
  induction k generalizing t with
  | zero => exact ⟨by omega,P,hp⟩
  | succ k ih =>
    obtain ⟨h,Q,hq⟩ := lower_one hn (fun A => D A + k) P hp
    obtain ⟨hk,ex⟩ := ih Q hq
    rw [show t-2*(k+1) = t-2-2*k by omega]
    exact ⟨by omega,ex⟩

theorem base_upper (hn : 10 ≤ n) (r : ℕ) (hr : r ≤ 5) :
    ∃ P : PaletteAssignment n (n-10+2*r), IsWeightedColoring (fun _ => r) P := by
  have hp : IsWeightedColoring (fun _ : Vertex n => r + (5-r)) (fun A => A.val) :=
    ⟨fun A => A.property.trans (show 5 = r + (5-r) by omega),fun _ _ h => h⟩
  have he := (lower_many hn (fun _ => r) (5-r) _ hp).2
  rw [show n - 2*(5-r) = n-10+2*r by omega] at he
  exact he

/-- All additional point weights are paid by distinct stars. -/
theorem append_stars (D : Vertex n → ℕ) (P : PaletteAssignment n t)
    (hp : IsWeightedColoring D P) (w : PointWeight n) :
    ∃ Q : PaletteAssignment n (t + ∑ i, w i),
      IsWeightedColoring (fun A => D A + A.val.sum w) Q := by
  unfold PointWeight at w
  let T := fun i : Fin n => (Finset.univ : Finset (Fin (w i)))
  let e := Fintype.equivFinOfCardEq (α := Fin t ⊕ (Σ i : Fin n, Fin (w i)))
    (n := t + ∑ i, w i) (by simp [Fintype.card_sum,Fintype.card_sigma])
  refine ⟨fun A => ((P A).disjSum (A.val.sigma T)).map e.toEmbedding,?_,?_⟩
  · intro A
    rw [Finset.card_map,Finset.card_disjSum,hp.1,Finset.card_sigma]
    simp [T]
  · intro A B hab
    apply (Finset.disjoint_map _).mpr
    apply Finset.disjoint_left.mpr
    rintro (i | i) hi hj
    · exact Finset.disjoint_left.mp (hp.2 hab)
        (Finset.inl_mem_disjSum.mp hi) (Finset.inl_mem_disjSum.mp hj)
    · exact Finset.disjoint_left.mp hab (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp hi)).1
        (Finset.mem_sigma.mp (Finset.inr_mem_disjSum.mp hj)).1

def raised (w : PointWeight n) (q : ℕ) : PointWeight n := fun i => w i + q

theorem raised_sum (w : PointWeight n) (q : ℕ) :
    (∑ i, raised w q i) = (∑ i, w i) + n*q := by
  unfold PointWeight at w
  change (∑ i, (w i + q)) = _
  simp [Finset.sum_add_distrib]

theorem raised_demand (w : PointWeight n) (q r : ℕ) :
    weightedDemand (5*q+r) w = weightedDemand r (raised w q) := by
  funext A
  unfold PointWeight at w
  change 5*q+r + (∑ i ∈ A.val, w i) = r + ∑ i ∈ A.val, (w i + q)
  simp [Finset.sum_add_distrib,A.property]
  omega

def target (w : PointWeight n) (q r : ℕ) := (∑ i, w i) + n*q + (n-10) + 2*r

/-- No combinatorial bound, SAT result or residual hypothesis is needed. -/
theorem upper (hn : 10 ≤ n) (w : PointWeight n) (q r : ℕ) (hr : r ≤ 5) :
    ∃ P : PaletteAssignment n (target w q r),
      IsWeightedColoring (weightedDemand (5*q+r) w) P := by
  obtain ⟨P,hp⟩ := base_upper hn r hr
  have h := append_stars (fun _ => r) P hp (raised w q)
  rw [raised_sum] at h
  rw [raised_demand,show target w q r = n-10+2*r+((∑ i, w i)+n*q) by unfold target; omega]
  exact h

end K5.Stahl
