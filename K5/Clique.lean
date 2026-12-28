import K5.CliqueCount

/-! Lower bounds for the number of independent sets using integer arithmetic. -/

namespace K5

open Finset

namespace Clique

/-- The induction step for the average number of common neighbors,
with all denominators cleared. Here `A`, `B` and `C` are consecutive counts,
and `d` is the number of points plus twice the edge budget. -/
private theorem step {v d j A B C : ℕ} (hj : 0 < j)
    (ih : v^2 * A ≤ j*d*A + v*((j+1)*B))
    (cs : ((j+1)*B)^2 ≤ A*(v*B + j*((j+2)*C))) :
    v^2 * B ≤ (j+1)*d*B + v*((j+2)*C) := by
  rcases Nat.eq_zero_or_pos A with ha|ha
  · have hb : B = 0 := by simpa [ha] using cs
    simp [hb]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hj ha)
  apply Nat.le_of_add_le_add_left (a := v^2*A*B)
  calc
    _ = v^2*A*((j+1)*B) := by ring
    _ ≤ (j*d*A + v*((j+1)*B))*((j+1)*B) := Nat.mul_le_mul_right _ ih
    _ = j*d*A*((j+1)*B) + v*((j+1)*B)^2 := by ring
    _ ≤ j*d*A*((j+1)*B) + v*(A*(v*B + j*((j+2)*C))) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ cs) _
    _ = _ := by ring

variable {α : Type*} [DecidableEq α] {U : Finset α} {E : Finset (Finset α)} {e : ℕ}

private theorem small (h : ∀ a ∈ E, a.card = 2) (U : Finset α) {j : ℕ} (hj : j < 2) :
    (family U E j).card = U.card.choose j := by
  unfold family
  rw [filter_true_of_mem,card_powersetCard]
  intro X hx a ha hs
  have := card_le_card hs
  rw [h a ha,(mem_powersetCard.mp hx).2] at this
  omega

private theorem pairs (h : ∀ a ∈ E, a.card = 2)
    (he : (E.filter fun a => a ⊆ U).card ≤ e) :
    U.card^2 ≤ U.card + 2*e + 2*(family U E 2).card := by
  have hh := card_filter_add_card_filter_not (s := U.powersetCard 2)
    (fun X => ∀ a ∈ E, ¬a ⊆ X)
  have hs : ((U.powersetCard 2).filter fun X => ¬∀ a ∈ E, ¬a ⊆ X) ⊆
      E.filter fun a => a ⊆ U := by
    intro X hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    push Not at hn
    obtain ⟨a,ha,hs⟩ := hn
    obtain ⟨hu,hx⟩ := mem_powersetCard.mp hx
    have eq := eq_of_subset_of_card_le hs (show X.card ≤ a.card by rw [hx,h a ha])
    exact mem_filter.mpr ⟨eq ▸ ha,hu⟩
  have hb := (card_le_card hs).trans he
  rw [card_powersetCard] at hh
  have ec := Nat.choose_succ_right_eq U.card 1
  rw [Nat.choose_one_right,Nat.mul_sub_left_distrib,mul_one,show (1:ℕ)+1=2 by rfl] at ec
  unfold family
  rw [pow_two]
  omega

private theorem average (h : ∀ a ∈ E, a.card = 2)
    (he : (E.filter fun a => a ⊆ U).card ≤ e) (j : ℕ) :
    U.card^2*(family U E j).card ≤
      j*(U.card+2*e)*(family U E j).card + U.card*((j+1)*(family U E (j+1)).card) := by
  induction j with
  | zero =>
    rw [small h U (by decide : 0 < 2),small h U (by decide : 1 < 2)]
    simp [pow_two]
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with hj|hj
    · subst j
      rw [small h U (by decide : 1 < 2)]
      rw [Nat.choose_one_right]
      calc
        _ ≤ (U.card + 2*e + 2*(family U E 2).card)*U.card := Nat.mul_le_mul_right _ (pairs h he)
        _ = _ := by ring
    · exact step hj ih (recurrence h U j)

/-- The product inequality for independent sets of arbitrary cardinality.
Natural subtraction makes the estimate vacuous when a factor vanishes. -/
theorem product (h : ∀ a ∈ E, a.card = 2)
    (he : (E.filter fun a => a ⊆ U).card ≤ e) (j : ℕ) :
    (∏ i ∈ range j, (U.card^2 - i*(U.card+2*e))) ≤
      j.factorial * U.card^j * (family U E j).card := by
  induction j with
  | zero => rw [small h U (by decide : 0 < 2)]; simp
  | succ j ih =>
    have hstep : (U.card^2 - j*(U.card+2*e))*(family U E j).card ≤
        U.card*((j+1)*(family U E (j+1)).card) := by
      rw [Nat.sub_mul,Nat.sub_le_iff_le_add,add_comm]
      exact average h he j
    rw [prod_range_succ,Nat.factorial_succ,pow_succ]
    calc
      _ ≤ j.factorial * U.card^j * (family U E j).card *
          (U.card^2 - j*(U.card+2*e)) := Nat.mul_le_mul_right _ ih
      _ = j.factorial * U.card^j * ((U.card^2 - j*(U.card+2*e))*(family U E j).card) := by
        rw [mul_assoc,mul_comm (family U E j).card]
      _ ≤ j.factorial * U.card^j * (U.card*((j+1)*(family U E (j+1)).card)) :=
        Nat.mul_le_mul_left _ hstep
      _ = _ := by ring

end Clique

/-- At least `J` independent five-sets remain. Only forbidden edges contained
in the ground set `U` count against the edge budget. -/
theorem indep_five {α : Type*} [DecidableEq α] (U : Finset α) (E : Finset (Finset α))
    {e : ℕ} (h : ∀ a ∈ E, a.card = 2) (he : (E.filter fun a => a ⊆ U).card ≤ e) :
    J U.card e ≤ ((U.powersetCard 5).filter fun X => ∀ a ∈ E, ¬ a ⊆ X).card := by
  unfold J
  rcases Nat.eq_zero_or_pos U.card with hv|hv
  · simp [hv]
  rw [Nat.div_le_iff_le_mul (Nat.mul_pos (by decide) (Nat.pow_pos hv))]
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  rw [mul_comm _ (120 * U.card^5)]
  exact Clique.product h he 5

end K5

