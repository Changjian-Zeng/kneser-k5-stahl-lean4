import K5.Core.Basic

/-! Two successive prefixes of a minimum-diversity ordering on twelve points. -/

namespace K5.Twelve

open Finset

def price (a : ℕ) := if 9 ≤ a then 28 else if 8 ≤ a then 23 else if 3 ≤ a then 14
  else if 2 ≤ a then 9 else 0

private theorem price_mono {a b : ℕ} (h : a ≤ b) : price a ≤ price b := by
  unfold price
  split_ifs <;> omega

private theorem price_ge {a : ℕ} (h : 3 ≤ a) : 14 ≤ price a := by
  unfold price
  split_ifs <;> omega

private theorem small_price {a : ℕ} (h : price a ≤ 16) : 3*a ≤ 3 + 2*price a := by
  unfold price at *
  split_ifs at * <;> omega

variable {D t : ℕ}

theorem budget (ht : t = D+3) (hd : 4 ≤ D) (a : Fin t → ℕ)
    (hcost : (∑ c, price (a c)) + 14*D ≤ 156)
    (hD : ∀ H : Finset (Fin t), H.card = D → 22 ≤ ∑ c ∈ H, a c)
    (hD1 : ∀ H : Finset (Fin t), H.card = D+1 →
      42 ≤ ∑ c ∈ H, a c ∧ ((∀ c ∉ H, 3 ≤ a c) → 60 ≤ ∑ c ∈ H, a c)) : False := by
  let V := (univ : Finset (Fin t))
  have hv : V.card = D+3 := by simp [V,ht]
  obtain ⟨x,hx,hxm⟩ := exists_max_image V a (card_pos.mp (by omega))
  let V₁ := V.erase x
  have hv1 : V₁.card = D+2 := by unfold V₁; rw [card_erase_of_mem hx]; omega
  obtain ⟨y,hy,hym⟩ := exists_max_image V₁ a (card_pos.mp (by omega))
  let V₂ := V₁.erase y
  have hv2 : V₂.card = D+1 := by unfold V₂; rw [card_erase_of_mem hy]; omega
  obtain ⟨z,hz,hzm⟩ := exists_max_image V₂ a (card_pos.mp (by omega))
  let V₃ := V₂.erase z
  have hv3 : V₃.card = D := by unfold V₃; rw [card_erase_of_mem hz]; omega
  have haz := hym _ (mem_of_mem_erase hz)
  have hay := hxm _ (mem_of_mem_erase hy)
  have l : (∑ c ∈ V₃,price (a c)) + 3*price (a z) + 14*D ≤ 156 := by
    have hh (W : Finset (Fin t)) (u : Fin t) (hu : u ∈ W) :=
      sum_erase_add W (fun c => price (a c)) hu
    have u := hh V x hx
    have v := hh V₁ y hy
    have w := hh V₂ z hz
    have p := price_mono haz
    have q := price_mono hay
    change (∑ c ∈ V,price (a c)) + 14*D ≤ 156 at hcost
    unfold V₃ V₂ V₁ at *
    omega
  obtain ⟨h42,h60⟩ := hD1 _ hv2
  have hu (m : ℕ) (h : a z ≤ m) : (∑ c ∈ V₂, a c) ≤ (D+1)*m := by
    have b := sum_le_sum (s := V₂) (f := a) (g := fun _ => m) fun c hc => (hzm c hc).trans h
    simpa [hv2] using b
  have h3 : 3 ≤ a z := by
    by_contra! hh
    have b := hu 2 (by omega)
    omega
  have e := h60 (by
    intro c hc
    by_cases cy : c = y
    · subst c; omega
    by_cases cx : c = x
    · subst c; omega
    exact (hc (mem_erase.mpr ⟨cy,mem_erase.mpr ⟨cx,mem_univ c⟩⟩)).elim)
  have b := price_ge h3
  have d8 : D ≤ 8 := by omega
  have h9 : D ≤ 5 → 9 ≤ a z := by
    intro hd5
    by_contra! hh
    have b' := hu 8 (by omega)
    omega
  have p9 : D ≤ 5 → 28 ≤ price (a z) := by
    intro hd5
    simp [price,h9 hd5]
  have p6 : D = 6 → 28 ≤ price (a z) := by
    intro h6
    have h' : 9 ≤ a z := by
      by_contra! hh
      have b' := hu 8 (by omega)
      omega
    simp [price,h']
  have p7 : D = 7 → 23 ≤ price (a z) := by
    intro h7
    have h' : 8 ≤ a z := by
      by_contra! hh
      have b' := hu 7 (by omega)
      omega
    unfold price
    split_ifs <;> omega
  have e22 := hD _ hv3
  have cc : ∀ c ∈ V₃, price (a c) ≤ ∑ i ∈ V₃, price (a i) :=
    fun c hc => single_le_sum (f := fun i => price (a i)) (fun i _ => Nat.zero_le _) hc
  by_cases h4 : D = 4
  · have p := p9 (by omega)
    have h' := sum_le_sum (s := V₃) (f := fun c => 3*a c) (g := fun c => 3 + 2*price (a c))
      fun c hc => small_price ((cc c hc).trans (by omega))
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,Nat.nsmul_eq_mul,hv3] at h'
    omega
  have c14 : 14 ≤ ∑ c ∈ V₃,price (a c) := by
    by_contra! hh
    have hh' : ∀ c ∈ V₃, a c ≤ 2 := by
      intro c hc
      by_contra! h
      exact (not_lt.mpr ((price_ge h).trans (cc c hc))) hh
    have hh'' := sum_le_sum hh'
    rw [sum_const,Nat.nsmul_eq_mul,hv3] at hh''
    omega
  omega

end K5.Twelve
