import K5.PrefixTests

/-!
# The order range at total weight thirteen

The one-color, two-color and three-color prefix estimates exclude the
two smallest and five largest orders in the incidence window. For the
three largest orders a common lower bound on the loss already suffices
for every diversity between two and the large-diversity threshold.
-/

namespace K5
open Finset Prefix

namespace Thirteen

private def pairLoss (n : ℕ) :=
  if n ≤ 25 then second n else Numeric.loss n 1 - base n
private def middleLoss (n : ℕ) :=
  if n ≤ 25 then medium n else Numeric.loss n 1 - base n

private def row : ℕ → ℕ × ℕ × ℕ × ℕ
  | 13 => (115,19,28,56)
  | 14 => (331,34,48,96)
  | 24 => (4669,679,798,1596)
  | 25 => (4511,815,950,1900)
  | 26 => (3950,883,883,2240)
  | 27 => (2866,894,894,2618)
  | 28 => (1122,877,877,3036)
  | _ => (0,0,0,0)

private theorem valid (n : ℕ) (hn : 13 ≤ n) (hu : n ≤ 28) (h : n ≤ 14 ∨ 24 ≤ n) :
    row n = ((n-9+13)*(n-1).choose 4 - (n.choose 5 + (n-1).choose 4 * 13 + (n-9+13)*base n),
      pairLoss n,middleLoss n,large n) := by
  rcases h with h | h <;> interval_cases n <;> decide +kernel

private theorem scalar {n t x y b e : ℕ} (hn : 13 ≤ n) (hu : n ≤ 28)
    (ht : t = n-9+13)
    (hc : n.choose 5 + (n-1).choose 4*13 + t*base n + x*pairLoss n + y*middleLoss n +
      b*large n ≤ t*(n-1).choose 4)
    (he : e + b ≤ t + x + y*(n-5))
    (h1 : b ≤ 1 → 126 ≤ e) (h2 : b = 2 → 60 ≤ e) (h3 : b = 3 → 23 ≤ e) :
    15 ≤ n ∧ n ≤ 23 := by
  by_contra hp
  have h : n ≤ 14 ∨ 24 ≤ n := by omega
  subst t
  have hr : x*(row n).2.1 + y*(row n).2.2.1 + b*(row n).2.2.2 ≤ (row n).1 := by
    rw [valid n hn hu h]
    change x*pairLoss n + y*middleLoss n + b*large n ≤
      (n-9+13)*(n-1).choose 4 - (n.choose 5 + (n-1).choose 4 * 13 + (n-9+13)*base n)
    omega
  clear hc
  rcases h with h | h <;> interval_cases n <;> norm_num [row] at hr he <;> omega

private def cost (n a : ℕ) :=
  base n + (if a = 2 then pairLoss n else 0) +
    (if 3 ≤ a ∧ a ≤ n-4 then middleLoss n else 0) +
    (if n-4 < a then large n else 0)

variable {n t : ℕ}

private theorem ordinary (hn : 13 ≤ n) (hu : n ≤ 28)
    (F : ColorFamily n) (hi : IsIntersecting F) (a : ℕ) (h : 1 ≤ a)
    (ha : ∀ i, a ≤ (F.filter fun A => i ∉ A.val).card) :
    F.card + cost n a ≤ (n-1).choose 4 := by
  have hm := hm_bound (by omega) F hi (fun i => h.trans (ha i))
  have hp : F.card + base n ≤ (n-1).choose 4 := by
    have h4 : 1 ≤ (n-6).choose 4 := Nat.choose_pos (by omega)
    unfold base
    omega
  by_cases hb : a ≤ 1
  · have he : cost n a = base n := by unfold cost; split_ifs <;> omega
    rwa [he]
  by_cases hd : n-4 < a
  · have he : cost n a = base n + large n := by unfold cost; split_ifs <;> omega
    have hl := deep_loss hn (by omega) F hi (fun i => by have := ha i; omega)
    rw [he]
    unfold large
    omega
  by_cases h25 : n ≤ 25
  · by_cases hc : a = 2
    · have he : cost n a = base n + second n := by unfold cost pairLoss; split_ifs <;> omega
      have hl := two_loss hn h25 F hi (fun i => by have := ha i; omega)
      rw [he]
      unfold second
      omega
    · have he : cost n a = base n + medium n := by unfold cost middleLoss; split_ifs <;> omega
      have hl := three_loss hn h25 F hi (fun i => by have := ha i; omega)
      rw [he]
      unfold medium
      omega
  have he : cost n a = base n + (Numeric.loss n 1 - base n) := by
    unfold cost pairLoss middleLoss
    split_ifs <;> omega
  rw [he]
  have h26 : 26 ≤ n := by omega
  have hpos : 0 < Numeric.loss n 1 := by interval_cases n <;> decide
  rcases profile (by omega) (by omega) hpos F hi with ⟨i,hx⟩ | hl
  · have := ha i; omega
  omega

private theorem compare (hn : 13 ≤ n) (hu : n ≤ 28) (ht : t = n-9+13)
    (a : Fin t → ℕ)
    (hc : n.choose 5 + (n-1).choose 4*13 + (∑ c, cost n (a c)) ≤ t*(n-1).choose 4)
    (h1 : ∀ H : Finset (Fin t), t = H.card+1 → 126 ≤ ∑ c ∈ H,a c)
    (h2 : ∀ H : Finset (Fin t), t = H.card+2 → (∀ c ∉ H, 3 ≤ a c) → 60 ≤ ∑ c ∈ H,a c)
    (h3 : ∀ H : Finset (Fin t), t = H.card+3 → 23 ≤ ∑ c ∈ H,a c) :
    15 ≤ n ∧ n ≤ 23 := by
  let X := univ.filter fun c => a c = 2
  let Y := univ.filter fun c => 3 ≤ a c ∧ a c ≤ n-4
  let B := univ.filter fun c => n-4 < a c
  let H := univ.filter fun c => a c ≤ n-4
  have ht' : t = H.card + B.card := by
    have he := card_filter_add_card_filter_not (s:=univ) (fun c => n-4 < a c)
    simp only [card_univ,Fintype.card_fin,not_lt] at he
    exact (Nat.add_comm _ _).trans he |>.symm
  have he : (∑ c ∈ H,a c) + B.card ≤ t + X.card + Y.card*(n-5) := by
    have hl (c : Fin t) : (if a c ≤ n-4 then a c else 0) + (if n-4 < a c then 1 else 0) ≤
        1 + (if a c = 2 then 1 else 0) + (if 3 ≤ a c ∧ a c ≤ n-4 then n-5 else 0) := by split_ifs <;> omega
    have hb := sum_le_sum (s:=univ) (fun c _ => hl c)
    simp only [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,
      Nat.mul_one] at hb
    exact hb
  have hb : n.choose 5 + (n-1).choose 4*13 + t*base n + X.card*pairLoss n +
      Y.card*middleLoss n + B.card*large n ≤ t*(n-1).choose 4 := by
    simp only [cost,sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,card_univ,
      Fintype.card_fin,← Nat.add_assoc] at hc
    exact hc
  have hd' := scalar hn hu ht hb he
  have hb1 : B.card ≤ 1 → 126 ≤ ∑ c ∈ H,a c := by
    intro h
    obtain ⟨G,hg,hG⟩ := exists_subset_card_eq (show t-1 ≤ H.card by omega)
    exact (h1 G (by omega)).trans (sum_le_sum_of_subset hg)
  have hb2 : B.card = 2 → 60 ≤ ∑ c ∈ H,a c := by
    intro h
    refine h2 H (by omega) ?_
    intro c hc
    have hl : ¬a c ≤ n-4 := fun he => hc (mem_filter.mpr ⟨mem_univ _,he⟩)
    omega
  exact hd' hb1 hb2 (fun _ => h3 H (by omega))

end Thirteen

/-- At weight thirteen an uncentered obstruction can only occur
at orders fifteen through twenty-three. -/
theorem thirteen_range {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 28) (w : PointWeight n)
    (P : PaletteAssignment n (n-9+13)) (hw : (∑ i,w i)=13) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0)
    (hc : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card) :
    15 ≤ n ∧ n ≤ 23 := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hm (c : Fin (n-9+13)) : ∃ x, ∀ i, ((colorClass P c).filter fun A => x ∉ A.val).card ≤
      ((colorClass P c).filter fun A => i ∉ A.val).card := by
    obtain ⟨x,_,hx⟩ := exists_min_image (univ : Finset (Fin n))
      (fun i : Fin n => ((colorClass P c).filter fun A : Vertex n => i ∉ A.val).card) univ_nonempty
    exact ⟨x,fun i => hx i (mem_univ _)⟩
  choose z hmin using hm
  refine Thirteen.compare hn hu rfl (exceptions P z) ?_ (fun H hH => ten hn rfl hw hp hz H z hH)
    ?_ (fun H hH => twelve (by decide) omissions23 hn rfl hw hp hz H z hH)
  · have hc (c : Fin (n-9+13)) := Thirteen.ordinary hn hu (colorClass P c) (colorClass_isIntersecting P hp c)
      (exceptions P z c) (hc c (z c)) (hmin c)
    have hh := sum_le_sum (s:=univ) fun c _ => hc c
    rw [sum_add_distrib,total_colorClass_card_eq_total_palette_card,sum_const,card_univ,
      Fintype.card_fin,Nat.nsmul_eq_mul] at hh
    apply le_trans _ hh
    apply Nat.add_le_add_right
    have he := weightedDemand_sum_closed 1 w
    rw [hw,Nat.mul_one] at he
    rw [← he]
    refine sum_le_sum fun A _ => ?_
    exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero
      ((single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
        (fun _ _ => Nat.zero_le _) (mem_univ A)).trans hz.le))
  · intro H hH h3
    have hh := eleven hn rfl hw hp hz H z hH (L:=201) (fun e c hc =>
      restriction_eleven (by omega) e _ (colorClass_isIntersecting P hp c)
        (fun x => (h3 c hc).trans (hmin c x)))
    omega

end K5
