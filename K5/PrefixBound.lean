import K5.PrefixBudget
import K5.Prefix
import K5.Deep
import K5.RestrictEleven
import K5.HM

/-!
# Combining prefix costs with diversity losses

A family contributes one of five possible lower bounds on its
incidence loss. The classes in the last range form the retained
suffix. In particular, no sorting of the individual colors is needed.
-/

namespace K5.Prefix

open Finset

variable {n d t : ℕ} {w : PointWeight n} {P : PaletteAssignment n t}

private def price (n a : ℕ) :=
  base n + (if a = 2 then second n else 0) +
    (if 3 ≤ a ∧ a ≤ n-5 then medium n else 0) +
    (if a = n-4 then edge n else 0) +
    (if n-4 < a then large n else 0)

private theorem ordinary (hn : 13 ≤ n) (hu : n ≤ 25)
    (F : ColorFamily n) (hi : IsIntersecting F) (a : ℕ) (h : 1 ≤ a)
    (ha : ∀ i, a ≤ (F.filter fun A => i ∉ A.val).card) :
    F.card + price n a ≤ (n-1).choose 4 := by
  have hm := hm_bound (by omega) F hi (fun i => h.trans (ha i))
  have hp : F.card + base n ≤ (n-1).choose 4 := by
    have h4 : 1 ≤ (n-6).choose 4 := Nat.choose_pos (by omega)
    unfold base
    omega
  by_cases hb : a ≤ 1
  · have he : price n a = base n := by unfold price; split_ifs <;> omega
    rwa [he]
  by_cases hc : a ≤ 2
  · have he : price n a = base n + second n := by unfold price; split_ifs <;> omega
    have hl := two_loss hn hu F hi (fun i => by have := ha i; omega)
    rw [he]
    unfold second
    omega
  by_cases hd : a ≤ n-4
  · have hl := three_loss hn hu F hi (fun i => by have := ha i; omega)
    by_cases hz : n = 18 ∧ a = n-4
    · have he : price n a = base n + (830 - base n) := by
        rw [hz.1, hz.2,hz.1]
        decide
      have hl' : F.card + 830 ≤ (n-1).choose 4 := by
        obtain ⟨rfl,hz⟩ := hz
        exact diversity (a:=13) (by decide) (by decide) (by decide) F hi (fun i => by
          have := ha i; unfold Shadow.away; omega)
      omega
    · have he : price n a = base n + medium n := by
        unfold price edge
        split_ifs <;> omega
      rw [he]
      unfold medium
      omega
  have he : price n a = base n + large n := by unfold price; split_ifs <;> omega
  have hl := deep_loss hn (by omega) F hi (fun i => by have := ha i; omega)
  rw [he]
  unfold large
  omega

private theorem compare (hn : 13 ≤ n) (hu : n ≤ 25) (ht : t = n-9+d)
    (hd : 14 ≤ d) (a : Fin t → ℕ)
    (hc : n.choose 5 + (n-1).choose 4*d + (∑ c, price n (a c)) ≤ t*(n-1).choose 4)
    (h1 : ∀ H : Finset (Fin t), t = H.card+1 → 126 ≤ ∑ c ∈ H,a c)
    (h2 : ∀ H : Finset (Fin t), t = H.card+2 → (∀ c ∉ H, 3 ≤ a c) → 60 ≤ ∑ c ∈ H,a c)
    (h3 : ∀ H : Finset (Fin t), t = H.card+3 → 23 ≤ ∑ c ∈ H,a c)
    (special : 16 ≤ n → n ≤ 18 → d = 14 → ∀ (H : Finset (Fin t)) (j : Fin t),
      t = H.card + 3 → (∀ c ∉ H, n-4 < a c) → j ∈ H → 3 ≤ a j → a j ≤ n-4 →
      (∀ c ∈ H, c ≠ j → a c ≤ 1) → False) : False := by
  let X := univ.filter fun c => a c = 2
  let Y := univ.filter fun c => 3 ≤ a c ∧ a c ≤ n-5
  let Z := univ.filter fun c => a c = n-4
  let B := univ.filter fun c => n-4 < a c
  let H := univ.filter fun c => a c ≤ n-4
  have ht' : t = H.card + B.card := by
    have he := card_filter_add_card_filter_not (s:=univ) (fun c => n-4 < a c)
    simp only [card_univ,Fintype.card_fin,not_lt] at he
    exact (Nat.add_comm _ _).trans he |>.symm
  have he : (∑ c ∈ H,a c) + B.card ≤ t + X.card + Y.card*(n-6) + Z.card*(n-5) := by
    have hl (c : Fin t) : (if a c ≤ n-4 then a c else 0) + (if n-4 < a c then 1 else 0) ≤
        1 + (if a c = 2 then 1 else 0) + (if 3 ≤ a c ∧ a c ≤ n-5 then n-6 else 0) +
          (if a c = n-4 then n-5 else 0) := by split_ifs <;> omega
    have hb := sum_le_sum (s:=univ) (fun c _ => hl c)
    simp only [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,
      Nat.mul_one] at hb
    exact hb
  have hb : n.choose 5 + (n-1).choose 4*d + t*base n + X.card*second n +
      Y.card*medium n + Z.card*edge n + B.card*large n ≤ t*(n-1).choose 4 := by
    simp only [price,sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,card_univ,
      Fintype.card_fin,← Nat.add_assoc] at hc
    exact hc
  have hd' := budget hn hu ht hd hb he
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
  obtain ⟨hc,hd,h16,h18,hx,hyz⟩ := hd' hb1 hb2 (fun _ => h3 H (by omega))
  have hcard : (Y ∪ Z).card = 1 := by
    rw [card_union_of_disjoint,hyz]
    exact disjoint_left.mpr fun c hy hz => by
      have := (mem_filter.mp hy).2.2
      have := (mem_filter.mp hz).2
      omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hcard
  have hj' (c : Fin t) : c = j ↔ 3 ≤ a c ∧ a c ≤ n-4 := by
    rw [← mem_singleton,← hj]
    simp only [Y,Z,mem_union,mem_filter,mem_univ,true_and]
    omega
  obtain ⟨hj3,hjn⟩ := (hj' j).mp rfl
  refine special h16 h18 hd H j (by omega) ?_ (mem_filter.mpr ⟨mem_univ _,hjn⟩) hj3 hjn ?_
  · intro c hc
    exact lt_of_not_ge (fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩))
  · intro c hh hne
    have ha := (mem_filter.mp hh).2
    have hb : a c ≠ 2 := fun he => by
      have : c ∈ X := mem_filter.mpr ⟨mem_univ _,he⟩
      rw [card_eq_zero.mp hx] at this
      exact notMem_empty _ this
    have := hj' c
    omega

theorem uncentered (hn : 13 ≤ n) (hu : n ≤ 25) (ht : t = n-9+d)
    (hd : 14 ≤ d) (ho : Omissions 23)
    (hspecial : 16 ≤ n → n ≤ 18 → d = 14 → ∀ (z : Fin t → Fin n),
       (∀ c i, exceptions P z c ≤ ((colorClass P c).filter fun A => i ∉ A.val).card) →
       ∀ (H : Finset (Fin t)) (j : Fin t), t = H.card + 3 →
       (∀ c ∉ H, n-4 < exceptions P z c) → j ∈ H → 3 ≤ exceptions P z j →
       exceptions P z j ≤ n-4 → (∀ c ∈ H, c ≠ j → exceptions P z c ≤ 1) → False)
    (hw : (∑ i,w i) = d) (hp : Separated P)
    (hz : shortfall (weightedDemand 1 w) P = 0)
    (hu' : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card) : False := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have hm (c : Fin t) : ∃ x, ∀ i, ((colorClass P c).filter fun A => x ∉ A.val).card ≤
      ((colorClass P c).filter fun A => i ∉ A.val).card := by
    obtain ⟨x,_,hx⟩ := exists_min_image (univ : Finset (Fin n))
      (fun i : Fin n => ((colorClass P c).filter fun A : Vertex n => i ∉ A.val).card) univ_nonempty
    exact ⟨x,fun i => hx i (mem_univ _)⟩
  choose z hmin using hm
  refine compare hn hu ht hd (exceptions P z) ?_ (fun H hH => ten hn ht hw hp hz H z hH)
    ?_ (fun H hH => twelve (by decide) ho hn ht hw hp hz H z hH)
    (fun h16 h18 h14 => hspecial h16 h18 h14 z hmin)
  · have hc (c : Fin t) := ordinary hn hu (colorClass P c) (colorClass_isIntersecting P hp c)
      (exceptions P z c) (hu' c (z c)) (hmin c)
    have hh := sum_le_sum (s:=univ) fun c _ => hc c
    rw [sum_add_distrib,total_colorClass_card_eq_total_palette_card,sum_const,card_univ,
      Fintype.card_fin,Nat.nsmul_eq_mul] at hh
    apply le_trans _ hh
    apply Nat.add_le_add_right
    rw [← Nat.mul_one (n.choose 5),← hw,← weightedDemand_sum_closed]
    refine sum_le_sum fun A _ => ?_
    exact Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero
      ((single_le_sum (f := fun B => weightedDemand 1 w B - (P B).card)
        (fun _ _ => Nat.zero_le _) (mem_univ A)).trans hz.le))
  · intro H hH h3
    have hh := eleven hn ht hw hp hz H z hH (L:=201) (fun e c hc =>
      restriction_eleven (by omega) e _ (colorClass_isIntersecting P hp c)
        (fun x => (h3 c hc).trans (hmin c x)))
    omega

end K5.Prefix
