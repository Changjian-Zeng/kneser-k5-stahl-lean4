import K5.PriceKinds

namespace K5.Limit
open Finset Prefix
variable {n t : ℕ}

theorem combine (hn : 15 ≤ n) (hu : n ≤ 23) (ht : t = n-9+13)
    (k : Fin t → Kind) (hc : (∑ c, charge n (k c)) ≤ free n)
    (p1 : ∀ H : Finset (Fin t), t = H.card+1 → 126 ≤ ∑ c ∈ H, pay n 12 (k c))
    (p2 : ∀ H : Finset (Fin t), t = H.card+2 → (∀ c ∉ H, k c = .deep) →
      60 ≤ ∑ c ∈ H, pay n 12 (k c))
    (p3 : ∀ H : Finset (Fin t), t = H.card+3 → 42 ≤ ∑ c ∈ H, pay n 12 (k c))
    (p4 : ∀ H : Finset (Fin t), t = H.card+4 → 22 ≤ ∑ c ∈ H, pay n 13 (k c))
    (p5 : ∀ H : Finset (Fin t), t = H.card+4 → ∀ j ∈ H, k j = .core →
      20 ≤ ∑ c ∈ H.erase j, pay n 13 (k c)) : False := by
  let X := univ.filter fun c => k c = .pair
  let Y := univ.filter fun c => k c = .core
  let R := univ.filter fun c => k c = .short
  let Z := univ.filter fun c => k c = .long
  let B := univ.filter fun c => k c = .deep
  have hsum : X.card*second n + Y.card*medium n + R.card*few n + Z.card*many n +
      B.card*large n ≤ free n := by
    have he (c : Fin t) : charge n (k c) =
        (if k c = .pair then second n else 0) + (if k c = .core then medium n else 0) +
        (if k c = .short then few n else 0) + (if k c = .long then many n else 0) +
        (if k c = .deep then large n else 0) := by cases k c <;> simp [charge]
    simp only [he,sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul] at hc
    exact hc
  have hpay : (∑ c ∈ Bᶜ,pay n 12 (k c)) + B.card ≤
      t+X.card+Y.card*7+R.card*7+Z.card*(n-5) := by
    have hl (c : Fin t) : (if c ∈ Bᶜ then pay n 12 (k c) else 0) +
        (if k c = .deep then 1 else 0) ≤ 1 + (if k c = .pair then 1 else 0) +
        (if k c = .core then 7 else 0) + (if k c = .short then 7 else 0) +
        (if k c = .long then n-5 else 0) := by
      simp only [B,mem_compl,mem_filter,mem_univ,true_and]
      cases k c <;> simp [pay]; omega
    have hm := sum_le_sum (s:=univ) fun c _ => hl c
    simp only [sum_add_distrib,← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one,
      card_univ,Fintype.card_fin,filter_mem_eq_inter,univ_inter] at hm
    exact hm
  have hB : Bᶜ.card = t-B.card := by rw [card_compl,Fintype.card_fin]
  have hb : B.card ≤ t := by simpa using card_le_univ B
  have hm : B.card ≤ 1 → 126 ≤ ∑ c ∈ Bᶜ, pay n 12 (k c) := by
    intro h
    obtain ⟨L,hL,hc⟩ := exists_subset_card_eq (show t-1 ≤ Bᶜ.card by omega)
    exact (p1 L (by omega)).trans (sum_le_sum_of_subset hL)
  obtain ⟨h4,hr,hxy,hnx,hny⟩ := shape hn hu ht hsum
    (fun h => (Nat.add_le_add_right (hm h) _).trans hpay)
    (fun h => (Nat.add_le_add_right (p2 Bᶜ (by omega)
      (fun c hc => (mem_filter.mp (notMem_compl.mp hc)).2)) _).trans hpay)
    (fun h => (Nat.add_le_add_right (p3 Bᶜ (by omega)) _).trans hpay)
  let L := (B ∪ Z)ᶜ
  have hL : L.card = n := by
    have hd : Disjoint B Z := by
      apply disjoint_left.mpr
      intro c hb hz
      have h1 := (mem_filter.mp hb).2
      have h2 := (mem_filter.mp hz).2
      rw [h1] at h2
      contradiction
    unfold L
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint hd,h4]
    omega
  have small (c) (hv : c ∈ L) (h : c ∉ Y) :
      pay n 13 (k c) ≤ 1 + (if c ∈ X then 1 else 0) := by
    have hr' : c ∉ R := by rw [card_eq_zero.mp hr]; simp
    simp only [L,B,Z,X,Y,R,mem_compl,mem_union,mem_filter,mem_univ,true_and] at hv h hr' ⊢
    cases hk : k c <;> simp [hk,pay] at hv h hr' ⊢
  have bill (S : Finset (Fin t)) (hS : S ⊆ L) (hne : ∀ c ∈ S, c ∉ Y) :
      (∑ c ∈ S, pay n 13 (k c)) ≤ S.card + X.card := by
    have hl := sum_le_sum (s:=S) fun c hc => small c (hS hc) (hne c hc)
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,
      Nat.nsmul_eq_mul,mul_one,mul_one] at hl
    exact hl.trans (Nat.add_le_add_left (card_le_card (fun c h => (mem_filter.mp h).2)) _)
  by_cases hy : Y.card = 0
  · have := bill L (by rfl) (by rw [card_eq_zero.mp hy]; simp)
    have := p4 L (by omega)
    omega
  have hy' : Y.card = 1 := by omega
  obtain ⟨j,hj⟩ := card_eq_one.mp hy'
  have hj' : k j = .core := (mem_filter.mp (show j ∈ Y by simp [hj])).2
  have hjl : j ∈ L := by simp [L,B,Z,hj']
  have hs := bill (L.erase j) (erase_subset _ _) (by
    intro c hc; rw [hj,mem_singleton]; exact (mem_erase.mp hc).1)
  have := p5 L (by omega) j hjl hj'
  rw [card_erase_of_mem hjl] at hs
  have := hny hy'
  omega

end K5.Limit
