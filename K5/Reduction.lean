import K5.Tests
import K5.HM
import K5.Omissions
import K5.NumericCore

/-!
# Global shortfall bounds and finite reduction

Removing a centered color either lowers the order or lowers the
weight. The remaining branch uses Hilton–Milner and the scalar tail
inequality. A single induction treats both base demands.
-/

namespace K5

theorem Credit.of_no_loss {s n t d : ℕ} (h : ∀ (w : PointWeight n)
    (P : PaletteAssignment n t), (∑ i, w i) = d → Separated P →
    shortfall (weightedDemand s w) P = 0 → False) : Credit.Bound s n t d 0 1 := by
  intro w P C hw hp hc
  have he : ∀ A, C A = 0 := by
    intro A
    have hv := (Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ A)).trans hc.total
    simpa using hv
  have hl : 1 ≤ shortfall (weightedDemand s w) P := Nat.pos_of_ne_zero (h w P hw hp)
  simpa only [Credit.loss,he,Nat.add_zero,shortfall] using hl

private theorem base_zero {s n t : ℕ} (hn : 10 ≤ n) (hs : 1 ≤ s)
    (ht : t + 1 = n - 10 + 2*s) : Credit.Bound s n t 0 0 1 := by
  apply Credit.of_no_loss
  intro w P _ hp hzero
  obtain ⟨Q,hQ⟩ := trim_lossless _ P hp hzero
  have he : weightedDemand s w = (fun A => weightedDemand 1 w A + (s-1)) := by
    funext A
    unfold weightedDemand
    omega
  rw [he] at hQ
  have h := (Stahl.lower_many hn (weightedDemand 1 w) (s-1) Q hQ).2
  rw [show t - 2*(s-1) = n - 10 + 1 by omega] at h
  obtain ⟨R,hR⟩ := h
  obtain ⟨i,hi⟩ := board_misses hn R hR.2 (Equiv.refl _)
  have hh := hR.1 (relabel (Equiv.refl _) (boardVertex i))
  rw [hi,Finset.card_empty] at hh
  unfold weightedDemand at hh
  omega

private theorem hm_cut {n : ℕ} (hn : 11 ≤ n) (F : ColorFamily n) (hi : IsIntersecting F) :
    (∃ x : Fin n, (F.filter fun A => x ∉ A.val).card ≤ 0) ∨
    F.card + ((n-6).choose 4 - 1) ≤ (n-1).choose 4 := by
  by_cases h : ∀ x : Fin n, 1 ≤ (F.filter fun A => x ∉ A.val).card
  · have hh := hm_bound hn F hi h
    have hp : 1 ≤ (n-6).choose 4 := Nat.choose_pos (by omega)
    exact Or.inr (by omega)
  · push Not at h
    obtain ⟨x,hx⟩ := h
    exact Or.inl ⟨x,by omega⟩

private theorem roll {s k N : ℕ} (hs : 1 ≤ s) (hk : k + 2*s = 11)
    (offer : ∀ m e : ℕ, 11 ≤ m → m ≤ N → 1 ≤ e →
      Credit.Bound s m (m-k+e) e 0 1 ∨
      1 + (m-k+e)*(m-1).choose 4 + 0*(m-4) ≤
        m.choose 5*s + (m-1).choose 4*e + (m-k+e)*((m-6).choose 4 - 1)) :
    ∀ n : ℕ, 10 ≤ n → n ≤ N → ∀ d : ℕ, Credit.Bound s n (n-k+d) d 0 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hN d
    by_cases hten : n = 10
    · subst n
      exact Credit.ten (by omega) (by decide)
    have h11 : 11 ≤ n := by omega
    induction d with
    | zero => exact base_zero hn hs (by omega)
    | succ d hd =>
      rcases offer n (d+1) h11 hN (by omega) with hsmall | hlarge
      · exact hsmall
      · refine Credit.stepPlain h11 (hm_cut h11) hlarge ?_ ?_
        · rw [show n-k+(d+1)-1 = n-1-k+(d+1) by omega]
          exact ih (n-1) (by omega) (by omega) (by omega) _
        · intro _
          rw [show n-k+(d+1)-1 = n-k+d by omega]
          exact hd

/-- The demand-two rectangle and the scalar estimates cover all orders
and all point weights. -/
theorem two_bound (plain : Numeric.Profile) {n d : ℕ} (hn : 10 ≤ n) :
    Credit.Bound 2 n (n-7+d) d 0 1 := by
  refine roll (s:=2) (k:=7) (N:=n) (by decide) (by decide) ?_ n hn le_rfl d
  intro m e h11 _ he
  by_cases h : 32 ≤ m ∨ 9 ≤ e
  · exact Or.inr (tail_two h11 he h)
  · exact Or.inl (Numeric.lower_of_profile plain (by omega) (by omega) (by omega))

/-- For demand one it suffices to bound the finite triangle of positive
weights. The upper limit on each row is a necessary condition for a
first failure, not an assumption on the initial assignment. -/
theorem one_reduce {n d : ℕ} (hn : 10 ≤ n)
    (hsmall : ∀ m e : ℕ, 12 ≤ m → m ≤ n → m ≤ 79 → 1 ≤ e → e ≤ maxWeight m →
      Credit.Bound 1 m (m-9+e) e 0 1) : Credit.Bound 1 n (n-9+d) d 0 1 := by
  refine roll (s:=1) (k:=9) (N:=n) (by decide) (by decide) ?_ n hn le_rfl d
  intro m e h11 hmn he
  by_cases h : 80 ≤ m ∨ m = 11
  · exact Or.inr (tail_one h11 he (by omega))
  by_cases h' : maxWeight m < e
  · exact Or.inr (tail_one_at h11 h')
  · exact Or.inl (hsmall m e (by omega) hmn (by omega) he (by omega))

/-- The indicated single uniform test handles the entire weighted row. -/
theorem bound_of_test {m e : ℕ} (hm : 12 ≤ m) (he : e ≤ maxWeight m)
    (ht : Test m (maxWeight m)) : Credit.Bound 1 m (m-9+e) e 0 1 := by
  apply Credit.of_no_loss
  intro w P hw hp hs
  have hb (i : Fin m) : w i ≤ maxWeight m := by
    apply le_trans _ he
    rw [← hw]
    exact Finset.single_le_sum (f := fun i => w i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h := from_test (by omega) ht w hb P hp hs
  omega

theorem one_bound {n d : ℕ} (hn : 10 ≤ n)
    (htests : ∀ m : ℕ, 12 ≤ m → m ≤ n → m ≤ 79 → Test m (maxWeight m)) :
    Credit.Bound 1 n (n-9+d) d 0 1 := by
  exact one_reduce hn fun m _ hm hmn h79 _ he => bound_of_test hm he (htests m hm hmn h79)

end K5
