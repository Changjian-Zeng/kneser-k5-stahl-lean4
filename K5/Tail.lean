import K5.Core.Basic
import Mathlib.Tactic.Ring

/-!
# Arithmetic bounds for a first weighted failure

The incidence inequality and the Hilton–Milner bound exclude large
ground sets or large total point weights. All arithmetic below takes
place in the natural numbers. Multiplication by `5!` clears the
binomial coefficients. Translating the two tail polynomials by 80
and 32, respectively, gives nonnegative coefficients.
-/

namespace K5

/-- Upper bound on the total point weight of a first failure at base one. -/
def maxWeight (n : ℕ) : ℕ :=
  if n ≤ 11 then 0 else if n = 12 then 11 else if n = 13 then 16 else
  if n = 14 then 17 else if n = 15 then 18 else if n ≤ 18 then 17 else
  if n ≤ 20 then 16 else if n ≤ 22 then 15 else if n ≤ 25 then 14 else
  if n ≤ 28 then 13 else if n ≤ 31 then 12 else if n ≤ 35 then 11 else
  if n ≤ 39 then 10 else if n ≤ 43 then 9 else if n ≤ 47 then 8 else
  if n ≤ 51 then 7 else if n ≤ 56 then 6 else if n ≤ 60 then 5 else
  if n ≤ 65 then 4 else if n ≤ 69 then 3 else if n ≤ 74 then 2 else
  if n ≤ 79 then 1 else 0

namespace Tail

private def p4 (n : ℕ) := n * (n-1) * (n-2) * (n-3)
private def p5 (n : ℕ) := n * (n-1) * (n-2) * (n-3) * (n-4)

private theorem p4_eq (n : ℕ) : p4 n = 24 * n.choose 4 := by
  rw [show 24 = Nat.factorial 4 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial, p4]
  ring

private theorem p5_eq (n : ℕ) : p5 n = 120 * n.choose 5 := by
  rw [show 120 = Nat.factorial 5 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp [Nat.descFactorial, p5]
  ring

private def left (k n d : ℕ) :=
  120 * (1 + (n-k+d)) + 5 * (n-k) * p4 (n-1)

private def right (s k n d : ℕ) :=
  p5 n * s + 5 * (n-k+d) * p4 (n-6)

private theorem clear {s k n d e : ℕ} (hn : 11 ≤ n) (he : e ≤ d)
    (hp : left k n e ≤ right s k n e) :
    1 + (n-k+d)*(n-1).choose 4 + 0*(n-4) ≤
      n.choose 5*s + (n-1).choose 4*d + (n-k+d)*((n-6).choose 4 - 1) := by
  unfold left right at hp
  rw [p4_eq, p4_eq, p5_eq] at hp
  have h : 120 * (1 + (n-k+e) + (n-k)*(n-1).choose 4) ≤
      120 * (n.choose 5*s + (n-k+e)*(n-6).choose 4) := by
    calc
      _ = 120 * (1 + (n-k+e)) + 5 * (n-k) * (24*(n-1).choose 4) := by ring
      _ ≤ _ := hp
      _ = _ := by ring
  have hh := Nat.le_of_mul_le_mul_left h (by decide)
  have hp4 : 1 ≤ (n-6).choose 4 := Nat.choose_pos (by omega)
  have ht : (n-k+e)*((n-6).choose 4 - 1) + (n-k+e) = (n-k+e)*(n-6).choose 4 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp4]
  have hmon := Nat.mul_le_mul_right ((n-6).choose 4 - 1) (Nat.add_le_add_left he (n-k))
  rw [Nat.add_mul (n-k) d, Nat.mul_comm d, Nat.zero_mul]
  omega

set_option maxHeartbeats 1000000 in
private theorem large_one (m : ℕ) : left 9 (m+80) 1 ≤ right 1 9 (m+80) 1 := by
  have he : right 1 9 (m+80) 1 = left 9 (m+80) 1 +
      (24893280 + 30530654*m + 1616525*m^2 + 32685*m^3 + 295*m^4 + m^5) := by
    unfold left right p5 p4
    rw [show m+80-9 = m+71 by omega,
      show m+80-6 = m+74 by omega,
      show m+80-1 = m+79 by omega,
      show m+80-2 = m+78 by omega,
      show m+80-3 = m+77 by omega,
      show m+80-4 = m+76 by omega]
    rw [show m+79-1 = m+78 by omega,
      show m+79-2 = m+77 by omega,
      show m+79-3 = m+76 by omega]
    rw [show m+74-1 = m+73 by omega,
      show m+74-2 = m+72 by omega,
      show m+74-3 = m+71 by omega]
    ring
  exact he.symm ▸ Nat.le_add_right _ _

set_option maxHeartbeats 1000000 in
private theorem large_two (m : ℕ) : left 7 (m+32) 1 ≤ right 2 7 (m+32) 1 := by
  have he : right 2 7 (m+32) 1 = left 7 (m+32) 1 +
      (576000 + 904598*m + 135395*m^2 + 7880*m^3 + 205*m^4 + 2*m^5) := by
    unfold left right p5 p4
    rw [show m+32-7 = m+25 by omega,
      show m+32-6 = m+26 by omega,
      show m+32-1 = m+31 by omega,
      show m+32-2 = m+30 by omega,
      show m+32-3 = m+29 by omega,
      show m+32-4 = m+28 by omega]
    rw [show m+31-1 = m+30 by omega,
      show m+31-2 = m+29 by omega,
      show m+31-3 = m+28 by omega]
    rw [show m+26-1 = m+25 by omega,
      show m+26-2 = m+24 by omega,
      show m+26-3 = m+23 by omega]
    ring
  exact he.symm ▸ Nat.le_add_right _ _

private theorem small_one : ∀ n : Fin 80, 11 ≤ n.val →
    maxWeight n.val ≤ 18 ∧ left 9 n.val (maxWeight n.val + 1) ≤
      right 1 9 n.val (maxWeight n.val + 1) := by decide +kernel

private theorem small_two : ∀ n : Fin 32, 11 ≤ n.val →
    left 7 n.val 9 ≤ right 2 7 n.val 9 := by decide +kernel

end Tail

open Tail

/-- The first positive shortfall bound outside the order-specific range. -/
theorem tail_one_at {n d : ℕ} (hn : 11 ≤ n) (hd : maxWeight n < d) :
    1 + (n-9+d)*((n-1).choose 4) + 0*(n-4) ≤
      n.choose 5*1 + (n-1).choose 4*d + (n-9+d)*((n-6).choose 4 - 1) := by
  by_cases h : n < 80
  · exact clear hn hd (small_one ⟨n,h⟩ hn).2
  · apply clear hn (show 1 ≤ d by omega)
    simpa only [Nat.sub_add_cancel (show 80 ≤ n by omega)] using large_one (n-80)

theorem tail_one {n d : ℕ} (hn : 11 ≤ n) (hd : 1 ≤ d)
    (ho : 80 ≤ n ∨ 19 ≤ d ∨ n = 11 ∨ n = 12 ∧ 12 ≤ d) :
    1 + (n-9+d)*((n-1).choose 4) + 0*(n-4) ≤
      n.choose 5*1 + (n-1).choose 4*d + (n-9+d)*((n-6).choose 4 - 1) := by
  by_cases h : n < 80
  · apply tail_one_at hn
    have hm : maxWeight n ≤ 18 := (small_one ⟨n,h⟩ hn).1
    rcases ho with h80 | h19 | hn11 | ⟨hn12,h12⟩
    · omega
    · omega
    · rw [hn11, show maxWeight 11 = 0 by decide]; omega
    · rw [hn12, show maxWeight 12 = 11 by decide]; omega
  · apply clear hn hd
    simpa only [Nat.sub_add_cancel (show 80 ≤ n by omega)] using large_one (n-80)

theorem tail_two {n d : ℕ} (hn : 11 ≤ n) (hd : 1 ≤ d)
    (ho : 32 ≤ n ∨ 9 ≤ d) :
    1 + (n-7+d)*((n-1).choose 4) + 0*(n-4) ≤
      n.choose 5*2 + (n-1).choose 4*d + (n-7+d)*((n-6).choose 4 - 1) := by
  by_cases h : n < 32
  · exact clear hn (show 9 ≤ d by omega) (small_two ⟨n,h⟩ hn)
  · apply clear hn hd
    simpa only [Nat.sub_add_cancel (show 32 ≤ n by omega)] using large_two (n-32)

end K5
