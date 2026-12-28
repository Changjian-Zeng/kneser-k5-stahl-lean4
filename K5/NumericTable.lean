import K5.Numeric

/-!
## Certificate for the credited recurrence

Each row is indexed by the ground-set size. Its nine lists are indexed by
total weight `d`, starting at zero. The entries of a list are indexed by
credit count `c`, also starting at zero. Each triple specifies a lower
bound, a diversity cut, and whether to use the common-core rule.

Only the dependencies needed for the 198 uncredited conclusions are
retained. Omitted entries have the trivial lower bound zero.
-/

namespace K5.Numeric

private def data : ℕ → List (List (ℕ × ℕ × Bool))
  | 10 => [
      [(94, 0, false), (92, 0, false), (92, 0, false), (91, 0, false), (90, 0, false), (92, 0, false), (62, 0, false)],
      [(31, 0, false), (29, 0, false), (27, 0, false), (40, 0, false), (38, 0, false), (43, 0, false), (41, 0, false)],
      [(25, 0, false), (24, 0, false), (23, 0, false), (21, 0, false)],
      [(18, 0, false)],
      [(13, 0, false)],
      [(11, 0, false)],
      [(8, 0, false)],
      [(6, 0, false)],
      [(2, 0, false)]]
  | 11 => [
      [(94, 0, false), (92, 0, false), (91, 1, false), (90, 1, false), (88, 2, false), (86, 6, false), (61, 1, false)],
      [(31, 0, false), (29, 0, false), (27, 0, false), (40, 0, false), (38, 0, false), (43, 0, false), (41, 0, false)],
      [(25, 0, false), (24, 0, false), (23, 0, false), (21, 0, false)],
      [(18, 0, false)],
      [(13, 0, false)],
      [(11, 0, false)],
      [(8, 0, false)],
      [(6, 0, false)],
      [(2, 0, false)]]
  | 12 => [
      [(87, 7, false), (85, 7, false), (84, 7, false), (83, 7, false), (81, 7, false), (79, 7, false), (54, 7, false)],
      [(30, 1, false), (28, 1, false), (26, 1, false), (39, 1, false), (37, 1, false), (41, 2, false), (39, 2, false)],
      [(25, 0, false), (24, 0, false), (22, 1, false), (20, 1, false)],
      [(18, 0, false)],
      [(13, 0, false)],
      [(11, 0, false)],
      [(8, 0, false)],
      [(6, 0, false)],
      [(2, 0, false)]]
  | 13 => [
      [(79, 8, false), (77, 8, false), (75, 9, false), (74, 9, false), (72, 9, false), (70, 9, false), (45, 9, false)],
      [(28, 2, false), (26, 2, false), (24, 8, true), (37, 8, true), (35, 8, true), (33, 8, false), (31, 8, false)],
      [(24, 1, false), (22, 2, false), (20, 2, false), (18, 2, false)],
      [(17, 1, false)],
      [(12, 1, false)],
      [(10, 1, false)],
      [(8, 0, false)],
      [(6, 0, false)],
      [(2, 0, false)]]
  | 14 => [
      [(69, 10, false), (67, 10, false), (65, 10, false), (64, 10, false), (62, 10, false), (60, 10, false), (35, 10, false)],
      [(26, 9, true), (24, 9, true), (22, 9, true), (28, 9, false), (26, 9, false), (24, 9, false), (22, 9, false)],
      [(22, 2, false), (20, 2, false), (18, 2, false), (16, 2, false)],
      [(16, 1, false)],
      [(11, 1, false)],
      [(9, 1, false)],
      [(7, 1, false)],
      [(5, 1, false)],
      [(2, 0, false)]]
  | 15 => [
      [(58, 11, false), (56, 11, false), (54, 11, false), (53, 11, false), (51, 11, false), (49, 11, false), (24, 11, false)],
      [(24, 10, true), (22, 10, true), (20, 10, true), (18, 10, false), (16, 10, false), (14, 10, false), (12, 10, false)],
      [(20, 10, true), (18, 10, true), (16, 10, true)],
      [(14, 2, false)],
      [(10, 1, false)],
      [(8, 1, false)],
      [(6, 1, false)],
      [(4, 1, false)],
      [(1, 1, false)]]
  | 16 => [
      [(47, 11, false), (45, 11, false), (43, 11, false), (41, 12, false), (39, 12, false), (37, 12, false), (12, 12, false)],
      [(22, 11, true), (20, 11, true), (18, 11, true), (16, 11, true), (14, 11, true), (12, 11, true)],
      [(18, 11, true), (16, 11, true)],
      [(12, 2, false)],
      [(9, 1, false)],
      [(7, 1, false)],
      [(5, 1, false)],
      [(3, 1, false)],
      [(1, 0, false)]]
  | 17 => [
      [(35, 12, false), (33, 12, false), (31, 12, false), (29, 12, false), (27, 12, false), (25, 12, false)],
      [(20, 12, true), (18, 12, true), (16, 12, true), (14, 12, true), (12, 12, true)],
      [(16, 12, true)],
      [(10, 2, false)],
      [(8, 1, false)],
      [(6, 1, false)],
      [(4, 1, false)],
      [(2, 1, false)],
      [(1, 0, false)]]
  | 18 => [
      [(22, 13, false), (20, 13, false), (18, 13, false), (16, 13, false), (14, 13, false), (12, 13, false)],
      [(18, 13, true), (16, 13, true), (14, 13, true), (12, 13, true)],
      [(14, 2, false)],
      [(9, 1, false)],
      [(7, 1, false)],
      [(5, 1, false)],
      [(3, 1, false)],
      [(1, 1, false)],
      [(1, 0, false)]]
  | 19 => [
      [(20, 14, true), (18, 14, true), (16, 14, true), (14, 14, true), (12, 14, true)],
      [(16, 14, true), (14, 14, true), (12, 14, true)],
      [(12, 2, false)],
      [(8, 1, false)],
      [(6, 1, false)],
      [(4, 1, false)],
      [(2, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 20 => [
      [(18, 15, true), (16, 15, true), (14, 15, true), (12, 15, true)],
      [(14, 15, true), (12, 15, true)],
      [(10, 2, false)],
      [(7, 1, false)],
      [(5, 1, false)],
      [(3, 1, false)],
      [(1, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 21 => [
      [(16, 16, true), (14, 16, true), (12, 16, true)],
      [(12, 16, true)],
      [(9, 1, false)],
      [(6, 1, false)],
      [(4, 1, false)],
      [(2, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 22 => [
      [(14, 17, true), (12, 17, true)],
      [(10, 2, false)],
      [(8, 1, false)],
      [(5, 1, false)],
      [(3, 1, false)],
      [(1, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 23 => [
      [(12, 18, true)],
      [(9, 1, false)],
      [(7, 1, false)],
      [(4, 1, false)],
      [(2, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 24 => [
      [(10, 2, false)],
      [(8, 1, false)],
      [(6, 1, false)],
      [(3, 1, false)],
      [(1, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 25 => [
      [(8, 2, false)],
      [(7, 1, false)],
      [(5, 1, false)],
      [(2, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 26 => [
      [(7, 1, false)],
      [(6, 1, false)],
      [(4, 1, false)],
      [(1, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 27 => [
      [(6, 1, false)],
      [(5, 1, false)],
      [(3, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 28 => [
      [(5, 1, false)],
      [(4, 1, false)],
      [(2, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 29 => [
      [(4, 1, false)],
      [(3, 1, false)],
      [(1, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 30 => [
      [(3, 1, false)],
      [(2, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | 31 => [
      [(2, 1, false)],
      [(1, 1, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)],
      [(1, 0, false)]]
  | _ => []

private def entry (n d c : ℕ) : ℕ × ℕ × Bool :=
  ((data n).getD d []).getD c (0, 0, false)

private def value (n d c : ℕ) := (entry n d c).1
private def cut (n d c : ℕ) := (entry n d c).2.1
private def marked (n d c : ℕ) := (entry n d c).2.2
private def bin (n k : ℕ) := n.descFactorial k / k.factorial

private def enough (n d c L : ℕ) : Prop :=
  L ≤ value (n-1) d c ∧ (d = 0 ∨ L ≤ value n (d-1) c)

private instance (n d c L : ℕ) : Decidable (enough n d c L) := by
  unfold enough
  infer_instance

private def fits (n d c L z : ℕ) : Prop :=
  L + (n-7+d) * bin (n-1) 4 + c * (n-4) ≤
    bin n 5 * 2 + bin (n-1) 4 * d + (n-7+d)*z

private instance (n d c L z : ℕ) : Decidable (fits n d c L z) := by
  unfold fits
  infer_instance

private def valid (n d c : ℕ) : Prop :=
  let L := value n d c
  let a := cut n d c
  (c = 0 → 1 ≤ L) ∧
    (L = 0 ∨ if n = 10 then L ≤ 126 - 6*c else
      0 < loss n a ∧
      if marked n d c then
        13 ≤ n ∧ n ≤ 23 ∧ a = n-5 ∧ c < 6 ∧
        fits n d c L (min (loss n a) (bin (n-6) 4 + 2 * bin (n-7) 3 - a)) ∧
        enough n d c (L+2) ∧ enough n d (c+1) L
      else
        fits n d c L (loss n a) ∧ enough n d c (L+a))

private instance (n d c : ℕ) : Decidable (valid n d c) := by
  unfold valid
  dsimp only
  infer_instance

private def check : Bool :=
  (List.range 22).all fun i =>
    (List.range 9).all fun d =>
      (List.range 7).all fun c => decide (valid (10+i) d c)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem check_ok : check = true := by decide +kernel

private theorem valid_of_range {n d c : ℕ} (hn : 10 ≤ n) (hn' : n ≤ 31)
    (hd : d ≤ 8) (hc : c ≤ 6) : valid n d c := by
  have h1 := List.all_eq_true.mp check_ok (n-10) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 d (List.mem_range.mpr (by omega))
  have h3 := List.all_eq_true.mp h2 c (List.mem_range.mpr (by omega))
  rw [show 10 + (n - 10) = n by omega] at h3
  exact of_decide_eq_true h3

/-- The incidence comparison used to justify a loss threshold. -/
def prices (n d c L z : ℕ) : Prop :=
  L + (n-7+d) * (n-1).choose 4 + c * (n-4) ≤
    n.choose 5 * 2 + (n-1).choose 4 * d + (n-7+d)*z

private theorem bin_eq : bin = Nat.choose :=
  funext fun n => funext fun k => (Nat.choose_eq_descFactorial_div_factorial n k).symm

private theorem fits.prices {n d c L z : ℕ} (h : fits n d c L z) :
    prices n d c L z := by
  unfold fits at h
  rw [bin_eq] at h
  exact h

/-- Any predicate satisfying the five recurrence rules has a positive
uncredited bound throughout the required rectangle. -/
theorem positive (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (zero : ∀ n d c, P n d c 0)
    (mono : ∀ {n d c L l}, P n d c L → l ≤ L → P n d c l)
    (base : ∀ {d c L}, L ≤ 126 - 6*c → P 10 d c L)
    (plain : ∀ {n d c L a}, 11 ≤ n → n ≤ 31 → 0 < loss n a →
      prices n d c L (loss n a) →
      P (n-1) d c (L+a) → (0 < d → P n (d-1) c (L+a)) → P n d c L)
    (core : ∀ {n d c L a}, 13 ≤ n → n ≤ 23 → a = n-5 →
      prices n d c L (min (loss n a) (R n - a)) →
      P (n-1) d c (L+2) → (0 < d → P n (d-1) c (L+2)) →
      P (n-1) d (c+1) L → (0 < d → P n (d-1) (c+1) L) → P n d c L)
    {n d : ℕ} (hn : 10 ≤ n) (hn' : n ≤ 31) (hd : d ≤ 8) : P n d 0 1 := by
  suffices main : ∀ (t n d c : ℕ), n+d = t → 10 ≤ n → n ≤ 31 → d ≤ 8 → c ≤ 6 →
      P n d c (value n d c) from
    mono (main _ n d 0 rfl hn hn' hd (by decide))
      ((valid_of_range hn hn' hd (show 0 ≤ 6 by decide)).1 rfl)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro n d c ht hn hn' hd hc
    have step := (valid_of_range hn hn' hd hc).2
    rcases step with he | step
    · rw [he]
      exact zero _ _ _
    by_cases hten : n = 10
    · rw [ite_eq_left hten] at step
      subst n
      exact base step
    rw [ite_eq_right hten] at step
    have lower {j l : ℕ} (hj : j ≤ 6) (hl : enough n d j l) :
        P (n-1) d j l ∧ (0 < d → P n (d-1) j l) := by
      constructor
      · exact mono (ih (n-1+d) (by omega) _ _ _ rfl (by omega) (by omega) hd hj) hl.1
      · intro hpos
        exact mono (ih (n+(d-1)) (by omega) _ _ _ rfl hn hn' (by omega) hj)
          (hl.2.resolve_left (by omega))
    obtain ⟨hz, rest⟩ := step
    split at rest
    · obtain ⟨h13,h23,ha,hc',hi,h1,h2⟩ := rest
      have hm := lower hc h1
      have hm' := lower hc' h2
      rw [bin_eq] at hi
      exact core h13 h23 ha hi.prices hm.1 hm.2 hm'.1 hm'.2
    · have hm := lower hc rest.2
      exact plain (by omega) hn' hz rest.1.prices hm.1 hm.2


end K5.Numeric
