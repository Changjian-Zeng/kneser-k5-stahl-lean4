import K5.Core.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Incidence budget for a large total weight

At most three classes can have diversity above `n-4`. The surviving
classes contribute a price according to their diversity range. Only
the row at order eighteen needs a finer charge for diversity `n-4`.
-/

namespace K5.Prefix

def base (n : ℕ) := (n-6).choose 4 - 1
def second (n : ℕ) := (n-6).choose 4 + (n-7).choose 3 - 2 - base n
def medium (n : ℕ) := (n-5).choose 4 - (n-5) - base n
def edge (n : ℕ) := if n = 18 then 830 - base n else medium n
def large (n : ℕ) := (n-4).choose 4 - (n-4).choose 2 - base n

private def row : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 13 => (495,1287,34,19,28,28,56)
  | 14 => (715,2002,69,34,48,48,96)
  | 15 => (1001,3003,125,55,75,75,150)
  | 16 => (1365,4368,209,83,110,110,220)
  | 17 => (1820,6188,329,119,154,154,308)
  | 18 => (2380,8568,494,164,208,336,416)
  | 19 => (3060,11628,714,219,273,273,546)
  | 20 => (3876,15504,1000,285,350,350,700)
  | 21 => (4845,20349,1364,363,440,440,880)
  | 22 => (5985,26334,1819,454,544,544,1088)
  | 23 => (7315,33649,2379,559,663,663,1326)
  | 24 => (8855,42504,3059,679,798,798,1596)
  | 25 => (10626,53130,3875,815,950,950,1900)
  | _ => (0,0,0,0,0,0,0)

private theorem valid : ∀ n : ℕ, 13 ≤ n → n ≤ 25 →
    row n = ((n-1).choose 4,n.choose 5,base n,second n,
      medium n,edge n,large n) := by
  intro n hn hu
  interval_cases n <;> decide +kernel

private def check (t d x y z b : ℕ) (u : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  u.2.1 + u.1*d + t*u.2.2.1 + x*u.2.2.2.1 + y*u.2.2.2.2.1 + z*u.2.2.2.2.2.1 +
    b*u.2.2.2.2.2.2 ≤ t*u.1

set_option maxHeartbeats 3000000 in
theorem budget {n t d x y z b e : ℕ} (hn : 13 ≤ n) (hu : n ≤ 25)
    (ht : t = n-9+d) (hd : 14 ≤ d)
    (hc : n.choose 5 + (n-1).choose 4*d + t*base n + x*second n + y*medium n +
      z*edge n + b*large n ≤ t*(n-1).choose 4)
    (he : e + b ≤ t + x + y*(n-6) + z*(n-5))
    (h1 : b ≤ 1 → 126 ≤ e) (h2 : b = 2 → 60 ≤ e)
    (h3 : b = 3 → 23 ≤ e) :
    b = 3 ∧ d = 14 ∧ 16 ≤ n ∧ n ≤ 18 ∧ x = 0 ∧ y + z = 1 := by
  have h : check t d x y z b (row n) := by
    rw [show row n = _ from valid n hn hu]
    exact hc
  clear hc
  interval_cases n <;> norm_num [check,row] at h ht he <;> try omega
  by_cases hy : y ≤ 1 <;> by_cases hz : z = 0 <;> omega

end K5.Prefix
