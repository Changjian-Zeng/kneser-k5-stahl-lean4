import K5.PrefixBudget
import K5.GainBase

namespace K5.Limit
open K5.Prefix

def few (n : ℕ) := (n-6).choose 4 + 2*(n-7).choose 3 - 8 - base n
def many (n : ℕ) := (n-6).choose 4 + 2*(n-7).choose 3 + extraGain n - (n-4) - base n
def free (n : ℕ) := (n-9+13)*(n-1).choose 4 -
  (n.choose 5 + (n-1).choose 4*13 + (n-9+13)*base n)

private def row : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
  | 15 => (628,55,75,105,122,150)
  | 16 => (1007,83,110,161,191,220)
  | 17 => (1463,119,154,233,271,308)
  | 18 => (1984,164,208,323,370,416)
  | 19 => (2550,219,273,433,490,546)
  | 20 => (3132,285,350,565,633,700)
  | 21 => (3691,363,440,721,801,880)
  | 22 => (4177,454,544,903,996,1088)
  | 23 => (4528,559,663,1113,1220,1326)
  | _ => (0,0,0,0,0,0)

private theorem valid {n : ℕ} (hn : 15 ≤ n) (hu : n ≤ 23) :
    row n = (free n, second n, medium n, few n, many n, large n) := by
  interval_cases n <;> decide +kernel

private def check (x y r z b : ℕ) (u : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Prop :=
  x*u.2.1 + y*u.2.2.1 + r*u.2.2.2.1 + z*u.2.2.2.2.1 + b*u.2.2.2.2.2 ≤ u.1

/- After discarding the four most expensive classes, the prefix
has only unit prices, with at most one exception. -/
set_option maxHeartbeats 4000000 in
theorem shape {n t x y r z b : ℕ} (hn : 15 ≤ n) (hu : n ≤ 23) (ht : t = n-9+13)
    (hc : x*second n + y*medium n + r*few n + z*many n + b*large n ≤ free n)
    (h1 : b ≤ 1 → 126 + b ≤ t+x+y*7+r*7+z*(n-5))
    (h2 : b = 2 → 60 + b ≤ t+x+y*7+r*7+z*(n-5))
    (h3 : b = 3 → 42 + b ≤ t+x+y*7+r*7+z*(n-5)) :
    b+z=4 ∧ r=0 ∧ x+y≤1 ∧ n+x≤21 ∧ (y=1 → n≤20) := by
  have h : check x y r z b (row n) := by rw [valid hn hu]; exact hc
  clear hc
  interval_cases n <;> norm_num [check,row] at h ht h1 h2 h3 <;>
    by_cases hb : b ≤ 1 <;> try omega
  all_goals by_cases h' : b = 2 <;> try omega
  all_goals by_cases h'' : b = 3 <;> try omega
  all_goals by_cases hy : y = 0 <;> try omega
  all_goals by_cases hz : z = 0 <;> try omega
  all_goals by_cases hr : r = 0 <;> omega

end K5.Limit
