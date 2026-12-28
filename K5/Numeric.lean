import Mathlib.Data.Nat.Choose.Basic

/-!
## Numerical cuts for five-sets

The entries prescribe sufficient losses relative to one full star for
families of diversity strictly greater than the cut. The table only
specifies the desired inequalities. No assertion about arbitrary
intersecting families follows from its evaluation alone.
-/

namespace K5.Numeric

/-- The columns are indexed by the five cuts `0, 1, 2, n-5, n-4`.
A zero entry is unused. -/
def row : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 11 => (4, 7, 8, 10, 0)
  | 12 => (14, 23, 26, 37, 0)
  | 13 => (34, 53, 62, 81, 86)
  | 14 => (67, 102, 117, 136, 159)
  | 15 => (0, 168, 184, 232, 264)
  | 16 => (209, 274, 297, 402, 406)
  | 17 => (324, 417, 449, 592, 0)
  | 18 => (477, 647, 697, 830, 0)
  | 19 => (709, 899, 963, 1128, 0)
  | 20 => (970, 1212, 1293, 1496, 0)
  | 21 => (1357, 1697, 0, 1942, 0)
  | 22 => (1768, 2184, 2320, 2476, 0)
  | 23 => (2369, 2927, 0, 3110, 0)
  | 24 => (2979, 3641, 3856, 0, 0)
  | 25 => (3865, 4475, 4724, 0, 0)
  | 26 => (4731, 5727, 0, 0, 0)
  | 27 => (5981, 6878, 0, 0, 0)
  | 28 => (7167, 8191, 0, 0, 0)
  | 29 => (8518, 9680, 0, 0, 0)
  | 30 => (10451, 11360, 0, 0, 0)
  | 31 => (12227, 13246, 0, 0, 0)
  | _ => (0, 0, 0, 0, 0)

/-- Required loss for the ordinary diversity step. -/
def loss (n a : ℕ) : ℕ :=
  if a = 0 then (row n).1 else
  if a = 1 then (row n).2.1 else
  if a = 2 then (row n).2.2.1 else
  if a = n-5 then (row n).2.2.2.1 else
  if a = n-4 then (row n).2.2.2.2 else 0

theorem loss_cases {n a : ℕ} (h : 0 < loss n a) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = n-5 ∨ a = n-4 := by
  unfold loss at h
  split_ifs at h <;> omega

/-- Number of forbidden traces required in the branch without a common four-set. -/
def R (n : ℕ) : ℕ := (n-6).choose 4 + 2 * (n-7).choose 3

end K5.Numeric
