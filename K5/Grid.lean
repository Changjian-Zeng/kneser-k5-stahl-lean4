import K5.Colex
import K5.Numeric

namespace K5.Shadow

/-- The interval up to this size admits direct one-point shadow estimates. -/
def limit (n : ℕ) : ℕ := if n = 11 then 108 else if n = 12 then 160 else (n-1).choose 3

/-- A decreasing list of colex ranks certifies every integer between consecutive ranks. -/
def covers (lo hi z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (hi < lo)
  | (b,v)::J =>
    if hi < b then covers lo hi z J
    else decide (hi+z ≤ v) && (decide (b ≤ lo) || covers lo (b-1) z J)

theorem covers_sound {lo hi z d : ℕ} {J : List (ℕ × ℕ)}
    (h : covers lo hi z J) (hl : lo ≤ d) (hr : d ≤ hi) :
    d + z ≤ evalJumps J d := by
  induction J generalizing hi with
  | nil => simp [covers] at h; omega
  | cons p J ih =>
    rcases p with ⟨b,v⟩
    simp only [covers] at h
    simp only [evalJumps]
    split
    · rw [ite_eq_right (by omega)] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      omega
    · split at h
      · exact ih h hr
      · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        exact ih (h.2.resolve_left (by omega)) (by omega)

def price (n a : ℕ) : ℕ :=
  if n = 11 ∧ a = 2 then 9 else
  if n = 12 ∧ a = 2 then 28 else
  if n = 12 ∧ a = 8 then 42 else Numeric.loss n a

theorem cuts {n a : ℕ} (h : 0 < price n a) :
    a ∈ [0,1,2,n-5,n-4] := by
  by_cases h1 : n = 11 ∧ a = 2
  · simp [h1.2]
  by_cases h2 : n = 12 ∧ a = 2
  · simp [h2.2]
  by_cases h3 : n = 12 ∧ a = 8
  · simp [h3.1,h3.2]
  simp [price,h1,h2,h3] at h
  simpa using Numeric.loss_cases h

def checks (n : ℕ) (J : List (ℕ × ℕ)) : Bool :=
  [0,1,2,n-5,n-4].all fun a =>
    decide (price n a = 0) || covers (a+1) (limit n) (price n a) J

def Row (n : ℕ) : Prop :=
  ∀ (A : Finset (Finset (Fin (n-1)))), (A : Set (Finset (Fin (n-1)))).Sized (n-6) →
    ∀ a : ℕ, 0 < price n a → a < A.card → A.card ≤ limit n →
      A.card + price n a ≤ (Finset.shadow^[(n-6)-4] A).card

theorem row_of_check {n : ℕ} (hn : 11 ≤ n)
    (J : List (ℕ × ℕ)) (W : List (Finset (Fin (n-1))))
    (hv : validColexWitnesses (n-6) ((n-6)-4) J W) (hc : checks n J) : Row n := by
  intro A hs a ha hl hr
  have hm : a ∈ [0,1,2,n-5,n-4] := cuts ha
  have hh := List.all_eq_true.mp hc a hm
  simp [ha.ne'] at hh
  exact (covers_sound hh hl hr).trans (evalJumps_colex_sound (by omega) J W hv A hs)

def CrossRow (n : ℕ) : Prop :=
  ∀ (A : Finset (Finset (Fin (n-2)))), (A : Set (Finset (Fin (n-2)))).Sized (n-6) →
    (n-3).choose 3 ≤ A.card → (n-3).choose 4 ≤ (Finset.shadow^[(n-6)-4] A).card

end K5.Shadow
