import K5.Weighted.Exact
import K5.Tail

/-!
# Uniform tests and additive weights

The parameter `q` is the number of full fivefold colorings in a demand
of `5*q+1`. The tests are propositions, with no assertion that any of
the outstanding instances have been decided.
-/

namespace K5

def Test (n q : ℕ) : Prop :=
  ∀ {t : ℕ} (P : PaletteAssignment n t),
    IsWeightedColoring (fun _ => 5*q+1) P → n*q + (n-10) + 2 ≤ t

def Tests : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 79 → Test n (maxWeight n)

def FixedTests : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 79 → Test n 18

theorem maxWeight_le {n : ℕ} (_hn : 12 ≤ n) : maxWeight n ≤ 18 := by
  have aux {p : Prop} [Decidable p] {a b : ℕ} (ha : a ≤ 18) (hb : b ≤ 18) :
      (if p then a else b) ≤ 18 := by split <;> assumption
  unfold maxWeight
  repeat' first | apply aux | decide

/-- A lossless separated assignment contains an exact coloring. -/
theorem trim_lossless {n t : ℕ} (d : Vertex n → ℕ) (P : PaletteAssignment n t)
    (hp : Separated P) (hs : shortfall d P = 0) :
    ∃ Q : PaletteAssignment n t, IsWeightedColoring d Q := by
  have hA (A : Vertex n) : d A ≤ (P A).card := by
    have h := Finset.single_le_sum (f := fun B => d B - (P B).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ A)
    unfold shortfall at hs
    omega
  obtain ⟨Q,hQ⟩ := Classical.axiomOfChoice fun A => Finset.exists_subset_card_eq (hA A)
  exact ⟨Q,fun A => (hQ A).2,fun A B hab => (hp hab).mono (hQ A).1 (hQ B).1⟩

/-- Append `q-w i` new star colors at point `i`. This brings every
vertex demand up to `5*q+1` and preserves the size of the saving. -/
theorem from_test {n t q : ℕ} (_hn : 10 ≤ n) (htest : Test n q)
    (w : PointWeight n) (hw : ∀ i, w i ≤ q) (P : PaletteAssignment n t)
    (hp : Separated P) (hs : shortfall (weightedDemand 1 w) P = 0) :
    (∑ i, w i) + (n-10) + 2 ≤ t := by
  let v : PointWeight n := fun i => q - w i
  unfold PointWeight at w v
  have hsum (S : Finset (Fin n)) : S.sum w + S.sum v = S.card * q := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ S, q := Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hw i)
      _ = _ := by simp
  obtain ⟨Q,hQ⟩ := trim_lossless _ P hp hs
  obtain ⟨R,hR⟩ := Stahl.append_stars _ Q hQ v
  have he : (fun A : Vertex n => weightedDemand 1 w A + A.val.sum v) =
      (fun _ => 5*q+1) := by
    funext A
    unfold weightedDemand
    rw [Nat.add_assoc, hsum, A.property, Nat.add_comm]
  rw [he] at hR
  have hh := htest R hR
  have htot := hsum Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at htot
  change (∑ i, w i) + (∑ i, v i) = n*q at htot
  omega

/-- A test with more full layers implies the same test with fewer layers. -/
theorem Test.mono {n p q : ℕ} (h : Test n q) (hn : 10 ≤ n) (hp : p ≤ q) :
    Test n p := by
  intro t P hP
  let w : PointWeight n := fun _ => p
  have he : weightedDemand 1 w = (fun _ => 5*p+1) := by
    funext A
    simp [weightedDemand,w,A.property,Nat.add_comm]
  have hs : shortfall (weightedDemand 1 w) P = 0 := by
    rw [he]
    unfold shortfall
    exact Finset.sum_eq_zero fun A _ => by rw [hP.1]; simp
  have hl := from_test hn h w (fun _ => hp) P hP.2 hs
  simpa [w] using hl

theorem FixedTests.tests (h : FixedTests) : Tests :=
  fun n hn hh => Test.mono (h n hn hh) (by omega) (maxWeight_le hn)

end K5
