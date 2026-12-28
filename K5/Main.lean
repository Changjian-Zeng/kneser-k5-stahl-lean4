import K5.Diversity
import K5.Reduction
import K5.Twelve

/-!
# Exact multicoloring for five-uniform Kneser graphs

The additive convention is `5*q+r`, with `q ≥ 0` and `1 ≤ r ≤ 5`.
The four residues `2 ≤ r ≤ 5` require no finite tests. In subtractive
notation these are the multiplicities `5*Q-j` with `0 ≤ j ≤ 3`.
-/

namespace K5

open Stahl

def Exact {n : ℕ} (d : Vertex n → ℕ) (b : ℕ) : Prop :=
  (∃ P : PaletteAssignment n b, IsWeightedColoring d P) ∧
  ∀ ⦃t : ℕ⦄ (P : PaletteAssignment n t), IsWeightedColoring d P → b ≤ t

def Full : Prop :=
  ∀ {n : ℕ}, 10 ≤ n → ∀ (w : PointWeight n) (q r : ℕ), 1 ≤ r → r ≤ 5 →
    Exact (weightedDemand (5*q+r) w) (target w q r)

variable {n : ℕ}

/-- Transfer a shortfall obstruction at the base multiplicity to all higher
residues by lowering. A smaller coloring can be padded with unused colors. -/
theorem exact_of_base {b k : ℕ} (hn : 10 ≤ n) (hk : k + 2*b = 11)
    (w : PointWeight n) (q r : ℕ) (hb : b ≤ r) (hr : r ≤ 5)
    (low : ∀ d, Credit.Bound b n (n-k+d) d 0 1) :
    Exact (weightedDemand (5*q+r) w) (target w q r) := by
  refine ⟨upper hn w q r hr,?_⟩
  intro t P hp
  rw [raised_demand] at hp
  let z := raised w q
  have hsplit : weightedDemand r z = fun A => weightedDemand b z A + (r-b) := by
    funext A
    unfold weightedDemand
    omega
  rw [hsplit] at hp
  obtain ⟨ht,Q,hq⟩ := lower_many hn (weightedDemand b z) (r-b) P hp
  by_contra! hbad
  let d := ∑ i, z i
  have hd : d = (∑ i, w i) + n*q := raised_sum w q
  have he : t - 2*(r-b) ≤ n-k+d := by
    unfold target at hbad
    omega
  let e := Fin.castLEEmb he
  let R := fun A => (Q A).map e
  have hs : Separated R := fun _ _ h => (Finset.disjoint_map e).mpr (hq.2 h)
  have hzero : shortfall (weightedDemand b z) R = 0 := by simp [shortfall,R,hq.1]
  have h := (low d).shortfall z R rfl hs
  omega

/-- Unconditional weighted theorem for all four resolved residues. -/
theorem weighted_four_residues (hn : 10 ≤ n) (w : PointWeight n)
    (q r : ℕ) (hr : 2 ≤ r) (h5 : r ≤ 5) :
    Exact (weightedDemand (5*q+r) w) ((∑ i, w i) + n*q + (n-10) + 2*r) :=
  exact_of_base (k:=7) hn (by decide) w q r hr h5 (fun _ => two_bound profile hn)

theorem weighted_defects (hn : 10 ≤ n) (w : PointWeight n)
    (Q j : ℕ) (hQ : 1 ≤ Q) (hj : j ≤ 3) :
    Exact (weightedDemand (5*Q-j) w) ((∑ i, w i) + (Q*n - 2*j)) := by
  have he := weighted_four_residues hn w (Q-1) (5-j) (by omega) (by omega)
  rw [show 5*(Q-1)+(5-j) = 5*Q-j by omega,
    Nat.mul_sub, Nat.mul_one, Nat.mul_comm n Q] at he
  have := Nat.mul_le_mul_right n hQ
  rw [Nat.one_mul] at this
  rwa [show (∑ i, w i) + (Q*n-n) + (n-10) + 2*(5-j) =
      (∑ i, w i) + (Q*n-2*j) by omega] at he

theorem zero_demand (s : ℕ) :
    weightedDemand (n:=n) s (fun _ => 0) = fun _ => s := by
  funext A
  simp [weightedDemand]

theorem constant_defects (hn : 10 ≤ n) (Q j : ℕ) (hQ : 1 ≤ Q) (hj : j ≤ 3) :
    Exact (n:=n) (fun _ => 5*Q-j) (Q*n - 2*j) := by
  simpa [zero_demand] using weighted_defects hn (fun _ => 0) Q j hQ hj

theorem of_tests (h : Tests) : Full := by
  intro m hm w q r hr h5
  exact exact_of_base (k:=9) hm (by decide) w q r hr h5
    fun _ => one_bound hm fun v hv _ hu => h v hv hu

theorem Full.test (h : Full) (hn : 10 ≤ n) (q : ℕ) : Test n q := by
  have h0 := h hn (fun _ => 0) q 1 (by decide) (by decide)
  simp [zero_demand,target] at h0
  exact h0.2

/-- The tests are equivalent targets. No proof of all the tests is assumed
anywhere in the four-residue theorem. -/
theorem finite_equivalence : Full ↔ Tests :=
  ⟨fun h _ hn _ => h.test (by omega) _, of_tests⟩

theorem fixed_equivalence : Full ↔ FixedTests :=
  ⟨fun h _ hn _ => h.test (by omega) _, fun h => of_tests h.tests⟩

theorem through_eleven (hn : 10 ≤ n) (hu : n ≤ 11) (w : PointWeight n)
    (q r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Exact (weightedDemand (5*q+r) w) (target w q r) :=
  exact_of_base (k:=9) hn (by decide) w q r hr h5
    (fun _ => one_bound hn fun _ _ _ _ => by omega)

/-- The small-weight implication isolates the exceptional base at order twelve. -/
theorem twelve_of_small (hs : Twelve.Small) (w : PointWeight 12)
    (q r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Exact (weightedDemand (5*q+r) w) (target w q r) := by
  refine exact_of_base (k:=9) (by decide) (by decide) w q r hr h5 fun d =>
    Credit.of_no_loss ?_
  intro v P hv hp hz
  exact Twelve.reduce hs (D:=d) (by omega) v P hv hp hz

theorem twelve_66_of_small (hs : Twelve.Small) :
    Exact (n:=12) (fun _ => 66) 160 := by
  simpa [zero_demand,target] using twelve_of_small hs (fun _ => 0) 13 1
    (by decide) (by decide)

end K5
