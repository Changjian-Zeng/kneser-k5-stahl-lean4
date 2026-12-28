import K5.Main
import K5.Separation
import K5.BalanceChains
import K5.PatternBuild

namespace K5
open Stahl

theorem Pattern.impossible {m t : ℕ} (hm : 7 ≤ m) (ht : t+3=m) (p : Pattern m t) : False := by
  obtain ⟨v,h1,h2,h3⟩ := p.separating
  exact Pattern.contradiction hm ht p v h1 h2 h3

theorem three_units {n d : ℕ} (hn : 10 ≤ n) (hd : d ≤ 3) :
    Credit.Bound 1 n (n-9+d) d 0 1 := by
  apply Credit.of_no_loss
  intro w P hw hp hz
  obtain ⟨p⟩ := pattern_of_failure hn w P (by omega) (by omega) hp hz
  exact p.impossible (by omega) (by omega)

theorem small_twelve : Twelve.Small := by
  intro D t ht hd w P hw hp hz
  obtain ⟨p⟩ := pattern_of_failure (by decide) w P (by omega) (by omega) hp hz
  exact p.impossible (by decide) (by decide)

theorem twelve_weighted (w : PointWeight 12) (q r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Exact (weightedDemand (5*q+r) w) ((∑ i,w i) + 12*q + 2 + 2*r) :=
  twelve_of_small small_twelve w q r hr h5

theorem through_twelve {n : ℕ} (hn : 10 ≤ n) (hu : n ≤ 12) (w : PointWeight n)
    (q r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Exact (weightedDemand (5*q+r) w) (target w q r) := by
  by_cases h : n = 12
  · subst n; exact twelve_weighted w q r hr h5
  exact through_eleven hn (by omega) w q r hr h5

theorem twelve_constant (Q : ℕ) (hQ : 1 ≤ Q) :
    Exact (n:=12) (fun _ => 5*Q-4) (12*Q-8) := by
  have h := twelve_weighted (fun _ => 0) (Q-1) 1 (by decide) (by decide)
  rw [zero_demand,show 5*(Q-1)+1 = 5*Q-4 by omega] at h
  simp only [Finset.sum_const_zero, Nat.zero_add] at h
  rwa [show 12*(Q-1)+2+2*1 = 12*Q-8 by omega] at h

theorem kg12_5_66_eq_160 : Exact (n:=12) (fun _ => 66) 160 :=
  twelve_66_of_small small_twelve

/-- An obstruction can only require tests with total weight at least four. -/
theorem residual_equivalence :
    Full ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 65 → Test n (maxWeight n) := by
  constructor
  · exact fun h _ hn _ => h.test (by omega) _
  intro h n hn w q r hr h5
  refine exact_of_base (k:=9) hn (by decide) w q r hr h5 (fun d => one_reduce hn ?_)
  intro m e h12 _ h79 _ he
  by_cases h3 : e ≤ 3
  · exact three_units (by omega) h3
  by_cases hm : m = 12
  · subst m
    apply Credit.of_no_loss
    exact fun v P hw hp hz => Twelve.reduce small_twelve (D:=e) (by omega) v P hw hp hz
  have h65 : m ≤ 65 := by
    by_contra! h66
    have hh : maxWeight m ≤ 3 := by
      have small : ∀ j : Fin 80, 65 < j.val → maxWeight j.val ≤ 3 := by decide +kernel
      exact small ⟨m,by omega⟩ h66
    omega
  exact bound_of_test h12 he (h m (by omega) h65)

theorem three_units_weighted {n : ℕ} (hn : 10 ≤ n) (w : PointWeight n)
    (hd : (∑ i,w i) ≤ 3) (r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Exact (weightedDemand r w) ((∑ i,w i)+(n-10)+2*r) := by
  have h : ∀ d, d = ∑ i,w i → Credit.Bound 1 n (n-9+d) d 0 1 :=
    fun _ he => three_units hn (by omega)
  have htop := upper hn w 0 r h5
  simp only [target,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at htop
  refine ⟨htop,?_⟩
  intro t P hp
  have he : weightedDemand r w = fun A => weightedDemand 1 w A + (r-1) := by
    funext A; unfold weightedDemand; omega
  rw [he] at hp
  obtain ⟨_,Q,hQ⟩ := lower_many hn (weightedDemand 1 w) (r-1) _ hp
  by_contra! hlt
  let e := Fin.castLEEmb (show t-2*(r-1) ≤ n-9+∑ i,w i by omega)
  let R := fun A => (Q A).map e
  have hs : Separated R := fun _ _ h => (Finset.disjoint_map _).mpr (hQ.2 h)
  have := (h _ rfl).shortfall w R rfl hs
  simp [shortfall,R,hQ.1] at this

end K5
