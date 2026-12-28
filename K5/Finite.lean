import K5.Minimal
import K5.PrefixTests
import K5.Merge
import K5.PointIncidence

/-!
# The remaining residue

Uniform tests are stated as exact optima. Their number is the size
of the closed integer interval from 13 to 47. The tests are open.
-/

namespace K5
open Finset Stahl
open scoped Classical

def LastFamily : Prop :=
  ∀ {n : ℕ}, 10 ≤ n → ∀ Q : ℕ, 1 ≤ Q → Exact (n:=n) (fun _ => 5*Q-4) (Q*n-8)

def UniformTests (q : ℕ) : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 47 → Exact (n:=n) (fun _ => 5*q+1) ((q+1)*n-8)

theorem Full.last (h : Full) : LastFamily := by
  intro n hn Q hQ
  have hd := h hn (fun _ => 0) (Q-1) 1 (by decide) (by decide)
  simp only [target,zero_demand,sum_const_zero,zero_add,Nat.mul_sub,Nat.mul_one,
    Nat.mul_comm n Q] at hd
  have := Nat.mul_le_mul_right n hQ
  rw [Nat.one_mul] at this
  rwa [show 5*Q-5+1 = 5*Q-4 by omega,show Q*n-n+(n-10)+2 = Q*n-8 by omega] at hd

theorem LastFamily.uniform (h : LastFamily) (q : ℕ) : UniformTests q := by
  intro n hn _
  have hu := h (show 10 ≤ n by omega) (q+1) (by omega)
  rwa [show 5*(q+1)-4 = 5*q+1 by omega] at hu

theorem UniformTests.test {q n : ℕ} (h : UniformTests q)
    (hn : 13 ≤ n) (hu : n ≤ 47) : Test n q := by
  have ht := (h n hn hu).2
  rw [Nat.add_mul,one_mul,Nat.mul_comm q n] at ht
  intro t P hp
  have := ht P hp
  omega

theorem bounded_reduction (h : ∀ {n d : ℕ}, 13 ≤ n → n ≤ 47 → 5 ≤ d → d ≤ 13 →
    d ≤ maxWeight n → ∀ (w : PointWeight n) (P : PaletteAssignment n (n-9+d)),
    (∑ i,w i) = d → IsWeightedColoring (weightedDemand 1 w) P →
    Uncentered P → 5 ≤ (univ.filter fun i : Fin n => w i ≠ 0).card →
    (∀ i, w i + 4 ≤ d) → Credit.Bound 1 n (n-9+(d-1)) (d-1) 0 1 → False) : Full := by
  apply small_orders
  intro n d hn hu hd hm w P hw hp hz hq hc hs ha ih
  by_cases he : 14 ≤ d
  · have bound : ∀ j : Fin 48, 14 ≤ maxWeight j.val → j.val ≤ 25 := by decide +kernel
    have h25 : n ≤ 25 := bound ⟨n,by omega⟩ (he.trans hm)
    exact Prefix.large_exclusion hn h25 he w P hw hp hz hc
  exact h hn hu hd (by omega) hm w P hw hq hc hs ha ih

/-- All additive demands are equivalent to 35 uniform tests at multiplicity 46. -/
theorem forty_six_equivalence : Full ↔ UniformTests 9 := by
  refine ⟨fun h => LastFamily.uniform (Full.last h) 9, ?_⟩
  intro ht
  apply bounded_reduction
  intro n d hn hu _ hd _ w P hw hp _ _ ha _
  have hb (i) : w i ≤ 9 := by have := ha i; omega
  have hz : shortfall (weightedDemand 1 w) P = 0 := by simp [shortfall,hp.1]
  have := from_test (by omega) (ht.test hn hu) w hb P hp.2 hz
  omega

theorem full_iff_last : Full ↔ LastFamily :=
  ⟨Full.last,fun h => forty_six_equivalence.mpr (h.uniform 9)⟩

theorem last_iff_46 : LastFamily ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 47 →
    Exact (n:=n) (fun _ => 46) (10*n-8) :=
  full_iff_last.symm.trans forty_six_equivalence

theorem test_count : (Icc 13 47 : Finset ℕ).card = 35 := by decide

end K5
