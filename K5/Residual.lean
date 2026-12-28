import K5.Spike
import K5.Thirteen

/-!
# A sharp description of the remaining weight-nine configuration

Forty-one-fold tests handle every admissible profile except for a
single vector up to permutation. Its nonzero entries are 9,1,1,1,1.
Theorems in this file leave the tests and that profile open.
-/

namespace K5
open Finset Stahl
open scoped Classical

def SpikeTests : Prop :=
  ∀ {n : ℕ}, 15 ≤ n → n ≤ 23 → ∀ (x : Fin n) (U : Finset (Fin n)), U.card = 4 →
    x ∉ U → Exact (weightedDemand 1 (spike x U)) (n+5)

theorem Full.spikes (h : Full) : SpikeTests := by
  intro n hn _ x U hu hx
  have hh := h (show 10 ≤ n by omega) (spike x U) 0 1 (by decide) (by decide)
  unfold target at hh
  rw [spike_sum _ _ hu hx, Nat.mul_zero n,show 13+0+(n-10)+2*1 = n+5 by omega] at hh
  exact hh

/-- Extra restrictions on a potential counterexample after imposing
the forty-one-fold tests. -/
def SpikeObstruction : Prop :=
  ∃ (n : ℕ) (x : Fin n) (U : Finset (Fin n)) (P : PaletteAssignment n (n-9+13)),
    15 ≤ n ∧ n ≤ 23 ∧ U.card = 4 ∧ x ∉ U ∧
    IsWeightedColoring (weightedDemand 1 (spike x U)) P ∧ Uncentered P ∧
    5 * (univ.filter fun c => ((colorClass P c).filter fun A => x ∉ A.val).card = 1).card + 1 ≤
      n + 20 ∧
    10*(n-1).choose 4 + 4*(n-2).choose 3 ≤ ∑ c, ((colorClass P c).filter fun A => x ∈ A.val).card

theorem range_of_thirteen {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 47) (hm : 13 ≤ maxWeight n)
    (w : PointWeight n) (P : PaletteAssignment n (n-9+13)) (hw : ∑ i, w i = 13)
    (hp : IsWeightedColoring (weightedDemand 1 w) P) (hc : Uncentered P) :
    15 ≤ n ∧ n ≤ 23 := by
  have hbound : ∀ j : Fin 48, 13 ≤ maxWeight j.val → j.val ≤ 28 := by decide +kernel
  exact thirteen_range hn (hbound ⟨n,by omega⟩ hm) w P hw hp.2 (by simp [shortfall,hp.1]) hc

theorem of_41_and_no_spike (ht : UniformTests 8) (ho : ¬ SpikeObstruction) : Full := by
  apply bounded_reduction
  intro n d hn hu _ hd hm w P hw hp hc hs ha ih
  have hz : shortfall (weightedDemand 1 w) P = 0 := by simp [shortfall,hp.1]
  by_cases hb : ∀ i, w i ≤ 8
  · have := from_test (by omega) (ht.test hn hu) w hb P hp.2 hz
    omega
  push Not at hb
  obtain ⟨x,hx⟩ := hb
  have := ha x
  have h9 : w x = 9 := by omega
  have h13 : d = 13 := by omega
  subst h13
  obtain ⟨hl,hr⟩ := range_of_thirteen hn hu hm w P hw hp hc
  obtain ⟨U,hU,hxu,rfl⟩ := spike_shape w hw hs x h9
  have hlone := lone_count _ P hw hp x (by omega) ih
  have hreq := point_required hn _ P hw hz x
  rw [h9] at hlone hreq
  exact ho ⟨n,x,U,P,hl,hr,hU,hxu,hp,hc,hlone,hreq⟩

theorem spike_tests_suffice (h : SpikeTests) : ¬ SpikeObstruction := by
  rintro ⟨n,x,U,P,hn,hu,hU,hx,hp,_⟩
  have := (h hn hu x U hU hx).2 P hp
  omega

theorem forty_one_and_spikes : Full ↔ UniformTests 8 ∧ SpikeTests :=
  ⟨fun h => ⟨LastFamily.uniform (Full.last h) 8,Full.spikes h⟩,
   fun h => of_41_and_no_spike h.1 (spike_tests_suffice h.2)⟩

theorem obstruction_equivalence : Full ↔ UniformTests 8 ∧ ¬ SpikeObstruction :=
  ⟨fun h => ⟨LastFamily.uniform (Full.last h) 8,spike_tests_suffice (Full.spikes h)⟩,
   fun h => of_41_and_no_spike h.1 h.2⟩

/-- The row index can be lowered away from the weight-thirteen window. -/
def indexAt (n : ℕ) : ℕ :=
  min (maxWeight n - 4) (if 15 ≤ n ∧ n ≤ 23 then 9 else 8)

def RowTests : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 47 →
    Exact (n:=n) (fun _ => 5*indexAt n+1) ((indexAt n+1)*n-8)

theorem row_equivalence : Full ↔ RowTests := by
  refine ⟨fun h n hn hu => LastFamily.uniform (Full.last h) (indexAt n) n hn hu,?_⟩
  intro h
  apply bounded_reduction
  intro n d hn hu _ hd hm w P hw hp hc _ ha _
  have hb (i) : w i ≤ indexAt n := by
    have := ha i
    apply le_min (by omega)
    split
    · omega
    next h =>
      by_contra! hbad
      have e : d = 13 := by omega
      subst e
      exact h (range_of_thirteen hn hu hm w P hw hp hc)
  have ht : Test n (indexAt n) := by
    intro t Q hq
    have hv := (h n hn hu).2 Q hq
    rw [Nat.add_mul,one_mul,Nat.mul_comm (indexAt n) n] at hv
    omega
  have := from_test (by omega) ht w hb P hp.2 (by simp [shortfall,hp.1])
  omega

end K5
