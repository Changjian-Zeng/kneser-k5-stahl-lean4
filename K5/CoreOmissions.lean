import K5.OrbitEstimate

/-!
# Four circular templates

The four positions are chosen so no stable five-set contains all four.
Summing the four incidence inequalities gives a coefficient at most 318
on each omission outside the core and zero on each omission through it.
-/

namespace K5
open Finset
namespace Cycle
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def b0 : Block := {8,9,10,11}
def p0 : ℕ → ℕ
  | 0 => 0
  | 1 => 72
  | 2 => 120
  | 3 => 0
  | _ => 0

theorem row0 : Valid b0 p0 := by unfold Valid; decide +kernel

def b1 : Block := {7,9,10,11}
def p1 : ℕ → ℕ
  | 0 => 30
  | 1 => 96
  | 2 => 65
  | 3 => 90
  | _ => 0

theorem row1 : Valid b1 p1 := by unfold Valid; decide +kernel

def b2 : Block := {6,8,10,11}
def p2 : ℕ → ℕ
  | 0 => 120
  | 1 => 78
  | 2 => 50
  | 3 => 135
  | _ => 0

theorem row2 : Valid b2 p2 := by unfold Valid; decide +kernel

def b3 : Block := {4,8,10,11}
def p3 : ℕ → ℕ
  | 0 => 90
  | 1 => 72
  | 2 => 75
  | 3 => 90
  | _ => 0

theorem row3 : Valid b3 p3 := by unfold Valid; decide +kernel

end Cycle
open Cycle

theorem off_core (J : Finset (Fin 12)) (hJ : J.card = 4)
    (Q : PaletteAssignment 12 3) (hp : Separated Q) :
    22 ≤ ∑ A : Vertex 12, (if J ⊆ A.val then 0 else 1 - (Q A).card) := by
  let f := fun A => 1 - (Q A).card
  have hit (σ : Equiv.Perm (Fin 12)) : 1 ≤ ∑ i : Slot, f (relabel σ (boardVertex i)) := by
    obtain ⟨i,hi⟩ := board_misses (by decide : 10 ≤ 12) Q hp σ
    have hle := single_le_sum
      (f := fun j => f (relabel σ (boardVertex j))) (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact le_trans (by simp [f,hi]) hle
  have h := Nat.add_le_add (Nat.add_le_add
    (estimate b0 J (by decide) hJ p0 row0 f hit)
    (estimate b1 J (by decide) hJ p1 row1 f hit)) (Nat.add_le_add
    (estimate b2 J (by decide) hJ p2 row2 f hit)
    (estimate b3 J (by decide) hJ p3 row3 f hit))
  simp only [← sum_add_distrib] at h
  suffices 1680 + 1680 + (1680 + 1680) ≤ 318 *
      ∑ A : Vertex 12, (if J ⊆ A.val then 0 else 1 - (Q A).card) by omega
  rw [mul_sum]
  refine h.trans (sum_le_sum fun A _ => ?_)
  simp only [← add_mul]
  split
  next hs => rw [inter_eq_right.mpr hs,hJ]; simp [p0,p1,p2,p3]
  next =>
    apply Nat.mul_le_mul_right
    have hu : ∀ j : Fin 5, p0 j + p1 j + (p2 j + p3 j) ≤ 318 := by decide
    have : (A.val ∩ J).card ≤ J.card := card_le_card inter_subset_right
    exact hu ⟨(A.val ∩ J).card,by omega⟩

theorem core_omissions (J : Finset (Fin 12)) (hJ : J.card = 4)
    (Q : PaletteAssignment 12 3) (hp : Separated Q) :
    20 ≤ ∑ A : Vertex 12, (if J ⊆ A.val then 0 else 1 - (Q A).card) :=
  le_trans (by decide) (off_core J hJ Q hp)

theorem omissions23 (Q : PaletteAssignment 12 3) (hp : Separated Q) :
    23 ≤ shortfall (weightedDemand 1 (fun _ => 0)) Q := by
  obtain ⟨i,hi⟩ := board_misses (by decide : 10 ≤ 12) Q hp (Equiv.refl _)
  let A := relabel (Equiv.refl _) (boardVertex i)
  obtain ⟨J,hj,hc⟩ := exists_subset_card_eq (show 4 ≤ A.val.card by rw [A.property]; decide)
  have hh := off_core J hc Q hp
  let f := fun V : Vertex 12 => 1 - (Q V).card
  have h1 : 1 ≤ ∑ V : Vertex 12, if J ⊆ V.val then f V else 0 := by
    apply le_trans _ (single_le_sum (f:=fun V : Vertex 12 => if J ⊆ V.val then f V else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ A))
    change Q A = ∅ at hi
    simp [hj,f,hi]
  have h := Nat.add_le_add h1 hh
  rw [← sum_add_distrib] at h
  refine le_trans h (sum_le_sum fun V _ => ?_)
  by_cases hv : J ⊆ V.val <;> simp [weightedDemand,f,hv]

end K5
