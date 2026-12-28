import K5.CheckFlags
import K5.FourBuild
import K5.SupportTests

namespace K5

open Finset Stahl
open scoped Classical
namespace Pattern4
variable {m t D : ℕ}

open Classical in
noncomputable def assign (p : Pattern4 m t D) (z : Pair m) : Label t :=
  if p.Under z then p.lab z else ⟨0,∅,∅,orient z z.swap⟩

theorem exclude (p : Pattern4 m t D) (hm : 6 ≤ m) (ht : t = m+D-5) (hd : 4 ≤ D) : False := by
  refine p.from_labels hm ht hd p.assign ?_ ?_ ?_
  · intro z hs
    by_cases hu : p.Under z
    · simp only [assign,(p.under_swap _).mpr hu, hu,↓reduceIte]
      exact lab_rev hd hs hu
    · have hu' : ¬ p.Under z.swap := mt (p.under_swap z).mp hu
      simp only [assign, hu,hu',↓reduceIte,Prod.swap_swap,orient_rev hs.ne_swap.symm,Label.rev]
  · intro z hs
    unfold assign
    split
    next h => exact lab_sub hd hs h
    next => simp
  · intro C hs hc hh
    obtain ⟨y,hy,hn,he⟩ := hh
    have hu (z) (hz : z ∈ C) : p.Under z := ⟨y,hy,hn,he z hz⟩
    have hi : C.image p.assign = C.image p.lab := image_congr fun z hz => by simp [assign,hu z hz]
    rw [hi]
    exact (p.check_chain hd hs hc hu).ok hd

end Pattern4

/-- A fixed set of at most four points may carry arbitrary nonnegative weights. -/
theorem four_support : FourSupport := by
  intro n hn w hs P hp hz
  by_cases hd : (∑ i,w i) ≤ 3
  · have h := (three_units hn hd).shortfall w P rfl hp
    omega
  obtain ⟨p⟩ := pattern4_of_weight hn w P rfl hs hp hz
  exact p.exclude (by omega) (by omega) (by omega)

theorem support_four_weighted {n : ℕ} (hn : 10 ≤ n) (w : PointWeight n)
    (hs : (univ.filter fun i : Fin n => w i ≠ 0).card ≤ 4)
    (r : ℕ) (hr : 1 ≤ r) (h5 : r ≤ 5) :
    Exact (weightedDemand r w) ((∑ i,w i)+(n-10)+2*r) := by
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
  have hsep : Separated R := fun _ _ h => (Finset.disjoint_map e).mpr (hQ.2 h)
  exact four_support hn w hs R hsep (by simp [shortfall,R,hQ.1])

theorem support_reduction : Full ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 60 → Test n (maxWeight n - 4) :=
  support_equivalence four_support

theorem support_fixed_reduction : Full ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 60 → Test n 14 :=
  support_fixed_equivalence four_support

end K5
