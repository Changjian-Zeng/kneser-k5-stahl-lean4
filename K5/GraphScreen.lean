import K5.Graph

/-!
# Excluding the interval from 48 to 60

Weight the inequality for independent sets by 40 and the total capacity
inequality by 11. The remaining coefficient of the number of large-diversity
classes has the correct sign throughout the interval.
-/

namespace K5
open Finset

namespace GraphBound

private def binom (n k : ℕ) := n.descFactorial k / k.factorial

private def lower (v e : ℕ) :=
  let a := v^2
  let b := v + 2*e
  (a*(a-b)*(a-2*b)*(a-3*b)*(a-4*b) + 120*v^5 - 1)/(120*v^5)

private theorem lower_eq : lower = J := by
  funext v e
  simp [lower,J,prod_range_succ]

private def test (n d : ℕ) :=
  let v := n-d
  let t := n-9+d
  let h := fun i => binom (i-1) 4 - binom (i-6) 4 + 1
  let f := fun i => binom (i-1) 4 - binom (i-4) 4 + binom (i-4) 2
  let a := h n + (n-4)
  decide (8*f v + 11*f n ≤ 11*a) &&
  (List.range 291).all (fun e =>
    decide (55*(t*a + binom v 5) + 40*(t*(n-4)) <
      55*(binom n 5 + binom (n-1) 4*d) + 95*lower v e + 11*(e*(h v - 1))))

set_option maxHeartbeats 10000000 in
private theorem checked :
    (List.range 13).all (fun i => (List.range 3).all fun j => test (48+i) (5+j)) = true := by
  decide +kernel

theorem exclude {n d t e g : ℕ} (hn : 48 ≤ n) (hu : n ≤ 60) (hd : 5 ≤ d) (hd' : d ≤ 7)
    (ht : t = n-9+d) (he : e ≤ 5*t) (hg : g ≤ t)
    (h1 : J (n-d) e ≤ t*(n-4)+g*F (n-d))
    (h2 : 5*(n.choose 5 + (n-1).choose 4*d + J (n-d) e) + e*(H (n-d)-1) ≤
      5*((t-g)*(H n+(n-4)) + g*F n + (n-d).choose 5)) : False := by
  have hi := List.all_eq_true.mp checked (n-48) (List.mem_range.mpr (by omega))
  have hj := List.all_eq_true.mp hi (d-5) (List.mem_range.mpr (by omega))
  rw [show 48+(n-48) = n by omega,show 5+(d-5) = d by omega] at hj
  have hb : binom = Nat.choose := funext fun i => funext fun k =>
    (Nat.choose_eq_descFactorial_div_factorial i k).symm
  unfold test at hj
  rw [hb,lower_eq] at hj
  obtain ⟨hr,hc⟩ := Bool.and_eq_true_iff.mp hj
  have hc' := of_decide_eq_true (List.all_eq_true.mp hc e (List.mem_range.mpr (by omega)))
  change 55*((n-9+d)*(H n + (n-4)) + (n-d).choose 5) + 40*((n-9+d)*(n-4)) <
    55*(n.choose 5 + (n-1).choose 4*d) + 95*J (n-d) e + 11*(e*(H (n-d)-1)) at hc'
  rw [← ht] at hc'
  have hr' : 8*F (n-d) + 11*F n ≤ 11*(H n+(n-4)) := of_decide_eq_true hr
  have h3 := Nat.mul_le_mul_left g hr'
  rw [Nat.mul_add,Nat.mul_left_comm g 8,Nat.mul_left_comm g 11,Nat.mul_left_comm g 11] at h3
  have h4 := Nat.mul_le_mul_right (H n+(n-4)) hg
  rw [Nat.sub_mul] at h2
  omega

end GraphBound

theorem graph_exclusion {n d : ℕ} (hn : 48 ≤ n) (hu : n ≤ 60) (hd : 5 ≤ d) (hd' : d ≤ 7)
    (w : PointWeight n) (P : PaletteAssignment n (n-9+d)) (hw : (∑ i,w i)=d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hc : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card)
    (cap : ∀ G : ColorFamily n, IsIntersecting G →
      (∀ x : Fin n, n-3 ≤ (G.filter fun A => x ∉ A.val).card) →
      ∀ U : Finset (Fin n), 41 ≤ U.card → (G.filter fun A => A.val ⊆ U).card ≤ F U.card) :
    False := by
  obtain ⟨e,g,he,hg,h1,h2⟩ := graph_screen hn hu hd hd' w P hw hp hz hc cap
  exact GraphBound.exclude hn hu hd hd' rfl he hg h1 h2

end K5
