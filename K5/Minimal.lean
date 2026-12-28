import K5.Support
import K5.GraphScreen
import K5.RestrictDeep

/-!
# Reduction to uncentered assignments

Induct first on the order and then on the total weight. Every centered
color permits a strict descent. In a remaining failure the scalar bound
and four-point support theorem force the order into [13,60]. A graph
on the zero-weight points excludes all orders above 47.
-/

namespace K5
open Finset
open scoped Classical

def Uncentered {n t : ℕ} (P : PaletteAssignment n t) : Prop :=
  ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card

theorem minimal_reduction (h : ∀ {m e : ℕ}, 13 ≤ m → m ≤ 79 → 1 ≤ e →
    e ≤ maxWeight m → ∀ (v : PointWeight m) (P : PaletteAssignment m (m-9+e)),
    (∑ i,v i) = e → Separated P → shortfall (weightedDemand 1 v) P = 0 →
    IsWeightedColoring (weightedDemand 1 v) P → Uncentered P → Credit.Bound 1 m (m-9+(e-1)) (e-1) 0 1 → False) : Full := by
  have bound : ∀ n : ℕ, 10 ≤ n → ∀ d, Credit.Bound 1 n (n-9+d) d 0 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn d
      apply one_reduce hn
      intro m e h12 hmn h79 he hm
      clear he
      by_cases hlt : m < n
      · exact ih m hlt (by omega) _
      have : m = n := by omega
      subst m
      induction e with
      | zero => exact three_units hn (by decide)
      | succ e id =>
        apply Credit.of_no_loss
        intro w R hw hR hzero
        obtain ⟨P,hq'⟩ := trim_lossless _ R hR hzero
        have hp := hq'.2
        have hz : shortfall (weightedDemand 1 w) P = 0 := by simp [shortfall,hq'.1]
        by_cases hsmall : n = 12
        · subst n
          exact Twelve.reduce small_twelve (D:=e+1) (by omega) w P hw hp hz
        by_cases hc : Uncentered P
        · exact h (by omega) h79 (by omega) hm w P hw hp hz hq' hc (id (by omega))
        unfold Uncentered at hc
        push Not at hc
        obtain ⟨c,x,hx⟩ := hc
        have hf : ∀ A ∈ colorClass P c, x ∉ A.val → 1 ≤ (0:ℕ) + 0 := by
          intro A ha hxa
          exact ((Nat.not_lt.mpr (card_pos.mpr ⟨A,mem_filter.mpr ⟨ha,hxa⟩⟩)) hx).elim
        obtain ⟨u,g,v,Q,hq,hl,hr⟩ := Credit.peel (s:=1) (C:=fun _ => 0)
          (j:=c) (x:=x) w P hp (fun _ => 0) (fun _ => 0) hf
        have ho : shortfall (weightedDemand 1 v) Q = 0 := by
          unfold shortfall at hz ⊢
          simpa [Credit.loss,hz] using hl
        rcases hr with ⟨rfl,hv⟩ | ⟨rfl,hv⟩
        · have b := ih (n-1) (by omega) (by omega) (e+1)
          rw [show n-1-9+(e+1) = n-9+(e+1)-1 by omega] at b
          have := b.shortfall v Q (by omega) hq
          omega
        · have b := id (by omega)
          rw [show u-9+e = u-9+(e+1)-1 by omega] at b
          have := b.shortfall v Q (by omega) hq
          omega
  intro n hn w q r h1 h5
  exact exact_of_base (k:=9) hn (by decide) w q r h1 h5 (bound n hn)

/-- The four support theorem and the graph estimate confine every
remaining uncentered obstruction to 35 possible orders. -/
theorem small_orders (h : ∀ {n d : ℕ}, 13 ≤ n → n ≤ 47 → 5 ≤ d → d ≤ maxWeight n →
    ∀ (w : PointWeight n) (P : PaletteAssignment n (n-9+d)),
    (∑ i,w i) = d → Separated P → shortfall (weightedDemand 1 w) P = 0 →
    IsWeightedColoring (weightedDemand 1 w) P → Uncentered P → 5 ≤ (univ.filter fun i : Fin n => w i ≠ 0).card → (∀ i, w i + 4 ≤ d) →
    Credit.Bound 1 n (n-9+(d-1)) (d-1) 0 1 → False) : Full := by
  apply minimal_reduction
  intro n d hn hu _ hd w P hw hp hz hq' hc ih
  by_cases hs : (univ.filter fun i : Fin n => w i ≠ 0).card ≤ 4
  · have hh := four_support (show 10 ≤ n by omega) w hs
    rw [hw] at hh
    exact hh P hp hz
  have ha := four_other_weights w (by omega)
  simp only [hw] at ha
  obtain ⟨i,hi⟩ := card_pos.mp
    (show 0 < (univ.filter fun i : Fin n => w i ≠ 0).card by omega)
  have hi' := (mem_filter.mp hi).2
  have h5 : 5 ≤ d := by have := ha i; omega
  by_cases h47 : n ≤ 47
  · exact h hn h47 h5 hd w P hw hp hz hq' hc (by omega) ha ih
  have bounds : ∀ j : Fin 80, 48 ≤ j.val → maxWeight j.val ≤ 7 ∧
      (5 ≤ maxWeight j.val → j.val ≤ 60) := by decide +kernel
  obtain ⟨hm,hl⟩ := bounds ⟨n,by omega⟩ (show 48 ≤ n by omega)
  have h60 : n ≤ 60 := hl (h5.trans hd)
  exact graph_exclusion (by omega) h60 h5 (hd.trans hm) w P hw hp hz hc
    (restrict_deep (by omega) h60)

end K5
