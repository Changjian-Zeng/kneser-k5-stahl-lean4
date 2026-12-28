import K5.TwelvePrefixes
import K5.Diversity
import K5.Credit

/-! On twelve points two prefixes suffice to rule out
every uncentered obstruction of weight at least four. -/

namespace K5.Twelve

def Small : Prop :=
  ∀ {D t : ℕ}, t = D+3 → D ≤ 3 →
    ∀ (w : PointWeight 12) (P : PaletteAssignment 12 t), (∑ i,w i) = D →
      Separated P → shortfall (weightedDemand 1 w) P = 0 → False

theorem uncentered {D t : ℕ} (ht : t = D+3)
    (w : PointWeight 12) (P : PaletteAssignment 12 t) (hw : (∑ i,w i) = D)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hu : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card) : D ≤ 3 := by
  have cap : Cap11 := by
    intro F hi ha
    have h := cap11 F hi 3 ha
    simp at h
    omega
  by_contra! h
  exact large_uncentered cap cap12 ht h hw hp hz hu

theorem reduce (hs : Small) {D t : ℕ} (ht : t = D+3)
    (w : PointWeight 12) (P : PaletteAssignment 12 t) (hw : (∑ i,w i) = D)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0) : False := by
  induction D using Nat.strongRecOn generalizing t w with
  | ind D ih =>
    by_cases hu : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card
    · exact hs ht (uncentered ht w P hw hp hz hu) w P hw hp hz
    push Not at hu
    obtain ⟨c,x,hx⟩ := hu
    have hf : ∀ A ∈ colorClass P c, x ∉ A.val → 1 ≤ (0:ℕ) + 0 := by
      intro A ha hxa
      exact ((Nat.not_lt.mpr (Finset.card_pos.mpr
        ⟨A,Finset.mem_filter.mpr ⟨ha,hxa⟩⟩)) hx).elim
    obtain ⟨m,e,v,Q,hq,hl,hp'⟩ := Credit.peel (s := 1) (C := fun _ => 0)
      (j := c) (x := x) w P hp (fun _ => 0) (fun _ => 0) hf
    have hzero : shortfall (weightedDemand 1 v) Q = 0 := by
      unfold shortfall at hz ⊢
      simpa [Credit.loss,hz] using hl
    rcases hp' with ⟨rfl,hv⟩ | ⟨rfl,hv⟩
    · have hcap := shortfall_capacity 1 v Q hq (by decide)
      rw [hzero,hv,hw,show Nat.choose (12-1) 5 = 462 by decide,
        show Nat.choose (12-1-1) 4 = 210 by decide] at hcap
      omega
    · exact ih (∑ i,v i) (by omega) (by omega) v Q rfl hq hzero

end K5.Twelve
