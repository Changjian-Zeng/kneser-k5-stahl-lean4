import K5.TwelveCap
import K5.Diversity

namespace K5

theorem restriction_eleven {n : ℕ} (_hn : 11 ≤ n) (e : Fin 11 ↪ Fin n) (F : ColorFamily n)
    (hi : IsIntersecting F) (ha : ∀ i, 3 ≤ (F.filter fun A => i ∉ A.val).card) :
    ((Finset.univ : ColorFamily 11).filter fun A => liftVertex e A ∈ F).card ≤ 201 := by
  apply Twelve.restriction_cap _ e F hi ha
  intro G hg hx
  have h := cap11 G hg 3 hx
  simp at h
  omega

end K5
