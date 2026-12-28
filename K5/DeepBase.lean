import K5.Grid

namespace K5.Shadow
open Finset
def DeepRow (n : ℕ) : Prop :=
  ∀ A : Finset (Finset (Fin (n-1))), (A : Set (Finset (Fin (n-1)))).Sized (n-6) →
    n-4 < A.card → A.card ≤ limit n →
    A.card + ((n-4).choose 4 - (n-4).choose 2) ≤ (Finset.shadow^[(n-6)-4] A).card

theorem deep_check {n : ℕ} (hn : 13 ≤ n)
    (J : List (ℕ × ℕ)) (W : List (Finset (Fin (n-1))))
    (hv : validColexWitnesses (n-6) ((n-6)-4) J W)
    (hc : covers (n-4+1) (limit n) ((n-4).choose 4 - (n-4).choose 2) J) :
    DeepRow n := by
  intro A hs hl hr
  exact (covers_sound hc hl hr).trans (evalJumps_colex_sound (by omega) J W hv A hs)
end K5.Shadow
