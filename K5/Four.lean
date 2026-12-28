import K5.Weighted.Shortfall

/-!
## Palette data relative to four marked points

A column `Q X I` is the union of the palettes indexed by all completions
of the marked set `I` using points from `X`. In particular, columns of
order two on a four-set are unions over the four faces of size three.
-/

namespace K5

open Finset

structure Pattern4 (m t D : ℕ) where
  w : Fin 4 → ℕ
  total : (∑ i, w i) = D
  S : Finset (Fin m) → Finset (Fin t)
  actual : Finset (Fin m) → Finset (Fin t)
  Q : Finset (Fin m) → Finset (Fin 4) → Finset (Fin t)
  mono : ∀ {X Y}, X ⊆ Y → S X ⊆ S Y
  empty : S ∅ = ∅
  actual_pos : ∀ {X : Finset (Fin m)}, 5 ≤ X.card → (actual X).Nonempty
  actual_sub : ∀ {X}, actual X ⊆ S X
  sep : ∀ {X Y}, Disjoint X Y → Disjoint (actual X) (S Y)
  witness : ∀ X c, c ∈ actual X → ∃ Y : Finset (Fin m), Y.card = 5 ∧ c ∈ actual Y
  qmono : ∀ {X Y I}, X ⊆ Y → Q X I ⊆ Q Y I
  qsub : ∀ {X I}, Q X I ⊆ S X
  qcard : ∀ {X : Finset (Fin m)} {I : Finset (Fin 4)}, X.card + I.card = 5 →
    (Q X I).card = 1 + ∑ i ∈ I, w i
  cross : ∀ {X Y I J}, Disjoint X Y → Disjoint I J → Disjoint (Q X I) (Q Y J)

namespace Pattern4

variable {m t D : ℕ} (p : Pattern4 m t D)
variable {X Y U : Finset (Fin m)} {I J : Finset (Fin 4)}

def A (X : Finset (Fin m)) (i : Fin 4) := p.Q X {i}
def Fixed (X : Finset (Fin m)) (I : Finset (Fin 4)) :=
  (p.Q X I).card = 1 + ∑ i ∈ I, p.w i
def full (X : Finset (Fin m)) (I : Finset (Fin 4)) :=
  if I.card = 2 then p.Q X I else ∅

theorem qmin (h : 5 ≤ X.card + I.card) : 1 + (∑ i ∈ I, p.w i) ≤ (p.Q X I).card := by
  have hi := card_le_univ I
  rw [Fintype.card_fin] at hi
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show 5-I.card ≤ X.card by omega)
  rw [← p.qcard (X := U) (I := I) (by omega)]
  exact card_le_card (p.qmono hu)

theorem one (h : 1 ≤ X.card) : D + 1 ≤ (p.S X).card := by
  have hq := p.qmin (X := X) (I := univ) (by rw [card_univ,Fintype.card_fin]; omega)
  rw [p.total,Nat.add_comm] at hq
  exact hq.trans (card_le_card p.qsub)

theorem large (h : Disjoint X Y) (hx : X.card ≤ 4) (_hy : Y.card ≤ 4)
    (ht : 6 ≤ X.card + Y.card) : D + 2 ≤ (p.S X ∪ p.S Y).card := by
  obtain ⟨J,_,hj⟩ := exists_subset_card_eq
    (show 5-X.card ≤ (univ : Finset (Fin 4)).card by simp; omega)
  have hj' : Jᶜ.card = 4-J.card := by simp [card_compl]
  have h1 := p.qmin (X := X) (I := J) (by omega)
  have h2 := p.qmin (X := Y) (I := Jᶜ) (by omega)
  have h3 := sum_add_sum_compl J p.w
  rw [p.total] at h3
  have hs := card_le_card (union_subset_union (p.qsub (X := X) (I := J))
    (p.qsub (X := Y) (I := Jᶜ)))
  rw [card_union_of_disjoint (p.cross h disjoint_compl_right)] at hs
  omega

theorem A_card (hx : X.card = 4) (i : Fin 4) : (p.A X i).card = 1 + p.w i := by
  rw [A,p.qcard (by simp [hx]),sum_singleton]

theorem fixed_face (hf : p.Fixed X I) (hu : U ⊆ X) (hc : U.card + I.card = 5) :
    p.Q U I = p.Q X I :=
  eq_of_subset_of_card_le (p.qmono hu) (by rw [p.qcard hc]; exact hf.le)

end Pattern4
end K5
