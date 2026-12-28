import K5.Middle
import K5.Difference
import K5.Low

namespace K5.Pattern4
open Finset
variable {m t D : ℕ} {p : Pattern4 m t D} {X Y U V : Finset (Fin m)} {z y : Pair m}

theorem middle_rev (hd : 4 ≤ D) (h : p.High X Y) (hu : p.Under (X,Y)) (hn : ¬ p.last X Y) :
    p.middle Y X = (p.middle X Y).rev := by
  have e : p.same Y X = p.same X Y := by simp [same,eq_comm]
  have ne : X ≠ Y := by
    intro he
    have t := h.1
    rw [← he] at t
    have := h.2.1
    simp [disjoint_self.mp t] at this
  by_cases he : p.same X Y
  · have he' : p.same Y X := e.symm ▸ he
    simp only [middle,he,he',↓reduceIte,union_comm (p.S Y) (p.S X)]
    split
    next hl => simp [Label.rev,orient_rev (full_distinct hd h hu he hl)]
    next => simp [Label.rev,orient_rev ne]
  · have he' : ¬p.same Y X := fun h => he (e ▸ h)
    simp only [middle,he,he',↓reduceIte,union_comm (p.recSet Y) (p.recSet X)]
    split
    next hl =>
      exact diff_rev (diff_partition h (flat_pair hn).1 (flat_pair hn).2 he hl).1
    next =>
      have hne : (p.a X,p.b X) ≠ (p.a Y,p.b Y) := by simpa [same] using he
      simp [Label.rev,orient_rev hne]

theorem mid_kind (h : p.High X Y) (hn : ¬p.last X Y) :
    ((p.middle X Y).kind = 8 ∧ D+2 ≤ (p.middle X Y).supp.card) ∨
    p.IsDiff X Y (p.middle X Y) := by
  have h1 := h.2.1
  have h2 := h.2.2.2.1
  have h3 := p.large h.1 h.2.2.1 h.2.2.2.2.1 (by omega)
  have h4 : D+2 ≤ (p.recSet X ∪ p.recSet Y).card := by
    have hz := p.cross_lower (X:=X) (Y:=Y) h1 h2 card_I
    rw [← card_union_of_disjoint (p.cross h.1 disjoint_compl_right)] at hz
    exact hz.trans (card_le_card (union_subset_union subset_union_left subset_union_right))
  unfold middle
  split
  · split
    · exact Or.inl ⟨rfl,h4⟩
    · exact Or.inl ⟨rfl,h3⟩
  next ne =>
    split
    next hle =>
      obtain ⟨hx,hy⟩ := flat_pair hn
      exact Or.inr (Or.inl ⟨rfl,hx.1,hy.1,(diff_partition h hx hy ne hle).1⟩)
    next => exact Or.inl ⟨rfl,h4⟩

/-- The sixth level is either a fixed pair or a variable four-set
opposite a two-set. -/
def Split42 (p : Pattern4 m t D) (z : Pair m) : Prop :=
  (z.1.card=4 ∧ z.2.card=2 ∧ ¬p.flat z.1) ∨
  (z.1.card=2 ∧ z.2.card=4 ∧ ¬p.flat z.2)

def Mid (p : Pattern4 m t D) (z : Pair m) : Prop :=
  p.High z.1 z.2 ∧ ¬p.last z.1 z.2

def EndPair (p : Pattern4 m t D) (z : Pair m) : Prop :=
  p.High z.1 z.2 ∧ p.last z.1 z.2

theorem cases_at (hd : 4 ≤ D) (hs : Small z) (hc : p.Under z) :
    p.Low z ∨ p.Split42 z ∨ p.Mid z ∨ p.EndPair z := by
  by_cases h : p.Low z
  · exact Or.inl h
  right
  rcases p.not_low hs h with ⟨a,b⟩|c
  · have hh := high_of_under hd (X:=z.1) (Y:=z.2) hs hc a b
    exact Or.inr ((em (p.last z.1 z.2)).elim (fun hl => Or.inr ⟨hh,hl⟩)
      (fun hl => Or.inl ⟨hh,hl⟩))
  · exact Or.inl c

theorem Split42.swap (h : p.Split42 z) : p.Split42 z.swap := by
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact Or.inr ⟨b,a,c⟩
  · exact Or.inl ⟨b,a,c⟩

theorem Split42.not_low (h : p.Split42 z) : ¬p.Low z := by
  simp only [Low,degree]
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩ <;> simp [a,b,c]
theorem High.not_low (h : p.High z.1 z.2) : ¬p.Low z := by
  have := h.2.1
  have := h.2.2.2.1
  exact fun hh => by have := hh.1; omega

theorem High.not_split (h : p.High z.1 z.2) : ¬p.Split42 z := by
  have := h.2.1
  have := h.2.2.2.1
  rintro (⟨_,h2,_⟩|⟨h2,_,_⟩) <;> omega

theorem Mid.swap (h : p.Mid z) : p.Mid z.swap :=
  ⟨h.1.swap,fun h' => h.2 (last_swap h')⟩

theorem EndPair.swap (h : p.EndPair z) : p.EndPair z.swap :=
  ⟨h.1.swap,last_swap h.2⟩

theorem EndPair.top (h : p.EndPair z) (hd : 4 ≤ D) (hc : p.Under z) : p.Top44 z.1 z.2 := by
  obtain ⟨y,hy,hn,he⟩ := hc
  have hh := last_top hd h.1 h.2
  have := card_le_card (union_subset_union (p.mono (show z.1 ⊆ y.1 from he.1))
    (p.mono (show z.2 ⊆ y.2 from he.2)))
  rcases (top_form hd hy hn).2.2 with ⟨a,b,c⟩|⟨_,e⟩
  · exact ⟨_,_,he.1,he.2,hy.1,a,b,c⟩
  · omega

theorem Split42.eq_of_le (hz : p.Split42 z) (hy : p.Split42 y) (h : z ≤ y) : z = y := by
  have h1 := card_le_card (show z.1 ⊆ y.1 from h.1)
  have h2 := card_le_card (show z.2 ⊆ y.2 from h.2)
  refine Prod.ext (eq_of_subset_of_card_le h.1 ?_) (eq_of_subset_of_card_le h.2 ?_) <;>
    rcases hz with ⟨a,b,_⟩ | ⟨a,b,_⟩ <;> rcases hy with ⟨c,d,_⟩ | ⟨c,d,_⟩ <;> omega

theorem High.lt_split (hy : p.High y.1 y.2) (hz : p.Split42 z) (h : y ≤ z) : False := by
  have h1 := card_le_card (show y.1 ⊆ z.1 from h.1)
  have h2 := card_le_card (show y.2 ⊆ z.2 from h.2)
  have := hy.2.1
  have := hy.2.2.2.1
  rcases hz with ⟨a,b,_⟩|⟨a,b,_⟩ <;> omega

theorem Split42.no_mid (hz : p.Split42 z) (hy : p.Mid y) (h : z ≤ y) : False := by
  obtain ⟨a,b⟩ := flat_pair hy.2
  rcases hz with ⟨hx,_,hv⟩|⟨_,hx,hv⟩
  · exact hv (eq_of_subset_of_card_le (show z.1 ⊆ y.1 from h.1)
      (hy.1.2.2.1.trans hx.ge) ▸ a)
  · exact hv (eq_of_subset_of_card_le (show z.2 ⊆ y.2 from h.2)
      (hy.1.2.2.2.2.1.trans hx.ge) ▸ b)

noncomputable def raw (p : Pattern4 m t D) (z : Pair m) : Label t :=
  ⟨6,p.S z.1,p.S z.2,orient z z.swap⟩

theorem raw_rev (p : Pattern4 m t D) (hs : Small z) : p.raw z.swap = (p.raw z).rev := by
  simp only [raw,Prod.swap_swap,orient_rev hs.ne_swap.symm,Label.rev,Prod.fst_swap,Prod.snd_swap]

end K5.Pattern4
