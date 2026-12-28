import K5.Sixth
import K5.Last
import K5.CountLevels
import K5.Labels

namespace K5.Pattern4
open Finset
variable {m t D : ℕ} {p : Pattern4 m t D} {z y : Pair m}

open Classical in
noncomputable def lab (p : Pattern4 m t D) (z : Pair m) : Label t :=
  if p.Low z then p.lowLabel z
  else if p.Split42 z then p.raw z
  else if p.last z.1 z.2 then p.finalLabel z.1 z.2 else p.middle z.1 z.2

open Classical in
noncomputable def level (p : Pattern4 m t D) (z : Pair m) : ℕ :=
  if p.Low z then p.lv z else if p.EndPair z then 7 else 6

theorem Low.lab (h : p.Low z) : p.lab z = p.lowLabel z := by simp [Pattern4.lab,h]
theorem Low.level (h : p.Low z) : p.level z = p.lv z := by simp [Pattern4.level,h]
theorem Split42.lab (h : p.Split42 z) : p.lab z = p.raw z := by
  simp [Pattern4.lab,h.not_low,h]
theorem Split42.level (h : p.Split42 z) : p.level z = 6 := by
  have he : ¬p.EndPair z := fun hh => hh.1.not_split h
  simp [Pattern4.level,h.not_low,he]
theorem Mid.lab (h : p.Mid z) : p.lab z = p.middle z.1 z.2 := by
  simp [Pattern4.lab,h.1.not_low,h.1.not_split,h.2]
theorem Mid.level (h : p.Mid z) : p.level z = 6 := by
  have he : ¬p.EndPair z := fun hh => h.2 hh.2
  simp [Pattern4.level,h.1.not_low,he]
theorem EndPair.lab (h : p.EndPair z) : p.lab z = p.finalLabel z.1 z.2 := by
  simp [Pattern4.lab,h.1.not_low,h.1.not_split,h.2]
theorem EndPair.level (h : p.EndPair z) : p.level z = 7 := by
  simp [Pattern4.level,h.1.not_low,h]

theorem lab_rev (hd : 4 ≤ D) (hs : Small z) (hu : p.Under z) :
    p.lab z.swap = (p.lab z).rev := by
  rcases cases_at hd hs hu with h|h|h|h
  · rw [h.lab,((p.low_swap z).mpr h).lab]; exact p.low_odd hs h
  · rw [h.lab,h.swap.lab]; exact p.raw_rev hs
  · rw [h.lab,h.swap.lab]; exact middle_rev hd h.1 hu h.2
  · rw [h.lab,h.swap.lab]; exact p.final_rev h.1 h.2 (h.top hd hu)

theorem lab_sub (hd : 4 ≤ D) (hs : Small z) (hu : p.Under z) :
    (p.lab z).left ⊆ p.S z.1 ∧ (p.lab z).right ⊆ p.S z.2 := by
  rcases cases_at hd hs hu with h|h|h|h
  · rw [h.lab]; exact p.low_sub hs h
  · rw [h.lab]; exact ⟨Subset.rfl,Subset.rfl⟩
  · rw [h.lab]; exact p.mid_sub _ _
  · rw [h.lab]; exact p.final_sub h.1 h.2 (h.top hd hu)

theorem EndPair.copy (h : p.EndPair z) (g : p.EndPair y) (hd : 4 ≤ D)
    (hy : p.Under y) (he : z ≤ y) : p.lab z = p.lab y := by
  obtain ⟨U,V,hu,hv,hdis,hU,hV,hl⟩ := g.top hd hy
  rw [h.lab,g.lab,p.final_top g.1 g.2 hu hv hdis hU hV hl]
  exact p.final_top h.1 h.2 (Subset.trans he.1 hu) (Subset.trans he.2 hv) hdis hU hV hl

theorem raw_big (h : p.Split42 z) (g : p.EndPair y) (hd : 4 ≤ D) (hy : p.Under y)
    (he : z ≤ y) : D+3 ≤ ((p.lab z).supp ∪ (p.lab y).supp).card := by
  rw [h.lab,g.lab]
  rcases h with ⟨a,_,b⟩|⟨_,a,b⟩
  · have e := eq_of_subset_of_card_le (show z.1 ⊆ y.1 from he.1) (g.1.2.2.1.trans a.ge)
    have sub : p.recSet y.1 ⊆ (p.raw z).supp := by
      rw [← e]
      exact (p.rec_sub _).trans subset_union_left
    exact (p.final_card g.1 g.2 (g.top hd hy) (e ▸ b)).trans
      (card_le_card (union_subset_union sub Subset.rfl))
  · have e := eq_of_subset_of_card_le (show z.2 ⊆ y.2 from he.2) (g.1.2.2.2.2.1.trans a.ge)
    have sub : p.recSet y.2 ⊆ (p.raw z).supp := by
      rw [← e]
      exact (p.rec_sub _).trans subset_union_right
    have h0 := p.final_card g.1.swap (last_swap g.2) (g.top hd hy).swap (e ▸ b)
    rw [p.final_rev g.1 g.2 (g.top hd hy),Label.supp_rev] at h0
    exact h0.trans (card_le_card (union_subset_union sub Subset.rfl))

theorem High.no_low_below (h : p.High y.1 y.2) (hl : p.Low z) (hle : y ≤ z) : False := by
  have h1 := card_le_card (show y.1 ⊆ z.1 from hle.1)
  have h2 := card_le_card (show y.2 ⊆ z.2 from hle.2)
  have := h.2.1
  have := h.2.2.2.1
  have := hl.1
  omega

theorem Label.not_rev (a : Label t) : a.rev ≠ a := by
  intro h
  have e : (!a.sign) = a.sign := congrArg Label.sign h
  cases a.sign <;> simp_all

end K5.Pattern4
