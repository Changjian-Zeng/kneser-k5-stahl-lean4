import K5.Middle
import K5.Difference
import K5.Last

/-! Compatibility at the transition from a middle label to a final label. -/

namespace K5.Pattern4

open Finset

variable {m t D : ℕ} (p : Pattern4 m t D) {X Y U V : Finset (Fin m)}

theorem last_monotone (h : p.High X Y) (hl : p.last X Y) (g : p.High U V)
    (hx : X ⊆ U) (hy : Y ⊆ V) : p.last U V := by
  by_contra hn
  obtain ⟨fu,fv⟩ := flat_pair hn
  have sub {A B : Finset (Fin m)} (hf : p.flat B) (hs : A ⊆ B) (hc : 3 ≤ A.card) :
      p.flat A := by
    unfold flat Fixed
    rw [fixed_inherit hf.1 hs hc card_I,fixed_inherit hf.2 hs hc card_J]
    exact hf
  have fx := sub fu hx h.2.1
  have fy := sub fv hy h.2.2.2.1
  obtain ⟨hs,he,h4⟩ := (hl.resolve_left (not_not.mpr fx)).resolve_left (not_not.mpr fy)
  obtain ⟨ax,bx⟩ := p.flat_sub fu hx h.2.1
  obtain ⟨ay,by'⟩ := p.flat_sub fv hy h.2.2.2.1
  apply hn
  refine Or.inr (Or.inr ⟨⟨ax.symm.trans (hs.1.trans ay),bx.symm.trans (hs.2.trans by')⟩,
    le_antisymm g.2.2.2.2.2 (he.ge.trans
      (card_le_card (union_subset_union (p.mono hx) (p.mono hy)))),?_⟩)
  rcases h4 with ex|ey
  · exact Or.inl (le_antisymm g.2.2.1 (ex.ge.trans (card_le_card hx)))
  · exact Or.inr (le_antisymm g.2.2.2.2.1 (ey.ge.trans (card_le_card hy)))

private theorem kind_ne_eight {j : Label t} (hk : p.FinalKind U V j) : 8 ≠ j.kind := by
  rcases hk with ⟨e,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨e,_⟩
  · rw [e]; decide
  · exact (show (8 : Fin 16) ≠ 9 by decide)
  · exact (show (8 : Fin 16) ≠ 9 by decide)
  · rw [e]; decide

/-- If a transition changes the label, it changes the kind and exposes
at least three colors beyond the base demand. -/
theorem mid_final (h : p.High X Y) (hn : ¬ p.last X Y) (g : p.High U V)
    (gl : p.last U V) (gt : p.Top44 U V) (hx : X ⊆ U) (hy : Y ⊆ V) :
    p.middle X Y = p.finalLabel U V ∨
    (D+3 ≤ ((p.middle X Y).supp ∪ (p.finalLabel U V).supp).card ∧
      (p.middle X Y).kind ≠ (p.finalLabel U V).kind) := by
  obtain ⟨fx,fy⟩ := flat_pair hn
  obtain ⟨A,ha,ea⟩ := exists_subset_card_eq h.2.1
  obtain ⟨B,hb,eb⟩ := exists_subset_card_eq h.2.2.2.1
  obtain ⟨a1,b1⟩ := p.flat_sub fx ha ea.ge
  obtain ⟨a2,b2⟩ := p.flat_sub fy hb eb.ge
  have k := p.final_kind g gl gt
  have h8 := p.kind_ne_eight k
  unfold middle
  by_cases hs : p.same X Y
  · obtain ⟨W,Z,hw,hz,hd,ew,ez,hl⟩ := gt
    have hc := p.coincident44 hd ew ez hl card_I ((ha.trans hx).trans hw) ea
      ((hb.trans hy).trans hz) eb (a1.trans (hs.1.trans a2.symm)) (b1.trans (hs.2.trans b2.symm))
    have hv : D+3 ≤ (p.S X ∪ p.S Y).card := hc.2.2.1.ge.trans
      (card_le_card (union_subset_union (p.mono ha) (p.mono hb)))
    rw [ite_eq_left hs,ite_eq_right (show (p.S X ∪ p.S Y).card ≠ D+2 by omega)]
    exact Or.inr ⟨hv.trans (card_le_card subset_union_left),h8⟩
  rw [ite_eq_right hs]
  by_cases he : (p.recSet X ∪ p.recSet Y).card ≤ D+2
  · rw [ite_eq_left he]
    obtain ⟨_,_,ed,dx,dy⟩ := diff_partition h fx fy hs he
    rcases k with ⟨e,hc⟩|⟨e,fu,fv,_⟩|⟨e,fu,fv,_⟩|⟨_,_,ht⟩
    · refine Or.inr ⟨hc.trans (card_le_card subset_union_right),?_⟩
      rw [e]
      exact (show (9 : Fin 16) ≠ 11 by decide)
    · left
      have ex : p.a X = p.a U := fixed_inherit fu hx h.2.1 card_I
      have ey : p.a Y = p.a V := fixed_inherit fv hy h.2.2.2.1 card_I
      rw [e,ex,ey]
    · left
      have ex : p.b X = p.b U := fixed_inherit fu hx h.2.1 card_J
      have ey : p.b Y = p.b V := fixed_inherit fv hy h.2.2.2.1 card_J
      rw [ed,e,ex,ey]
    · have hc := ht A (ha.trans hx) B (hb.trans hy) ea eb
      rw [a1,b1,a2,b2] at hc
      exact False.elim (hc.elim dx dy)
  · rw [ite_eq_right he]
    exact Or.inr ⟨(Nat.lt_of_not_ge he).trans_le (card_le_card subset_union_left),h8⟩

end K5.Pattern4

