import K5.Levels

namespace K5.Pattern4
open Finset
variable {m t D : ℕ} {p : Pattern4 m t D}
variable {X Y U V : Finset (Fin m)}

/-- All subpairs of a chain ending at a narrow pair. -/
def Under (p : Pattern4 m t D) (z : Pair m) :=
  ∃ y, Small y ∧ p.Narrow y ∧ z ≤ y

theorem under_swap (p : Pattern4 m t D) (z : Pair m) : p.Under z.swap ↔ p.Under z := by
  have aux (x : Pair m) (h : p.Under x) : p.Under x.swap := by
    obtain ⟨y,hs,hn,he⟩ := h
    refine ⟨y.swap,(small_swap _).mpr hs,?_,he.2,he.1⟩
    simpa [Narrow,union_comm (p.S y.2),Nat.add_comm y.2.card] using hn
  exact ⟨aux z.swap,aux z⟩

theorem top_form (hd : 4 ≤ D) {z : Pair m} (hs : Small z) (hn : p.Narrow z) :
    3 ≤ z.1.card ∧ 3 ≤ z.2.card ∧
    ((z.1.card=4 ∧ z.2.card=4 ∧ (p.S z.1 ∪ p.S z.2).card ≤ D+3) ∨
    ((z.1.card=4 ∧ z.2.card=3 ∨ z.1.card=3 ∧ z.2.card=4) ∧
      (p.S z.1 ∪ p.S z.2).card = D+2)) := by
  obtain ⟨h,hu,hx,hy⟩ := hs
  have hlo : D+1 ≤ (p.S z.1 ∪ p.S z.2).card := by
    have := card_pos.mpr hu
    have := card_union_le z.1 z.2
    by_cases ha : 1 ≤ z.1.card
    · exact (p.one ha).trans (card_le_card subset_union_left)
    · exact (p.one (X:=z.2) (by omega)).trans (card_le_card subset_union_right)
  unfold Narrow at hn
  have := p.large h hx hy (by omega)
  omega

theorem high_of_under (hd : 4 ≤ D) (hs : Small (X,Y)) (hh : p.Under (X,Y))
    (hx : 3 ≤ X.card) (hy : 3 ≤ Y.card) : p.High X Y := by
  obtain ⟨z,hz,hn,h⟩ := hh
  have hh := (top_form hd hz hn).2.2
  refine ⟨hs.1,hx,hs.2.2.1,hy,hs.2.2.2,?_⟩
  have hu : X ⊆ z.1 := h.1
  have hv : Y ⊆ z.2 := h.2
  exact (card_le_card (union_subset_union (p.mono hu) (p.mono hv))).trans (by omega)

theorem last_top (_hd : 4 ≤ D) (h : p.High X Y) (hl : p.last X Y) :
    (p.S X ∪ p.S Y).card = D+3 := by
  have hlow := p.large h.1 h.2.2.1 h.2.2.2.2.1 (by have := h.2.1; have := h.2.2.2.1; omega)
  have := h.2.2.2.2.2
  by_contra he
  have eq : (p.S X ∪ p.S Y).card = D+2 := by omega
  have ff {x y} (g : p.High x y) (e : (p.S x ∪ p.S y).card = D+2) : p.flat x :=
    ⟨p.tight_fixed g.1 g.2.1 g.2.2.2.1 e card_I,p.tight_fixed g.1 g.2.1 g.2.2.2.1 e card_J⟩
  exact he (((hl.resolve_left (not_not.mpr (ff h eq))).resolve_left
    (not_not.mpr (ff h.swap (by rw [union_comm]; exact eq)))).2.1)

theorem flat_sub (p : Pattern4 m t D) (hf : p.flat X) (h : U ⊆ X) (hu : 3 ≤ U.card) :
    p.a U = p.a X ∧ p.b U = p.b X := by
  have eq {i : Finset (Fin 4)} (hi : i.card = 2) (f : p.Fixed X i) : p.Q U i = p.Q X i :=
    eq_of_subset_of_card_le (p.qmono h) (f.le.trans (p.qmin (by omega)))
  exact ⟨eq card_I hf.1,eq card_J hf.2⟩

theorem full_distinct (hd : 4 ≤ D) (h : p.High X Y) (hu : p.Under (X,Y))
    (he : p.same X Y) (hl : (p.S X ∪ p.S Y).card = D+2) :
    p.full X ≠ p.full Y := by
  obtain ⟨z,hs,hn,hsub⟩ := hu
  have hx : X ⊆ z.1 := hsub.1
  have hy : Y ⊆ z.2 := hsub.2
  have h1 := h.2.1
  have h2 := h.2.2.2.1
  have h3 := card_le_card hx
  have h4 := card_le_card hy
  have h5 := p.tight_fixed h.1 h1 h2 hl card_I
  have h6 := p.tight_fixed h.1 h1 h2 hl card_J
  have h7 := p.tight_fixed h.swap.1 h2 h1 (by rw [union_comm];exact hl) card_I
  have h8 := p.tight_fixed h.swap.1 h2 h1 (by rw [union_comm];exact hl) card_J
  rcases (top_form hd hs hn).2.2 with ⟨a,b,c⟩|⟨e,c⟩
  · obtain ⟨U,hU,eU⟩ := exists_subset_card_eq h1
    obtain ⟨V,hV,eV⟩ := exists_subset_card_eq h2
    obtain ⟨ea,eb⟩ := p.flat_sub ⟨h5,h6⟩ hU eU.ge
    obtain ⟨fa,fb⟩ := p.flat_sub ⟨h7,h8⟩ hV eV.ge
    have hh := p.coincident44 hs.1 a b c card_I (hU.trans hx) eU (hV.trans hy) eV
      (ea.trans (he.1.trans fa.symm)) (eb.trans (he.2.trans fb.symm))
    have := card_le_card (union_subset_union (p.mono hU) (p.mono hV))
    have := hh.2.2.1
    omega
  · have lift {A B W : Finset (Fin m)} (d : Disjoint A B) (f : A.card = 4)
        (g : B.card = 3) (l : (p.S A ∪ p.S B).card = D+2)
        (hw : W ⊆ A) (hw' : 3 ≤ W.card) : p.full W ≠ p.full B := by
      obtain ⟨hne,hm⟩ := p.tight43 d f g l
      by_cases eq : W.card = 3
      · rwa [hm W hw eq]
      · rw [eq_of_subset_of_card_le hw (by omega)]
        exact hne
    rcases e with ⟨a,b⟩|⟨a,b⟩
    · rw [eq_of_subset_of_card_le hy (by omega)]
      exact lift hs.1 a b c hx h1
    · rw [eq_of_subset_of_card_le hx (by omega)]
      exact Ne.symm (lift hs.1.symm b a (by rw [union_comm]; exact c) hy h2)

open Classical in
noncomputable def middle (p : Pattern4 m t D) (X Y : Finset (Fin m)) : Label t :=
  if p.same X Y then
    if (p.S X ∪ p.S Y).card = D+2 then
      ⟨8,p.recSet X,p.recSet Y,orient (p.full X) (p.full Y)⟩
    else ⟨8,p.S X,p.S Y,orient X Y⟩
  else if (p.recSet X ∪ p.recSet Y).card ≤ D+2 then diff (p.a X) (p.a Y)
  else ⟨8,p.recSet X,p.recSet Y,orient (p.a X,p.b X) (p.a Y,p.b Y)⟩

theorem mid_sub (p : Pattern4 m t D) (X Y : Finset (Fin m)) :
    (p.middle X Y).left ⊆ p.S X ∧ (p.middle X Y).right ⊆ p.S Y := by
  unfold middle
  split_ifs
  · exact ⟨p.rec_sub _,p.rec_sub _⟩
  · exact ⟨Subset.rfl,Subset.rfl⟩
  · exact ⟨sdiff_subset.trans p.qsub,sdiff_subset.trans p.qsub⟩
  · exact ⟨p.rec_sub _,p.rec_sub _⟩

theorem flat_pair (h : ¬p.last X Y) : p.flat X ∧ p.flat Y := by
  unfold last at h
  tauto

theorem mid_copy (h : p.High X Y) (h' : p.High U V) (hn : ¬ p.last U V)
    (hx : X ⊆ U) (hy : Y ⊆ V) : p.middle X Y = p.middle U V := by
  obtain ⟨f,g⟩ := flat_pair hn
  obtain ⟨a1,b1⟩ := p.flat_sub f hx h.2.1
  obtain ⟨a2,b2⟩ := p.flat_sub g hy h.2.2.2.1
  have hs : p.same X Y = p.same U V := by simp [same,a1,b1,a2,b2]
  by_cases he : X = U ∧ Y = V
  · rw [he.1,he.2]
  by_cases eq : p.same U V
  · have high : U.card=4 ∨ V.card=4 := by
      have h1 := h.2.1
      have h2 := h.2.2.2.1
      have h3 := h'.2.2.1
      have h4 := h'.2.2.2.2.1
      by_contra! hnot
      exact he ⟨eq_of_subset_of_card_le hx (by omega),eq_of_subset_of_card_le hy (by omega)⟩
    have n3 : (p.S U ∪ p.S V).card ≠ D+3 := fun e => hn (Or.inr (Or.inr ⟨eq,e,high⟩))
    have l := p.large h.1 h.2.2.1 h.2.2.2.2.1 (Nat.add_le_add h.2.1 h.2.2.2.1)
    have b := card_le_card (union_subset_union (p.mono hx) (p.mono hy))
    have := h'.2.2.2.2.2
    have hc : (p.S U ∪ p.S V).card = D+2 := by omega
    have hc' : (p.S X ∪ p.S Y).card = D+2 := by omega
    have all {A B W} (g : p.High A B) (u : W ⊆ A) (hw : 3 ≤ W.card)
        (e : (p.S A ∪ p.S B).card = D+2) : p.full W = p.full A := by
      by_cases k : W.card = 3
      · exact p.full_fixed g.1 g.2.1 g.2.2.2.1 e u k
      · rw [eq_of_subset_of_card_le u (by have := g.2.2.1; omega)]
    simp [middle,hs,eq,hc,hc',all h' hx h.2.1 hc,all h'.swap hy h.2.2.2.1
      (by rw [union_comm];exact hc),recSet,a1,a2,b1,b2]
  · simp [middle,hs,eq,recSet,a1,a2,b1,b2]

end K5.Pattern4
