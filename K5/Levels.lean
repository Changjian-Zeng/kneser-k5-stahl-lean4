import K5.LabelBase
import K5.FourPatterns

namespace K5.Pattern4
open Finset
variable {m t D : ℕ}

def I : Finset (Fin 4) := {0,1}
def J : Finset (Fin 4) := Iᶜ
@[simp] theorem card_I : I.card = 2 := by decide
@[simp] theorem card_J : J.card = 2 := by decide
@[simp] theorem compl_I : Iᶜ = J := rfl
@[simp] theorem compl_J : Jᶜ = I := compl_compl _

noncomputable def orient {α : Type} [Fintype α] (a b : α) : Bool :=
  decide (Fintype.equivFin α a < Fintype.equivFin α b)

theorem orient_rev {α : Type} [Fintype α] {a b : α} (h : a ≠ b) :
    orient b a = !(orient a b) := by
  have ne := (Fintype.equivFin α).injective.ne h
  unfold orient
  rcases lt_or_gt_of_ne ne with e|e <;> simp [e,not_lt_of_ge e.le]

noncomputable def diff (u v : Finset (Fin t)) : Label t :=
  ⟨9,u \ v,v \ u,orient (u \ v) (v \ u)⟩

theorem diff_rev {u v : Finset (Fin t)} (h : u ≠ v) :
    diff v u = (diff u v).rev := by
  have he : u \ v ≠ v \ u := by
    intro e
    apply h
    ext c
    have hh := Finset.ext_iff.mp e c
    simp only [mem_sdiff] at hh
    tauto
  simp only [diff,Label.rev,orient_rev he]

def uni (u : Finset (Fin t)) : Label t := ⟨10,u,∅,true⟩

variable (p : Pattern4 m t D)
def a (X : Finset (Fin m)) := p.Q X I
def b (X : Finset (Fin m)) := p.Q X J
def recSet (X : Finset (Fin m)) := p.a X ∪ p.b X
def flat (X : Finset (Fin m)) := p.Fixed X I ∧ p.Fixed X J
def same (X Y : Finset (Fin m)) := p.a X = p.a Y ∧ p.b X = p.b Y

def last (X Y : Finset (Fin m)) : Prop := ¬ p.flat X ∨ ¬ p.flat Y ∨
  (p.same X Y ∧ (p.S X ∪ p.S Y).card = D+3 ∧ (X.card=4 ∨ Y.card=4))

def High (X Y : Finset (Fin m)) : Prop := Disjoint X Y ∧ 3≤X.card ∧ X.card≤4 ∧
  3≤Y.card ∧ Y.card≤4 ∧ (p.S X ∪ p.S Y).card ≤ D+3

def Top44 (X Y : Finset (Fin m)) : Prop :=
  ∃ U V, X ⊆ U ∧ Y ⊆ V ∧ Disjoint U V ∧ U.card = 4 ∧ V.card = 4 ∧
    (p.S U ∪ p.S V).card ≤ D+3

variable {p} {X Y : Finset (Fin m)}

theorem High.swap (h : p.High X Y) : p.High Y X :=
  ⟨h.1.symm,h.2.2.2.1,h.2.2.2.2.1,h.2.1,h.2.2.1,by rw [union_comm]; exact h.2.2.2.2.2⟩
theorem last_swap (h : p.last X Y) : p.last Y X := by
  unfold last same at *
  rw [union_comm]
  tauto
theorem Top44.swap (h : p.Top44 X Y) : p.Top44 Y X := by
  obtain ⟨U,V,hx,hy,hd,hu,hv,hl⟩ := h
  exact ⟨V,U,hy,hx,hd.symm,hv,hu,by rw [union_comm];exact hl⟩

theorem flat_three (p : Pattern4 m t D) (hx : X.card = 3) : p.flat X :=
  ⟨p.qcard (by simp [hx]),p.qcard (by simp [hx])⟩

theorem rec_sub (p : Pattern4 m t D) (X : Finset (Fin m)) : p.recSet X ⊆ p.S X :=
  union_subset p.qsub p.qsub

end K5.Pattern4
