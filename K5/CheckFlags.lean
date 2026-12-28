import K5.Assemble
import K5.MidFinal

namespace K5.Pattern4
open Finset
variable {m t D : ℕ} {p : Pattern4 m t D} {z y : Pair m}

theorem EndPair.kind (h : p.EndPair z) (hd : 4 ≤ D) (hu : p.Under z) :
    (9 ≤ (p.lab z).kind.val ∧ (p.lab z).kind ≠ 9 ∧ D+2 ≤ (p.lab z).supp.card) ∨
      p.IsDiff z.1 z.2 (p.lab z) := by
  rw [h.lab]
  rcases p.final_kind h.1 h.2 (h.top hd hu) with ⟨hk,hh⟩|a|b|⟨hk,hh,_⟩
  · exact Or.inl ⟨by rw [hk];decide,by rw [hk];decide,by omega⟩
  · exact Or.inr (Or.inl a)
  · exact Or.inr (Or.inr b)
  · exact Or.inl ⟨by rw [hk];decide,by rw [hk];decide,hh⟩

def Upper (p : Pattern4 m t D) (z : Pair m) := p.Split42 z ∨ p.Mid z ∨ p.EndPair z

theorem Upper.info (h : p.Upper z) (hd : 4 ≤ D) (hs : Small z) (hu : p.Under z) :
    6 ≤ p.level z ∧ p.level z ≤ 7 ∧ 6 ≤ (p.lab z).kind.val ∧
    (((p.lab z).kind ≠ 9 ∧ D+2 ≤ (p.lab z).supp.card) ∨
      (p.High z.1 z.2 ∧ p.IsDiff z.1 z.2 (p.lab z))) := by
  rcases h with q|q|q
  · rw [q.level,q.lab]
    refine ⟨le_rfl,by decide,le_rfl,Or.inl ⟨by change (6:Fin 16) ≠ 9; decide,?_⟩⟩
    exact p.large hs.1 hs.2.2.1 hs.2.2.2 (by rcases q with ⟨a,b,_⟩|⟨a,b,_⟩ <;> omega)
  · rw [q.level,q.lab]
    refine ⟨le_rfl,by decide,?_⟩
    rcases mid_kind q.1 q.2 with ⟨he,hh⟩|d
    · exact ⟨by rw [he];decide,Or.inl ⟨by rw [he];decide,hh⟩⟩
    · exact ⟨by rw [d.kind];decide,Or.inr ⟨q.1,d⟩⟩
  · rw [q.level]
    refine ⟨by decide,le_rfl,?_⟩
    rcases q.kind hd hu with ⟨he,ne,hh⟩|d
    · exact ⟨by omega,Or.inl ⟨ne,hh⟩⟩
    · exact ⟨by rw [d.kind];decide,Or.inr ⟨q.1,d⟩⟩

theorem Upper.ordered (h : p.Upper z) (g : p.Upper y) (hd : 4 ≤ D)
    (hy : p.Under y) (he : z ≤ y) :
    p.lab z = p.lab y ∨
      (D+3 ≤ ((p.lab z).supp ∪ (p.lab y).supp).card ∧
        (p.lab z).kind ≠ (p.lab y).kind ∧ p.level z ≠ p.level y) := by
  rcases h with l|l|l <;> rcases g with r|r|r
  · exact Or.inl (congrArg p.lab (l.eq_of_le r he))
  · exact (l.no_mid r he).elim
  · refine Or.inr ⟨raw_big l r hd hy he,?_,by rw [l.level,r.level];decide⟩
    have hl : (p.lab z).kind = 6 := by rw [l.lab]; rfl
    rw [hl]
    rcases r.kind hd hy with ⟨h,_,_⟩|d
    · omega
    · rw [d.kind]; decide
  · exact (l.1.lt_split r he).elim
  · exact Or.inl (by rw [l.lab,r.lab]; exact mid_copy l.1 r.1 r.2 he.1 he.2)
  · rw [l.lab,r.lab]
    rcases p.mid_final l.1 l.2 r.1 r.2 (r.top hd hy) he.1 he.2 with h|⟨a,b⟩
    · exact Or.inl h
    · exact Or.inr ⟨a,b,by rw [l.level,r.level]; decide⟩
  · exact (l.1.lt_split r he).elim
  · exact (r.2 (p.last_monotone l.1 l.2 r.1 he.1 he.2)).elim
  · exact Or.inl (l.copy r hd hy he)

theorem Upper.compare (h : p.Upper z) (g : p.Upper y) (hd : 4 ≤ D)
    (hz : p.Under z) (hy : p.Under y) (he : z ≤ y ∨ y ≤ z) :
    p.lab z = p.lab y ∨
      (D+3 ≤ ((p.lab z).supp ∪ (p.lab y).supp).card ∧
        (p.lab z).kind ≠ (p.lab y).kind ∧ p.level z ≠ p.level y) := by
  rcases he with e|e
  · exact h.ordered g hd hy e
  rcases g.ordered h hd hz e with a|⟨a,b,c⟩
  · exact Or.inl a.symm
  · exact Or.inr ⟨by rw [union_comm];exact a,Ne.symm b,Ne.symm c⟩

theorem top_alternative (hd : 4 ≤ D) (hs : Small z) (hu : p.Under z) :
    (p.Low z ∧ (p.lab z).kind.val = p.level z ∧ 1 ≤ p.level z ∧ p.level z ≤ 5) ∨
    (p.Upper z ∧ 6 ≤ p.level z ∧ p.level z ≤ 7 ∧ 6 ≤ (p.lab z).kind.val) := by
  rcases cases_at hd hs hu with l|h
  · exact Or.inl ⟨l,by rw [l.lab,l.level];exact p.low_kind hs l⟩
  · have hi := Upper.info h hd hs hu
    exact Or.inr ⟨h,hi.1,hi.2.1,hi.2.2.1⟩

theorem check_chain (p : Pattern4 m t D) (hd : 4 ≤ D)
    {C : Finset (Pair m)} (hs : ∀ z ∈ C, Small z) (hc : Chain C)
    (hu : ∀ z ∈ C, p.Under z) : Safe D C p.lab p.level := by
  have alt (z) (hz : z ∈ C) := top_alternative hd (hs z hz) (hu z hz)
  have eq (z) (hz : z ∈ C) (y) (hy : y ∈ C) (he : p.level z = p.level y) :
      p.lab z = p.lab y := by
    rcases alt z hz with ⟨l,_,_,a⟩|⟨l,a,_,_⟩ <;>
      rcases alt y hy with ⟨r,_,_,b⟩|⟨r,b,_,_⟩
    · rw [l.lab,r.lab];rw [l.level,r.level] at he
      exact p.low_same (hs _ hz) l (hs _ hy) r (hc _ hz _ hy) he
    · omega
    · omega
    · exact (l.compare r hd (hu _ hz) (hu _ hy) (hc _ hz _ hy)).resolve_right
        fun h => h.2.2 he
  have heavy (z) (hz : z ∈ C) (h : 6 ≤ p.level z) : p.Upper z := by
    rcases alt z hz with ⟨_,_,_,h'⟩|q
    · omega
    · exact q.1
  refine ⟨?_,eq,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rcases alt z hz with ⟨_,_,a,b⟩|⟨_,a,b,_⟩ <;> omega
  · intro z hz y hy he
    have hkind : (p.lab z).kind = (p.lab y).kind := congrArg Label.kind (a₁ := (p.lab z).rev) he
    have hval := congrArg Fin.val hkind
    rcases alt z hz with ⟨l,hl,_,a⟩|⟨l,_,_,a⟩ <;>
      rcases alt y hy with ⟨r,hr,_,b⟩|⟨r,_,_,b⟩
    · exact (p.lab z).not_rev (he.trans (eq z hz y hy (by omega)).symm)
    · omega
    · omega
    · have same := (l.compare r hd (hu _ hz) (hu _ hy) (hc _ hz _ hy)).resolve_right
        (fun h => h.2.1 hkind)
      exact (p.lab z).not_rev (he.trans same.symm)
  · intro z hz
    rcases alt z hz with ⟨l,_⟩|⟨r,_⟩
    · rw [l.lab]; exact p.low_nonempty (hs _ hz) l
    rcases (r.info hd (hs _ hz) (hu _ hz)).2.2.2 with ⟨_,h⟩|⟨_,h⟩
    · exact card_pos.mp (by omega)
    · exact h.nonempty
  · intro z hz hv hn
    rcases alt z hz with ⟨l,_⟩|⟨_,r,_⟩
    · rw [l.lab];rw [l.level] at hn;exact p.low_size (hs _ hz) l hn
    · omega
  · intro z hz hv hn
    have hi := ((heavy z hz hv).info hd (hs _ hz) (hu _ hz)).2.2.2
    exact (hi.resolve_right (fun h => hn h.2.kind)).2
  · intro z hz y hy hv hw hn
    exact (((heavy z hz hv).compare (heavy y hy hw) hd (hu _ hz)
      (hu _ hy) (hc _ hz _ hy)).resolve_left hn).1
  · intro z hz y hy hv hw hh hk
    have hi := ((heavy y hy hh).info hd (hs _ hy) (hu _ hy)).2.2.2
    obtain ⟨hH,d⟩ := hi.resolve_left fun h => h.1 hk
    rcases alt z hz with ⟨l,_⟩|⟨_,r,_⟩
    · have hle := (hc _ hz _ hy).resolve_right (hH.no_low_below l)
      rw [l.lab,l.level] at hw
      rw [l.lab]
      rcases p.low_rec (hs _ hz) l hw with ⟨h3,sub⟩|⟨h3,sub⟩
      · exact (d.left hH hle.1 h3).trans (card_le_card (union_subset_union sub Subset.rfl))
      · exact (d.right hH hle.2 h3).trans (card_le_card (union_subset_union sub Subset.rfl))
    · omega

end K5.Pattern4
