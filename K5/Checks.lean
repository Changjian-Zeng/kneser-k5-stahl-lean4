import K5.Templates

/-! # Fixed-size covering premises for the independent computations -/

namespace K5.Template
open Finset Prefix

def avoid (n k : ℕ) : Prop :=
  ∀ R ⊆ rows n, R.card = k → ∃ σ : Equiv.Perm (Fin n),
    ∀ i : ↥(stableBoard n), relabel σ (boardVertex i) ∈ rows n ∧
      relabel σ (boardVertex i) ∉ R

def avoidMarked : Prop :=
  ∀ R ⊆ rows 12, R.card = 7 → ∃ σ : Equiv.Perm (Fin 12), σ 0 = 0 ∧
    ∀ A ∈ V0, relabel σ A ∈ rows 12 ∧ relabel σ A ∉ R

theorem ordinary {n k : ℕ} (hn : k ≤ (rows n).card)
    (h : avoid n k) : Cover n (k+1) (rows n) := by
  intro R hr hs
  obtain ⟨U,hU,ht,hc⟩ := exists_subsuperset_card_eq hr (show R.card ≤ k by omega) hn
  obtain ⟨σ,hσ⟩ := h U ht hc
  exact ⟨σ,fun i => ⟨(hσ i).1,fun he => (hσ i).2 (hU he)⟩⟩

theorem weighted (h : avoidMarked) : RequestCover := by
  apply RequestCover.of_transitive (rows 12) rows12 transitive
  intro R hr hs
  obtain ⟨U,hU,ht,hc⟩ := exists_subsuperset_card_eq hr
    (show R.card ≤ 7 by omega) (show 7 ≤ (rows 12).card by rw [rows12]; decide)
  obtain ⟨σ,h0,hσ⟩ := h U ht hc
  exact ⟨σ,h0,fun i hi => ⟨(hσ i hi).1,fun he => (hσ i hi).2 (hU he)⟩⟩

theorem sufficient (h9 : avoid 12 9) (h7 : avoidMarked) (h6 : avoid 13 6) : CoverChecks :=
  ⟨⟨rows 12,rows12,ordinary (by rw [rows12]; decide) h9⟩,weighted h7,
    ⟨rows 13,prescribed,ordinary (by rw [rows13]; decide) h6⟩⟩

/-- The exact interface between the three external computations and
the proof of the forty-one-fold equivalence. -/
theorem reduction (h9 : avoid 12 9) (h7 : avoidMarked) (h6 : avoid 13 6) :
    LastFamily ↔ ∀ n : ℕ, 13 ≤ n → n ≤ 47 → Exact (n:=n) (fun _ => 41) (9*n-8) :=
  forty_one_of_covers (sufficient h9 h7 h6)

end K5.Template
