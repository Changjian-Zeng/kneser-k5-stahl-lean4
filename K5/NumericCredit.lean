import K5.NumericTable
import K5.Credit

namespace K5.Numeric

/-- A profile of ordinary size bounds, needed only at positive table entries. -/
def Profile : Prop :=
  ∀ {n a : ℕ}, 11 ≤ n → n ≤ 31 → 0 < loss n a →
    ∀ F : ColorFamily n, IsIntersecting F →
      (∃ x : Fin n, (F.filter fun A => x ∉ A.val).card ≤ a) ∨
      F.card + loss n a ≤ (n-1).choose 4

/-- Only the middle orders use the four-set alternative. -/
def CoreProfile : Prop :=
  ∀ {n a : ℕ}, 13 ≤ n → n ≤ 23 → a = n-5 →
    ∀ F : ColorFamily n, IsIntersecting F →
      (∃ x : Fin n, (F.filter fun A => x ∉ A.val).card ≤ 2) ∨
      (∃ x : Fin n, ∃ I : Finset (Fin n), I.card = 4 ∧ ∀ A ∈ F, x ∉ A.val → I ⊆ A.val) ∨
      F.card + min (loss n a) (R n - a) ≤ (n-1).choose 4

/-- The checked recurrence applied to separated assignments with base demand two. -/
theorem lower (plain : Profile) (core : CoreProfile) {n d : ℕ}
    (hn : 10 ≤ n) (hn' : n ≤ 31) (hd : d ≤ 8) :
    Credit.Bound 2 n (n-7+d) d 0 1 := by
  refine positive (fun n d c L => Credit.Bound 2 n (n-7+d) d c L)
    (fun _ _ _ => Credit.zero) (fun h hl => h.mono hl) ?_ ?_ ?_ hn hn' hd
  · intro d c L h
    exact Credit.ten (by omega) h
  · intro n d c L a h11 h31 hz hp h1 h2
    refine Credit.stepPlain h11 (plain h11 h31 hz) hp ?_ ?_
    · rw [show n-7+d-1 = n-1-7+d by omega]
      exact h1
    · intro h
      rw [show n-7+d-1 = n-7+(d-1) by omega]
      exact h2 h
  · intro n d c L a h13 h23 ha hp h1 h2 h3 h4
    refine Credit.step (by omega) (core h13 h23 ha) hp ?_ ?_ ?_ ?_
    · rw [show n-7+d-1 = n-1-7+d by omega]
      exact h1
    · intro h
      rw [show n-7+d-1 = n-7+(d-1) by omega]
      exact h2 h
    · rw [show n-7+d-1 = n-1-7+d by omega]
      exact h3
    · intro h
      rw [show n-7+d-1 = n-7+(d-1) by omega]
      exact h4 h

end K5.Numeric
