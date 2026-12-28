import K5.Wide
import K5.ShortGrid
import K5.ShiftRank

namespace K5
open Shadow Cap
theorem large_cut {n a z : ℕ} (hn : 13 ≤ n) (hu : n ≤ 60)
    (row : LocalRow n a z) (haa : a ≤ n-4) (F : ColorFamily n) (hi : IsIntersecting F)
    (hg : ∀ x, a < (away F x).card) :
    F.card + z ≤ (n-1).choose 4 := by
  by_contra! hl
  have hlarge : ∀ x, limit n < (away F x).card := by
    intro x
    by_contra! h
    obtain ⟨hp,_,A,hA,e,hc⟩ := single_point_shadow (by omega) F hi x
    have hx := hg x
    unfold away at h hx
    have := row A hA (by omega) (by omega)
    omega
  by_cases sh : IsLeftShifted F
  · obtain ⟨x,hx⟩ := shifted_small (by omega) F hi sh
    exact (hlarge x).not_ge hx
  unfold IsLeftShifted at sh
  push Not at sh
  obtain ⟨i,j,hij,ne⟩ := sh
  have hg' : ∀ x, a < (away (shiftFamily i j F) x).card := by
    intro x
    by_cases hx : x = i
    · subst x; exact no_jump (by omega) (by omega) (wide_cross (by omega) hu) haa i j hij.ne F hi hlarge
    exact (hg x).trans_le (outside_le_shiftFamily_of_ne hx F)
  have h := large_cut hn hu row haa _ (shiftFamily_isIntersecting i j F hi) hg'
  rw [shiftFamily_card] at h
  omega
termination_by familyWeight F
decreasing_by exact shiftFamily_weight_lt hij F ne


theorem deep_loss {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 60) (F : ColorFamily n)
    (hi : IsIntersecting F) (hg : ∀ x, n-4 < (F.filter fun A => x ∉ A.val).card) :
    F.card + ((n-4).choose 4 - (n-4).choose 2) ≤ (n-1).choose 4 :=
  large_cut (a:=n-4) hn (by omega) (deep_grid hn hu) (by omega) F hi hg

theorem two_loss {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 25) (F : ColorFamily n)
    (hi : IsIntersecting F) (hg : ∀ x, 1 < (F.filter fun A => x ∉ A.val).card) :
    F.card + ((n-6).choose 4 + (n-7).choose 3 - 2) ≤ (n-1).choose 4 :=
  large_cut (a:=1) hn (by omega) (local2 hn hu) (by omega) F hi hg

theorem three_loss {n : ℕ} (hn : 13 ≤ n) (hu : n ≤ 25) (F : ColorFamily n)
    (hi : IsIntersecting F) (hg : ∀ x, 2 < (F.filter fun A => x ∉ A.val).card) :
    F.card + ((n-5).choose 4 - (n-5)) ≤ (n-1).choose 4 :=
  large_cut (a:=2) hn (by omega) (local3 hn hu) (by omega) F hi hg

end K5
