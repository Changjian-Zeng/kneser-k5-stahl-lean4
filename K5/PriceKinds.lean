import K5.PriceShape
import K5.CorePrice
import K5.Deep
import K5.HM
import K5.Prefix

/-! # Classification of a color at total weight thirteen -/

namespace K5.Limit
open Finset Prefix

inductive Kind where
  | single | pair | core | short | long | deep
  deriving DecidableEq

def charge (n : ℕ) : Kind → ℕ
  | .single => 0
  | .pair => second n
  | .core => medium n
  | .short => few n
  | .long => many n
  | .deep => large n

def pay (n m : ℕ) : Kind → ℕ
  | .single => 1
  | .pair => 2
  | .core => m-4
  | .short => 8
  | .long => n-4
  | .deep => 126

variable {n t : ℕ}

def Common (G : ColorFamily n) (x : Fin n) : Prop :=
  ∃ J : Finset (Fin n), J.card = 4 ∧ ∀ A ∈ G, x ∉ A.val → J ⊆ A.val

def GainBound : Prop :=
  ∀ {n : ℕ}, 15 ≤ n → n ≤ 23 → ∀ G : ColorFamily n, IsIntersecting G →
    ∀ x : Fin n, 9 ≤ (G.filter fun A => x ∉ A.val).card →
    Common G x ∨ G.card + ((n-6).choose 4 + 2*(n-7).choose 3 + extraGain n) ≤
      (n-1).choose 4 + (G.filter fun A => x ∉ A.val).card

structure Rated (G : ColorFamily n) (x : Fin n) (k : Kind) : Prop where
  capacity : G.card + base n + charge n k ≤ (n-1).choose 4
  deep : k = .deep → ∀ i, 3 ≤ (G.filter fun A => i ∉ A.val).card
  core : k = .core → Common G x
  ordinary : k ≠ .core → k ≠ .deep → (G.filter fun A => x ∉ A.val).card ≤ pay n 12 k

theorem classify (gain : GainBound) (hn : 15 ≤ n) (hu : n ≤ 23)
    (G : ColorFamily n) (hi : IsIntersecting G)
    (ha : ∀ x, 1 ≤ (G.filter fun A => x ∉ A.val).card) :
    ∃ x k, Rated G x k := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨x,_,hx⟩ := exists_min_image univ
    (fun i => (G.filter fun A : Vertex n => i ∉ A.val).card) univ_nonempty
  let a := (G.filter fun A : Vertex n => x ∉ A.val).card
  have hmin (i) : a ≤ (G.filter fun A => i ∉ A.val).card := hx i (mem_univ _)
  have hb : G.card + base n ≤ (n-1).choose 4 := by
    have h := hm_bound (by omega) G hi ha
    unfold base
    have : 1 ≤ (n-6).choose 4 := Nat.choose_pos (by omega)
    omega
  refine ⟨x,?_⟩
  by_cases he : a ≤ 1
  · exact ⟨.single,by simpa [charge] using hb,by simp,by simp,fun _ _ => he⟩
  by_cases he' : a ≤ 2
  · refine ⟨.pair,?_,by simp,by simp,fun _ _ => he'⟩
    have := two_loss (by omega) (by omega) G hi (fun i => by have := hmin i; omega)
    simp only [charge,second]; omega
  by_cases hd : n-4 < a
  · refine ⟨.deep,?_,fun _ i => by have := hmin i; omega,by simp,by simp⟩
    have := deep_loss (by omega) (by omega) G hi (fun i => hd.trans_le (hmin i))
    simp only [charge,large]; omega
  by_cases hc : Common G x
  · refine ⟨.core,?_,by simp,fun _ => hc,by simp⟩
    have := three_loss (by omega) (by omega) G hi (fun i => by have := hmin i; omega)
    simp only [charge,medium]; omega
  by_cases hs : a ≤ 8
  · refine ⟨.short,?_,by simp,by simp,fun _ _ => hs⟩
    have := (core_price_general (by omega) G hi x (show 3 ≤ a by omega)).resolve_left hc
    unfold a at *
    simp only [charge,few]; omega
  refine ⟨.long,?_,by simp,by simp,fun _ _ => le_of_not_gt hd⟩
  have := (gain hn hu G hi x (show 9 ≤ a by omega)).resolve_left hc
  unfold a at *
  simp only [charge,many]; omega

end K5.Limit
