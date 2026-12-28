import K5.Schrijver.CubicalTucker
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! Tucker's lemma on the poset of nonempty disjoint signed pairs.
Extend the cube by one nonnegative coordinate. The missing absolute
value used as a threshold ensures that adjacent vertices give
comparable signed pairs. -/

namespace K5

namespace Tucker
open Finset

variable {m d : ℕ}

private theorem missing (v : Fin m → ℕ) : ∃ t ≤ m, ∀ i, v i ≠ t := by
  have h : (univ.image v).card < (range (m+1)).card := by
    have := card_image_le (s := univ) (f := v)
    rw [card_range]
    rw [card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨t,ht,hv⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨t,Nat.le_of_lt_succ (mem_range.mp ht),fun i e => hv (mem_image.mpr ⟨i,mem_univ _,e⟩)⟩

noncomputable def threshold (u : Fin m → ℤ) : ℕ :=
  (missing (fun i => (u i).natAbs)).choose

private theorem threshold_spec (u : Fin m → ℤ) :
    threshold u ≤ m ∧ ∀ i, (u i).natAbs ≠ threshold u :=
  (missing (fun i => (u i).natAbs)).choose_spec

private theorem threshold_neg (u : Fin m → ℤ) :
    threshold (fun i => -u i) = threshold u := by
  simp [threshold]

noncomputable def pos (u : Fin m → ℤ) := univ.filter fun i => (threshold u : ℤ) < u i
noncomputable def neg (u : Fin m → ℤ) := univ.filter fun i => u i < -(threshold u : ℤ)

private theorem disj (u : Fin m → ℤ) : Disjoint (pos u) (neg u) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have a : (threshold u : ℤ) < u i := (mem_filter.mp hi).2
  have b : u i < -(threshold u : ℤ) := (mem_filter.mp hj).2
  omega

private theorem flip (u : Fin m → ℤ) :
    pos (fun i => -u i) = neg u ∧ neg (fun i => -u i) = pos u := by
  constructor <;> ext i <;> simp only [pos,neg,mem_filter,mem_univ,true_and,threshold_neg] <;> omega

private theorem mono {u v : Fin m → ℤ} (hadj : ∀ i, (u i-v i).natAbs ≤ 1)
    (ht : threshold v ≤ threshold u) : pos u ⊆ pos v ∧ neg u ⊆ neg v := by
  constructor
  · intro i hi
    have a : (threshold u : ℤ) < u i := (mem_filter.mp hi).2
    have b := (threshold_spec v).2 i
    exact mem_filter.mpr ⟨mem_univ i,show (threshold v : ℤ) < v i by have := hadj i; omega⟩
  · intro i hi
    have a : u i < -(threshold u : ℤ) := (mem_filter.mp hi).2
    have b := (threshold_spec v).2 i
    exact mem_filter.mpr ⟨mem_univ i,show v i < -(threshold v : ℤ) by have := hadj i; omega⟩

def norm (u : Fin d → ℤ) := univ.sup fun i => (u i).natAbs
def radius (d : ℕ) := 2*(d+2)

def extend (u : Fin d → ℤ) : Fin (d+1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) ((radius d : ℤ) - (norm u : ℤ)) u

private theorem extend_nonempty (u : Fin d → ℤ) :
    (pos (extend u) ∪ neg (extend u)).Nonempty := by
  by_contra! h
  have hn (i : Fin (d+1)) : (extend u i).natAbs ≤ d+1 := by
    have he : i ∉ (pos (extend u) ∪ neg (extend u)) := by rw [h];simp
    simp only [pos,neg,mem_union,mem_filter,mem_univ,true_and] at he
    have := (threshold_spec (extend u)).1
    omega
  have hb : norm u ≤ d+1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    simpa [extend] using hn i.succ
  have hl := hn 0
  simp only [extend, Fin.cons_zero,radius] at hl
  omega

private theorem extend_adj {u v : Fin d → ℤ} (h : ∀ i, (u i-v i).natAbs ≤ 1) :
    ∀ i, (extend u i - extend v i).natAbs ≤ 1 := by
  have h1 : norm u ≤ norm v + 1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    have hi : (v i).natAbs ≤ norm v := le_sup (f := fun j => (v j).natAbs) (mem_univ i)
    have := h i
    omega
  have h2 : norm v ≤ norm u + 1 := by
    apply Finset.sup_le_iff.mpr
    intro i _
    have hi : (u i).natAbs ≤ norm u := le_sup (f := fun j => (u j).natAbs) (mem_univ i)
    have := h i
    omega
  intro i
  cases i using Fin.cases with
  | zero => simp only [extend,Fin.cons_zero];omega
  | succ j => simpa [extend] using h j

private theorem extend_neg {u : Fin d → ℤ} (hu : ∀ i, (u i).natAbs ≤ radius d)
    (hb : ∃ i, (u i).natAbs = radius d) :
    extend (fun i => -u i) = (fun i => -extend u i) := by
  obtain ⟨i,hi⟩ := hb
  have he : norm u = radius d := by
    exact le_antisymm (Finset.sup_le_iff.mpr fun j _ => hu j)
      (hi ▸ (show (u i).natAbs ≤ norm u from le_sup (f := fun j => (u j).natAbs) (mem_univ i)))
  have hn : norm (fun i => -u i) = norm u := by simp [norm]
  funext j
  cases j using Fin.cases with
  | zero => simp [extend,hn,he]
  | succ k => simp [extend]

end Tucker

open Tucker in
/-- An odd labelling of nonempty disjoint signed pairs with fewer than
`m` absolute labels has two comparable faces with opposite labels. -/
theorem tucker {m : ℕ} (hm : 2 ≤ m) (L : Finset (Fin m) → Finset (Fin m) → ℤ)
    (hb : ∀ A B, Disjoint A B → (A ∪ B).Nonempty → 1 ≤ (L A B).natAbs ∧ (L A B).natAbs < m)
    (ho : ∀ A B, Disjoint A B → (A ∪ B).Nonempty → L B A = -L A B) :
    ∃ A B C D, Disjoint A B ∧ (A ∪ B).Nonempty ∧ Disjoint C D ∧ (C ∪ D).Nonempty ∧
      A ⊆ C ∧ B ⊆ D ∧ L A B + L C D = 0 := by
  obtain ⟨d,rfl⟩ : ∃ d, m = d+1 := ⟨m-1,by omega⟩
  let lab := fun u : Fin d → ℤ => L (pos (extend u)) (neg (extend u))
  have hbd (u : Fin d → ℤ) (_ : ∀ r, (u r).natAbs ≤ radius d) :
      1 ≤ (lab u).natAbs ∧ (lab u).natAbs ≤ d := by
    have h := hb _ _ (disj _) (extend_nonempty u)
    exact ⟨h.1,Nat.le_of_lt_succ h.2⟩
  have hantip (u : Fin d → ℤ) (hu : ∀ r, (u r).natAbs ≤ radius d)
      (hu' : ∃ r, (u r).natAbs = radius d) : lab (fun i => -u i) = -lab u := by
    unfold lab
    rw [extend_neg hu hu',(flip (extend u)).1,(flip (extend u)).2]
    exact ho _ _ (disj _) (extend_nonempty u)
  obtain ⟨u,v,_,_,huv,h⟩ := Schrijver.cubical_tucker_lemma (d := d) (N := radius d)
    (by omega) (by unfold radius;omega) lab hbd hantip
  rcases le_total (threshold (extend v)) (threshold (extend u)) with hle | hle
  · obtain ⟨hp,hn⟩ := Tucker.mono (extend_adj huv) hle
    exact ⟨_,_,_,_,disj _,extend_nonempty u,disj _,extend_nonempty v,hp,hn,h⟩
  · have hvu : ∀ i, (v i-u i).natAbs ≤ 1 := fun i => by have := huv i;omega
    obtain ⟨hp,hn⟩ := Tucker.mono (extend_adj hvu) hle
    exact ⟨_,_,_,_,disj _,extend_nonempty v,disj _,extend_nonempty u,hp,hn,(add_comm _ _).trans h⟩

end K5
