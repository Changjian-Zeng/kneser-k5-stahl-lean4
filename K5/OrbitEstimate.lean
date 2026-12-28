import K5.Slice

/-!
# Counting omissions off a prescribed four-set

Partition the stable board and all vertices by the number of specified
positions used. Record the stable density in each part in units of 1/1680.
-/

namespace K5.Cycle
open Finset
abbrev Block := Finset (Fin 12)
abbrev Slot := ↥(stableBoard 12)

def layer (F : Finset Block) (B : Block) (j : ℕ) :=
  (F.filter fun A => (A ∩ B).card = j).card

def allFive : Finset Block := (univ : Block).powersetCard 5

private theorem board_size (B : Block) (j : ℕ) :
    ((univ : Finset Slot).filter fun i => (i.val ∩ B).card = j).card =
      layer (stableBoard 12) B j := by
  change (((stableBoard 12).attach).filter fun i => (i.val ∩ B).card = j).card = _
  rw [filter_attach (fun A => (A ∩ B).card = j),card_map,card_attach]
  rfl

private theorem full_size (B : Block) (j : ℕ) :
    ((univ : Finset (Vertex 12)).filter fun i => (i.val ∩ B).card = j).card =
      layer allFive B j := by
  unfold layer
  refine card_bij (fun i _ => i.val) (fun i hi => mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,i.property⟩,(mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro A hA
  obtain ⟨ha,hj⟩ := mem_filter.mp hA
  exact ⟨⟨A,(mem_powersetCard.mp ha).2⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩

def Valid (B : Block) (p : ℕ → ℕ) : Prop :=
  ∀ j : Fin 5, 1680 * layer (stableBoard 12) B j = p j * layer allFive B j

theorem estimate (B S : Block) (hb : B.card = 4) (hs : S.card = 4)
    (p : ℕ → ℕ) (valid : Valid B p) (f : Vertex 12 → ℕ)
    (hit : ∀ σ : Equiv.Perm (Fin 12), 1 ≤ ∑ i : Slot, f (relabel σ (boardVertex i))) :
    1680 ≤ ∑ A : Vertex 12, p (A.val ∩ S).card * f A := by
  have hv : ∀ j : Fin (4+1),
      1680 * ((univ : Finset Slot).filter fun i => ((boardVertex i).val ∩ B).card = j.val).card =
        p j * ((univ : ColorFamily 12).filter fun A => (A.val ∩ B).card = j.val).card := by
    intro j
    exact (congrArg (1680 * ·) (board_size B j.val)).trans ((valid j).trans
      (congrArg (p j * ·) (full_size B j.val).symm))
  exact slice_estimate univ boardVertex B S hb hs 1680 1 p hv f fun σ _ => hit σ

end K5.Cycle
