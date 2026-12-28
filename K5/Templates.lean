import K5.Paired

/-! # Explicit paired templates and reduction to fixed-size coverings -/

namespace K5.Template
open Finset Prefix

variable {n : ℕ}

/-- Consecutive even and odd positions are paired. At order thirteen
the last position forms a singleton block. -/
def block (i : Fin n) := i.val / 2

def rows (n : ℕ) : ColorFamily n := univ.filter fun A => (A.val.image block).card = 5

private def listRows (n : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard 5).filter fun A => (A.image block).card = 5

private theorem mem_rows {A : Vertex n} : A ∈ rows n ↔ A.val ∈ listRows n := by
  simp [rows,listRows,mem_powersetCard,A.property]

private theorem same (n : ℕ) : (rows n).image Subtype.val = listRows n := by
  ext A
  constructor
  · intro h
    obtain ⟨V,hv,rfl⟩ := mem_image.mp h
    exact mem_rows.mp hv
  · intro h
    exact mem_image.mpr ⟨⟨A,(mem_powersetCard.mp (mem_filter.mp h).1).2⟩,mem_rows.mpr h,rfl⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem rows12 : (rows 12).card = 192 := by
  rw [← card_image_of_injective _ Subtype.val_injective,same]
  decide +kernel

theorem rows13 : (rows 13).card = 432 := by
  rw [← card_image_of_injective _ Subtype.val_injective,same]
  decide +kernel

theorem prescribed : MatchShape (rows 13) := by
  have h : ∀ j : Fin 3, ((listRows 13).filter fun A => (A ∩ ends).card = j.val).card =
      if j.val = 0 then 112 else if j.val = 1 then 320 else 0 := by decide +kernel
  intro j
  rw [← h j,← same]
  have he : ((rows 13).filter fun A => (A.val ∩ ends).card = j.val).image Subtype.val =
      ((rows 13).image Subtype.val).filter fun A => (A ∩ ends).card = j.val := by
    ext A
    simp only [mem_filter,mem_image]
    constructor
    · rintro ⟨B,⟨hb,hc⟩,rfl⟩
      exact ⟨⟨B,hb,rfl⟩,hc⟩
    · rintro ⟨⟨B,hb,rfl⟩,hc⟩
      exact ⟨B,⟨hb,hc⟩,rfl⟩
  rw [← he,card_image_of_injective _ Subtype.val_injective]

def rotate (y i : Fin 12) : Fin 12 :=
  ⟨2*((block y + block i)%6)+(y.val+i.val)%2,by omega⟩

theorem transitive (y : Fin 12) : ∃ σ : Equiv.Perm (Fin 12), σ 0 = y ∧
    ∀ A ∈ rows 12, relabel σ A ∈ rows 12 := by
  have hi : ∀ y i j, rotate y i = rotate y j → i = j := by decide +kernel
  have hb : ∀ y i j, block (rotate y i) = block (rotate y j) → block i = block j := by
    decide +kernel
  let σ := Equiv.ofBijective (rotate y)
    (Function.Injective.bijective_of_finite (fun i j => hi y i j))
  refine ⟨σ,(show ∀ y, rotate y 0 = y by decide +kernel) y,?_⟩
  intro A ha
  have hin : Set.InjOn block (A.val : Set (Fin 12)) :=
    card_image_iff.mp ((mem_filter.mp ha).2.trans A.property.symm)
  apply mem_filter.mpr
  refine ⟨mem_univ _,(card_image_of_injOn ?_).trans (relabel σ A).property⟩
  intro i hi' j hj' he
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hi'
  obtain ⟨b,hb',rfl⟩ := mem_map.mp hj'
  exact congrArg σ (hin ha hb' (hb y a b he))

end K5.Template
