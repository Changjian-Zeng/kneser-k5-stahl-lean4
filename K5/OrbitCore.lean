import K5.Omissions

/-!
# Relabelling with a prescribed four-set

The stabilizer of a set is transitive on five-sets with fixed intersection
size. The same uniformity holds for the coset mapping that set to a given
target.
-/

namespace K5

open Finset
variable {n : ℕ}

def tperm (B S : Finset (Fin n)) :=
  (univ : Finset (Equiv.Perm (Fin n))).filter fun σ => B.map σ.toEmbedding = S

private theorem transport {α : Type} [Fintype α] [DecidableEq α] {A C : Finset α}
    (h : A.card = C.card) : ∃ σ : Equiv.Perm α, ∀ x ∈ A, σ x ∈ C := by
  let p := fun x => x ∈ A
  let q := fun x => x ∈ C
  have he : Fintype.card {x // p x} = Fintype.card {x // q x} := by simp [p,q,h]
  let e := Fintype.equivOfCardEq he
  let d := Fintype.equivOfCardEq (show Fintype.card {x // ¬ p x} =
    Fintype.card {x // ¬ q x} by rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, he])
  refine ⟨Equiv.subtypeCongr e d,?_⟩
  intro x hx
  have hp : p x := hx
  simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp]
  exact (e ⟨x,hp⟩).property

private theorem transport_map {A C : Finset (Fin n)} (σ : Equiv.Perm (Fin n))
    (h : A.card = C.card) (ht : ∀ x ∈ A, σ x ∈ C) : A.map σ.toEmbedding = C := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact ht y hy
  · rw [card_map,h]

theorem tperm_pos {s : ℕ} {B S : Finset (Fin n)} (hb : B.card = s) (hs : S.card = s) :
    0 < (tperm B S).card := by
  have h := hb.trans hs.symm
  obtain ⟨σ,hσ⟩ := transport h
  exact card_pos.mpr ⟨σ,mem_filter.mpr ⟨mem_univ _,transport_map σ h hσ⟩⟩

theorem inter_relabel {B S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : σ ∈ tperm B S) (A : Vertex n) :
    ((relabel σ A).val ∩ S).card = (A.val ∩ B).card := by
  change (A.val.map σ.toEmbedding ∩ S).card = _
  rw [← (mem_filter.mp h).2,← map_inter,card_map]

/-- Choose bijections on the core and its complement independently. -/
private theorem stabilizer_transitive (B : Finset (Fin n)) (A C : Vertex n)
    (he : (A.val ∩ B).card = (C.val ∩ B).card) :
    ∃ τ : Equiv.Perm (Fin n), B.map τ.toEmbedding = B ∧ relabel τ A = C := by
  let p := fun x => x ∈ B
  have h : (A.val.subtype p).card = (C.val.subtype p).card := by
    simp only [p,card_subtype,filter_mem_eq_inter,he]
  have h' : (A.val.subtype (fun x => ¬ p x)).card =
      (C.val.subtype (fun x => ¬ p x)).card := by
    rw [card_subtype,card_subtype]
    rw [card_subtype,card_subtype] at h
    have ha := card_filter_add_card_filter_not (s := A.val) p
    have hc := card_filter_add_card_filter_not (s := C.val) p
    rw [A.property] at ha
    rw [C.property] at hc
    omega
  obtain ⟨e,he'⟩ := transport h
  obtain ⟨d,hd⟩ := transport h'
  let τ := Equiv.subtypeCongr (p := p) (q := p) e d
  refine ⟨τ,transport_map τ rfl ?_,Subtype.ext <| transport_map τ (A.property.trans C.property.symm) ?_⟩
  · intro x hx
    have hp : p x := hx
    simp only [τ,Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hp]
    exact (e ⟨x,hp⟩).property
  · intro x hx
    by_cases hp : p x
    · simp only [τ,Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos hp]
      exact mem_subtype.mp (he' ⟨x,hp⟩ (mem_subtype.mpr hx))
    · simp only [τ,Equiv.subtypeCongr,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg hp]
      exact mem_subtype.mp (hd ⟨x,hp⟩ (mem_subtype.mpr hx))

theorem core_uniform (B S : Finset (Fin n)) (f : Vertex n → ℕ) (A C : Vertex n)
    (he : (A.val ∩ B).card = (C.val ∩ B).card) :
    (∑ σ ∈ tperm B S, f (relabel σ A)) = ∑ σ ∈ tperm B S, f (relabel σ C) := by
  obtain ⟨τ,ht,rfl⟩ := stabilizer_transitive B A C he
  let E : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ,
      fun σ => by ext; simp, fun σ => by ext; simp⟩
  symm
  apply sum_equiv E
  · intro σ
    have hm : B.map (E σ).toEmbedding = B.map σ.toEmbedding := by
      calc
        _ = (B.map τ.toEmbedding).map σ.toEmbedding := (map_map _ _ _).symm
        _ = _ := by rw [ht]
    simp [tperm,hm]
  · intro σ _
    rw [relabel_trans]
    rfl

end K5
