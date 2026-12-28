import K5.GraphCount
import K5.Clique

/-!
# Screening weighted colourings by independent sets

Reserve `n-d` points of weight zero. Every independent five-set on these
points needs a colour outside the edge packets. The total capacity is
charged for both these colours and the sets lost to the edge packets.
-/

namespace K5
open Finset GraphBound

theorem graph_screen {n d t : ℕ} (hn : 48 ≤ n) (hu : n ≤ 60) (_hd : 5 ≤ d) (hd' : d ≤ 7)
    (w : PointWeight n) (P : PaletteAssignment n t) (hw : (∑ i,w i)=d)
    (hp : Separated P) (hz : shortfall (weightedDemand 1 w) P = 0)
    (hc : ∀ c x, 1 ≤ ((colorClass P c).filter fun A => x ∉ A.val).card)
    (cap : ∀ G : ColorFamily n, IsIntersecting G →
      (∀ x : Fin n, n-3 ≤ (G.filter fun A => x ∉ A.val).card) →
      ∀ U : Finset (Fin n), 41 ≤ U.card → (G.filter fun A => A.val ⊆ U).card ≤ F U.card) :
    ∃ e g : ℕ, e ≤ 5*t ∧ g ≤ t ∧ J (n-d) e ≤ t*(n-4)+g*F (n-d) ∧
    5*(n.choose 5 + (n-1).choose 4*d + J (n-d) e) + e*(H (n-d)-1) ≤
      5*((t-g)*(H n+(n-4)) + g*F n + (n-d).choose 5) := by
  obtain ⟨V,hV,hv⟩ := zero_points w hw
  have hclass := colorClass_isIntersecting P hp
  obtain ⟨p,hp'⟩ := Classical.axiomOfChoice fun c =>
    packet (V:=V) hn (by omega) (by omega) _ (hclass c) (hc c) (cap _ (hclass c))
  obtain ⟨he,hg,h1,h2⟩ := account V p w P hw hz hp' hv
  have htwo : ∀ a ∈ edges p, a.card = 2 := by
    intro a ha
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp ha
    exact (hp' c).1 a hc
  have hj : J V.card (edgeTotal V p) ≤ (independent V p).card := by
    unfold independent
    rw [lift_card (fun A ha => (mem_powersetCard.mp (mem_filter.mp ha).1).2)]
    apply (indep_five V (edges p) htwo (edge_le V p)).trans
    apply card_le_card
    intro A hA
    simp only [mem_filter] at hA ⊢
    exact hA
  rw [hV] at hj h1 h2
  exact ⟨_,_,he,hg,hj.trans h1,by omega⟩

end K5
