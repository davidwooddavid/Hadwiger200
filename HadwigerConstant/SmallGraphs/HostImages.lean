import HadwigerConstant.Graph.InducedFlatten
import HadwigerConstant.SmallGraphs.ComplementNeighbours

/-! # Literal vertex-set images for the induced localisation host -/

namespace HadwigerConstant.SmallGraphs
open Graph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

omit [Fintype V] in
lemma host_card (H : Finset V) : Fintype.card (H : Set V) = H.card := by
  let e : (H : Set V) ≃ H :=
    { toFun := fun v => ⟨v.val, v.property⟩
      invFun := fun v => ⟨v.val, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_coe H)

def hostRestriction (H U : Finset V) : Finset (H : Set V) :=
  Finset.univ.filter (fun v => v.val ∈ U)

omit [Fintype V] in
lemma host_image_inter_card (H U : Finset V) (B : Finset (H : Set V)) :
    ((flatSet H B ∩ U).card) = (B ∩ hostRestriction H U).card := by
  have he : flatSet H B ∩ U = flatSet H (B ∩ hostRestriction H U) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvB, hvU⟩ := Finset.mem_inter.mp hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hvB
      exact Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr
        ⟨hb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvU⟩⟩, rfl⟩
    · intro hv
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨b, (Finset.mem_inter.mp hb).1, rfl⟩,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hb).2).2⟩
  rw [he, flatSet_card]

omit [Fintype V] in
lemma host_remaining_flatSet (H U : Finset V) :
    flatSet H (Finset.univ \ hostRestriction H U) = H \ U := by
  ext v
  constructor
  · intro hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    have hbU : b.val ∉ U := by
      intro h
      exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact Finset.mem_sdiff.mpr ⟨b.property, hbU⟩
  · intro hv
    obtain ⟨hvH, hvU⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_image.mpr ⟨⟨v, hvH⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      intro h
      exact hvU (Finset.mem_filter.mp h).2⟩, rfl⟩

omit [Fintype V] in
lemma host_outside_neighbours_image (G : SimpleGraph V) (H U : Finset V) (v : (H : Set V)) :
    flatSet H (outsideNeighbours (G.induce (H : Set V)) (hostRestriction H U) v) =
      (H \ U).filter (G.Adj v.val) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hbdom, hvb⟩ := Finset.mem_filter.mp hb
    have hbU : b.val ∉ U := by
      intro h
      exact (Finset.mem_sdiff.mp hbdom).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨b.property, hbU⟩, hvb⟩
  · intro hx
    obtain ⟨hxdom, hvx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxH, hxU⟩ := Finset.mem_sdiff.mp hxdom
    refine Finset.mem_image.mpr ⟨⟨x, hxH⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
      intro h
      exact hxU (Finset.mem_filter.mp h).2⟩, hvx⟩

omit [Fintype V] in
lemma host_complement_connected (G : SimpleGraph V) (H U : Finset V) (k : ℕ)
    (h : VertexConnected ((G.induce (H : Set V)).induce
      ((Finset.univ \ hostRestriction H U : Finset (H : Set V)) : Set (H : Set V))) k) :
    VertexConnected (G.induce ((H \ U : Finset V) : Set V)) k := by
  rw [← host_remaining_flatSet H U]
  exact h.iso (flattenIso G H (Finset.univ \ hostRestriction H U))

lemma fixedNeighbours_bound (G : SimpleGraph V) {k : ℕ} (hG : VertexConnected G k) (v : V) :
    k ≤ (G.neighborFinset v).card := by
  have hd := hG.le_degree G v
  rw [← G.card_neighborFinset_eq_degree v] at hd
  exact hd

/-- The fixed k-neighbour sets in the source are selected before sampling. -/
noncomputable def fixedNeighbours (G : SimpleGraph V) {k : ℕ} (hG : VertexConnected G k) (v : V) :
    Finset V := by
  classical
  exact (Finset.exists_subset_card_eq (fixedNeighbours_bound G hG v)).choose

lemma fixedNeighbours_spec (G : SimpleGraph V) {k : ℕ} (hG : VertexConnected G k) (v : V) :
    (fixedNeighbours G hG v).card = k ∧ ∀ x ∈ fixedNeighbours G hG v, G.Adj v x := by
  classical
  have h := (Finset.exists_subset_card_eq (fixedNeighbours_bound G hG v)).choose_spec
  exact ⟨h.2, fun x hx => (G.mem_neighborFinset v x).mp (h.1 hx)⟩

end
end HadwigerConstant.SmallGraphs
