import HadwigerConstant.Graph.ConnectedUnions

/-! # Connecting the private labelled branches to their knitted sets -/

namespace HadwigerConstant.SmallGraphs
open Graph
universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V}

/-- A connected base plus connected pieces each joined to it by an
actual edge is connected. This is the last connectivity step of thinning. -/
theorem connected_union_with_edges (base : Set V) (piece : I → Set V)
    (hbase : (G.induce base).Connected)
    (hpiece : ∀ i, (G.induce (piece i)).Connected)
    (hedge : ∀ i, ∃ x ∈ base, ∃ y ∈ piece i, G.Adj x y) :
    (G.induce (base ∪ {v | ∃ i, v ∈ piece i})).Connected := by
  obtain ⟨root⟩ := hbase.nonempty
  apply G.induce_connected_of_patches root.val (Or.inl root.property)
  intro v hv
  rcases hv with hb | ⟨i, hi⟩
  · exact ⟨base, Set.subset_union_left, root.property, hb,
      hbase.preconnected ⟨root.val, root.property⟩ ⟨v, hb⟩⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := hedge i
    have hc := SimpleGraph.connected_induce_union hbase.preconnected (hpiece i).preconnected hx hy hxy
    have hsub : base ∪ piece i ⊆ base ∪ {v | ∃ j, v ∈ piece j} := by
      rintro z (hz | hz)
      · exact Or.inl hz
      · exact Or.inr ⟨i, hz⟩
    exact ⟨base ∪ piece i, hsub, Or.inl root.property, Or.inr hi,
      hc.preconnected _ _⟩

end HadwigerConstant.SmallGraphs
