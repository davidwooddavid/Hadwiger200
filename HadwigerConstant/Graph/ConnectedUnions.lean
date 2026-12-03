import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! Connected branch unions used in the transfer observations of Section4
and in attaching terminal paths. Each added connected set meets the base. -/

set_option autoImplicit false
namespace HadwigerConstant.Graph

universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V}

/-- A connected base together with connected pieces meeting the base is connected. -/
theorem connected_union_attached (base : Set V) (piece : I → Set V)
    (hbase : (G.induce base).Connected)
    (hpiece : ∀ i, (G.induce (piece i)).Connected)
    (hmeet : ∀ i, (base ∩ piece i).Nonempty) :
    (G.induce (base ∪ {x | ∃ i, x ∈ piece i})).Connected := by
  obtain ⟨root⟩ := hbase.nonempty
  apply G.induce_connected_of_patches root.val (Or.inl root.property)
  intro x hx
  rcases hx with hxb | ⟨i, hxi⟩
  · exact ⟨base, Set.subset_union_left, root.property, hxb,
      hbase.preconnected ⟨root.val, root.property⟩ ⟨x, hxb⟩⟩
  · have hconn := SimpleGraph.induce_union_connected hbase.preconnected
      (hpiece i).preconnected (hmeet i)
    have hsub : base ∪ piece i ⊆ base ∪ {x | ∃ i, x ∈ piece i} := by
      rintro v (hv | hv)
      · exact Or.inl hv
      · exact Or.inr ⟨i, hv⟩
    exact ⟨base ∪ piece i, hsub, Or.inl root.property, Or.inr hxi,
      hconn.preconnected _ _⟩

end HadwigerConstant.Graph
