import HadwigerConstant.ReedSeymour.InducedComponents
import HadwigerConstant.ReedSeymour.SplicePartition
import HadwigerConstant.ReedSeymour.EggDecomposition

/-! # One-part connected refinement as an actual partition -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The new piece together with the literal connected components of the
remaining vertices partitions the old piece. -/
noncomputable def insideRefinement (X U : Finset V) : Finpartition X :=
  (inducedComponentPartition G (X \ U)).extendOfLE Finset.sdiff_subset

theorem insideRefinement_parts {X U : Finset V} (hU : U ⊆ X) (hne : U.Nonempty) :
    (insideRefinement (G := G) X U).parts =
      insert U (inducedComponentPartition G (X \ U)).parts := by
  have hlt : X \ U ⊂ X := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    intro he
    obtain ⟨v, hv⟩ := hne
    have hv' := he.symm ▸ hU hv
    exact (Finset.mem_sdiff.mp hv').2 hv
  rw [insideRefinement, Finpartition.parts_extendOfLE_of_lt (inducedComponentPartition G (X \ U)) hlt]
  have he : X \ (X \ U) = U := by
    ext v
    simp only [Finset.mem_sdiff]
    exact ⟨fun h => by by_contra hu; exact h.2 ⟨h.1, hu⟩,
      fun hv => ⟨hU hv, fun h => h.2 hv⟩⟩
  rw [he]

/-- Replace the specified old part, leaving every other old part literally
unchanged. -/
noncomputable def refinePart (P : VertexPartition V) (X : Finset V)
    (hX : X ∈ P.parts) (U : Finset V) : VertexPartition V :=
  splicePartition P {X} (by simpa using hX)
    ((insideRefinement (G := G) X U).copy (by simp))

theorem refinePart_parts (P : VertexPartition V) {X U : Finset V}
    (hX : X ∈ P.parts) (hU : U ⊆ X) (hne : U.Nonempty) :
    (refinePart (G := G) P X hX U).parts =
      (P.parts \ {X}) ∪ insert U (inducedComponentPartition G (X \ U)).parts := by
  change (P.parts \ {X}) ∪ (insideRefinement (G := G) X U).parts = _
  rw [insideRefinement_parts hU hne]

end HadwigerConstant.ReedSeymour
