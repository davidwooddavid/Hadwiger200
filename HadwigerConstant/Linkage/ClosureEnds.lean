import HadwigerConstant.Linkage.ClosureInvariance
import HadwigerConstant.Linkage.TreacherousEnds
import HadwigerConstant.Linkage.RestrictedDegree
import HadwigerConstant.Graph.PairEndEmbedding

/-! # Exact terminal counts and terminal exclusion for TW closure sets -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

omit [Fintype V] in
lemma pairEnds_card_of_injective (hinj : Function.Injective (Function.uncurry ends)) :
    (Graph.pairEnds ends).card = 2 * k := by
  have heq : Graph.pairEnds ends = Finset.univ.image (Function.uncurry ends) := by
    ext v
    rw [Graph.mem_pairEnds_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, h | h⟩
      · exact ⟨(j, false), h.symm⟩
      · exact ⟨(j, true), h.symm⟩
    · rintro ⟨⟨j, b⟩, h⟩
      cases b
      · exact ⟨j, Or.inl h.symm⟩
      · exact ⟨j, Or.inr h.symm⟩
  rw [heq, Finset.card_image_of_injective _ hinj]
  simp [mul_comm]

lemma sideClosure_disjoint_ends (L : Partial G ends bound) (i : Fin k) (b : Bool) :
    Disjoint (L.sideClosure i b) (Graph.pairEnds ends) := by
  apply Finset.disjoint_left.mpr
  intro v hv hvEnd
  obtain ⟨j, h | h⟩ := (Graph.mem_pairEnds_iff ends v).mp hvEnd
  · exact L.side_closure_avoids_end i j b false (h ▸ hv)
  · exact L.side_closure_avoids_end i j b true (h ▸ hv)

lemma treacherousNeighbors_disjoint_ends (L : Partial G ends bound) (i : Fin k) (v : V) :
    Disjoint (L.treacherousNeighbors i v) (Graph.pairEnds ends) := by
  apply Finset.disjoint_left.mpr
  intro u hu huEnd
  have htr := mem_treacherousNeighbors.mp hu
  obtain ⟨j, h | h⟩ := (Graph.mem_pairEnds_iff ends u).mp huEnd
  · exact htr.not_end j false h
  · exact htr.not_end j true h

end HadwigerConstant.Linkage.ThomasWollan.Partial
