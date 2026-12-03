import HadwigerConstant.IntermediateDensity.UnsuitableDefinitions
import HadwigerConstant.Graph.ClosedNeighbourhood

/-! # Literal suitable blocks have the induced minimum degree used in the model assembly -/
set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph Probability
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- The sampled block is nonempty because b>=1. Its indexed neighbour
condition is exactly the actual induced degree condition at every vertex. -/
theorem SuitableBlock.minDegree {G : SimpleGraph V} {α : ℝ} {b : ℕ} {f : Fin b ↪ V}
    (h : SuitableBlock G α f) (hb : 1 ≤ b) :
    5 ≤ (G.induce (embeddingSet f : Set V)).minDegree := by
  let i₀ : Fin b := ⟨0,by omega⟩
  letI : Nonempty (embeddingSet f : Set V) :=
    ⟨⟨f i₀,(mem_embeddingSet f _).mpr ⟨i₀,rfl⟩⟩⟩
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  intro x
  rw [degree_induce_finset]
  obtain ⟨i,hi⟩ := (mem_embeddingSet f x.val).mp x.property
  have hd := h.1 i
  have he : (embeddingSet f).filter (G.Adj (f i))=
      G.neighborFinset x.val  ∩  embeddingSet f := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_inter,SimpleGraph.mem_neighborFinset]
    rw [hi]
    tauto
  rw [he] at hd
  exact hd

assert_no_sorry SuitableBlock.minDegree
#print axioms SuitableBlock.minDegree
end HadwigerConstant.IntermediateDensity
