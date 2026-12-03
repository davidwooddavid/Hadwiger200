import HadwigerConstant.Wollan.BoundaryOwners

/-!
# The actual partition of a branch at all its boundary vertices

Each part is connected in the original graph, contains its prescribed
boundary vertex and contains no other boundary vertex. Every old branch
vertex is retained. This is the branch splitting used in Wollan3.2.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph ReedSeymour
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  {S B : Finset V}

noncomputable def boundaryPartition (hBS : B ⊆ S) (Q : Finpartition (S \ B))
    (owner : Q.parts → B) : Finpartition S :=
  Finpartition.ofExistsUnique (Finset.univ.image (boundaryPiece Q owner))
    (by
      intro X hX
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hX
      exact boundaryPiece_subset hBS Q owner b)
    (by
      intro v hv
      obtain ⟨b, hvb⟩ := boundaryPiece_cover Q owner hv
      refine ⟨boundaryPiece Q owner b, ⟨Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, hvb⟩, ?_⟩
      intro Y hY
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hY.1
      by_cases he : c = b
      · exact congrArg (boundaryPiece Q owner) he
      · exact (Finset.disjoint_left.mp (boundaryPiece_disjoint Q owner he) hY.2 hvb).elim)
    (by
      intro h
      obtain ⟨b, _, he⟩ := Finset.mem_image.mp h
      have hb : b.val ∈ boundaryPiece Q owner b := (mem_boundaryPiece Q owner _ _).mpr (Or.inl rfl)
      rw [he] at hb
      exact Finset.notMem_empty _ hb)

theorem boundaryPartition_connected (hBS : B ⊆ S) (Q : Finpartition (S \ B))
    (owner : Q.parts → B) (hQ : ConnectedParts G Q)
    (hEdge : ∀ C : Q.parts, ∃ v ∈ C.val, G.Adj (owner C).val v) :
    ConnectedParts G (boundaryPartition hBS Q owner) := by
  intro X
  obtain ⟨b, _, he⟩ := Finset.mem_image.mp X.property
  rw [← he]
  exact boundaryPiece_connected Q owner hQ hEdge b

end HadwigerConstant.Wollan
