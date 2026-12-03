import HadwigerConstant.Knitting.LRYDoubleExchange

/-!
# Both literal configurations for the final common-neighbour exchange

The same old nonterminal is removed in both configurations. Each adds
one of the two outside vertices, keeps every other old component, and
retains the two distinguished terminal trees. The restricted eligible
connectivity is transported before the second actual forest is built.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY.Configuration

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}
variable (C : Configuration G groups)

/-- Retain the distinguished terminal trees after replacing a different owner's component. -/
def withReplacement (A : ForestPiece G groups) (howner : A.owner ≠ C.left.owner)
    (F' : PartialForest G groups) (hF' : F'.IsMinimum (Fintype.card V - 1))
    (hkeep : ∀ B ∈ C.forest.components, B ≠ A → B ∈ F'.components) : Configuration G groups where
  forest := F'
  minimum := hF'
  left := C.left
  right := C.right
  left_mem := hkeep C.left C.left_mem (by intro h; exact howner (congrArg ForestPiece.owner h).symm)
  right_mem := hkeep C.right C.right_mem (by
    intro h
    exact howner ((congrArg ForestPiece.owner h).symm.trans C.same_owner.symm))
  distinct := C.distinct
  same_owner := C.same_owner
  x := C.x
  y := C.y
  x_root := C.x_root
  y_root := C.y_root

/-- Both exchanges use the same omitted eligible nonterminal. -/
theorem two_eligible_exchanges (j : I) (u v : V)
    (hu : u ∉ C.forest.vertices) (hv : v ∉ C.forest.vertices) (N : Finset V)
    (hN : N ⊆ (G.neighborFinset u ∩ G.neighborFinset v) ∩ C.forest.ownerVertices j)
    (hmany : (groups j).card + 1 ≤ N.card) :
    ∃ w ∈ N, ∃ D E : Configuration G groups,
      D.x = C.x ∧ D.y = C.y ∧ D.forest.vertices = (insert u C.forest.vertices).erase w ∧
      E.x = C.x ∧ E.y = C.y ∧ E.forest.vertices = (insert v C.forest.vertices).erase w := by
  have hNu : N ⊆ G.neighborFinset u ∩ C.forest.ownerVertices j := by
    intro a ha
    obtain ⟨han, hao⟩ := Finset.mem_inter.mp (hN ha)
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp han).1, hao⟩
  have hNv : N ⊆ G.neighborFinset v := by
    intro a ha
    exact (Finset.mem_inter.mp (Finset.mem_inter.mp (hN ha)).1).2
  obtain ⟨A, hA, howner, hroots, hconn, w, hwN, hwroot, hrestricted,
      F', hF', _, hverts, hkeep⟩ :=
    C.minimum.owner_eligible_exchange C.forest j u hu N hNu hmany
  have hownerVerts : C.forest.ownerVertices j = A.tree.vertices := by
    obtain ⟨B, hB⟩ := Finset.card_eq_one.mp hconn
    have hAmem : A ∈ C.forest.ownerComponents j := Finset.mem_filter.mpr ⟨hA, howner⟩
    rw [hB] at hAmem
    have heq := Finset.mem_singleton.mp hAmem
    rw [PartialForest.ownerVertices, hB, Finset.singleton_biUnion, ← heq]
  have hwA : w ∈ A.tree.vertices := by
    rw [← hownerVerts]
    exact (Finset.mem_inter.mp (hN hwN)).2
  have huA : u ∉ A.tree.vertices := fun h => hu (C.forest.component_subset A hA h)
  have hvA : v ∉ A.tree.vertices := fun h => hv (C.forest.component_subset A hA h)
  rw [hownerVerts] at hrestricted
  have hVconn := eligible_replacement_connected A.tree.vertices N u v w huA hvA hwA hNv hrestricted
  have hwR : w ∉ A.roots := hroots ▸ hwroot
  obtain ⟨F'', hF'', _, hverts', hkeep'⟩ :=
    C.minimum.connected_replacement C.forest A hA v w hv hwA hwR hVconn
  have hownerdiff : A.owner ≠ C.left.owner := by
    intro heq
    have hd := C.distinguished_owner_components
    rw [← howner, heq] at hconn
    omega
  exact ⟨w, hwN, C.withReplacement A hownerdiff F' hF' hkeep,
    C.withReplacement A hownerdiff F'' hF'' hkeep', rfl, rfl, hverts, rfl, rfl, hverts'⟩

end HadwigerConstant.Knitting.LRY.Configuration
