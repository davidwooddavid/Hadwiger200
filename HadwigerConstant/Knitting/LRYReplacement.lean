import HadwigerConstant.Knitting.LRYExchange
import HadwigerConstant.Knitting.LRYDegree

/-!
# Owner exchanges preserving the separated distinguished terminals

An owner with at least one more eligible neighbour than terminals has
exactly one component. The literal component exchange therefore retains
both distinguished components, which belong to a disconnected owner.
This produces another admissible extremal-choice competitor with exactly
one outside vertex and one old nonterminal exchanged.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

namespace PartialForest

theorem IsMinimum.owner_eligible_exchange (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (j : I) (u : V) (hu : u ∉ F.vertices) (N : Finset V)
    (hN : N ⊆ G.neighborFinset u ∩ F.ownerVertices j) (hmany : (groups j).card + 1 ≤ N.card) :
    ∃ A ∈ F.components, A.owner = j ∧ A.roots = groups j ∧
      (F.ownerComponents j).card = 1 ∧ ∃ v ∈ N, v ∉ groups j ∧
      ((eligibleGraph G u N).induce (((insert u (F.ownerVertices j)).erase v : Finset V) : Set V)).Connected ∧
      ∃ F' : PartialForest G groups, F'.IsMinimum bound ∧
        F'.components.card = F.components.card ∧
        F'.vertices = (insert u F.vertices).erase v ∧
        ∀ B ∈ F.components, B ≠ A → B ∈ F'.components := by
  have hbound := hF.owner_neighbor_bound F j u hu
  have hNcard := Finset.card_le_card hN
  have hconn : (F.ownerComponents j).card = 1 := by
    by_contra hn
    simp only [hn, false_and, ↓reduceIte, add_zero] at hbound
    omega
  obtain ⟨A, hsingle⟩ := Finset.card_eq_one.mp hconn
  have hAmem : A ∈ F.ownerComponents j := by rw [hsingle]; exact Finset.mem_singleton_self _
  obtain ⟨hA, howner⟩ := Finset.mem_filter.mp hAmem
  have hverts : F.ownerVertices j = A.tree.vertices := by
    simp only [ownerVertices, hsingle, Finset.singleton_biUnion]
  have hroots : A.roots = groups j := by
    apply Finset.Subset.antisymm
    · simpa only [howner] using A.roots_sub
    · intro r hr
      obtain ⟨B, hB, hBj, hrB⟩ := F.covers j r hr
      have hBm : B ∈ F.ownerComponents j := Finset.mem_filter.mpr ⟨hB, hBj⟩
      rw [hsingle] at hBm
      exact Finset.mem_singleton.mp hBm ▸ hrB
  have hN' : N ⊆ G.neighborFinset u ∩ A.tree.vertices := by rwa [← hverts]
  obtain ⟨v, hvN, hvR, T, hTv, hrestricted, F', hF', hc, hv, hkeep⟩ :=
    hF.eligible_component_exchange F A hA u hu N hN' (by rwa [hroots])
  have hrconn : ((eligibleGraph G u N).induce
      (((insert u (F.ownerVertices j)).erase v : Finset V) : Set V)).Connected := by
    rw [hverts, ← hTv]
    exact hrestricted
  exact ⟨A, hA, howner, hroots, hconn, v, hvN, hroots ▸ hvR, hrconn, F', hF', hc, hv, hkeep⟩

end PartialForest
namespace LRY.Configuration

variable (C : Configuration G groups)

/-- An arbitrary eligible owner exchange is a competitor for all three
further extremal choices and retains the ordered distinguished terminals. -/
theorem eligible_exchange (j : I) (u : V) (hu : u ∉ C.forest.vertices) (N : Finset V)
    (hN : N ⊆ G.neighborFinset u ∩ C.forest.ownerVertices j)
    (hmany : (groups j).card + 1 ≤ N.card) :
    ∃ D : Configuration G groups, ∃ v ∈ N,
      D.x = C.x ∧ D.y = C.y ∧ D.forest.vertices = (insert u C.forest.vertices).erase v := by
  obtain ⟨A, hA, howner, _, hconn, v, hvN, _, _, F', hF', _, hv, hkeep⟩ :=
    C.minimum.owner_eligible_exchange C.forest j u hu N hN hmany
  have hj : j ≠ C.left.owner := by
    intro h
    have hd := C.distinguished_owner_components
    rw [h] at hconn
    omega
  have hAL : C.left ≠ A := by
    intro h
    exact hj (howner.symm.trans (congrArg ForestPiece.owner h).symm)
  have hAR : C.right ≠ A := by
    intro h
    exact hj (howner.symm.trans ((congrArg ForestPiece.owner h).symm.trans C.same_owner.symm))
  let D : Configuration G groups :=
    { forest := F'
      minimum := hF'
      left := C.left
      right := C.right
      left_mem := hkeep C.left C.left_mem hAL
      right_mem := hkeep C.right C.right_mem hAR
      distinct := C.distinct
      same_owner := C.same_owner
      x := C.x
      y := C.y
      x_root := C.x_root
      y_root := C.y_root }
  exact ⟨D, v, hvN, rfl, rfl, hv⟩

end LRY.Configuration
end HadwigerConstant.Knitting
