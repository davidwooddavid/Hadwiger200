import HadwigerConstant.ReedSeymour.Touching
import HadwigerConstant.ReedSeymour.PatternRefinements

/-!
# The initial connected-component decomposition

The source observes before(1.5) that connected components form a chordal
decomposition. The literal component partition here has an edgeless
touching pattern, with an explicit elimination proof.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def componentPartition : VertexPartition V :=
  Finpartition.ofSetoid G.reachableSetoid

theorem componentPartition_part (v : V) :
    ((componentPartition G).part v : Set V) = (G.connectedComponentMk v).supp := by
  ext w
  simp only [Finset.mem_coe, componentPartition, Finpartition.mem_part_ofSetoid_iff_rel,
    SimpleGraph.reachableSetoid, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq]
  exact SimpleGraph.reachable_comm

theorem componentPartition_connected : ConnectedParts G (componentPartition G) := by
  intro i
  obtain ⟨v, hv⟩ := (componentPartition G).nonempty_of_mem_parts i.property
  have hp := (componentPartition G).part_eq_of_mem i.property hv
  have hc := (G.connectedComponentMk v).connected_toSimpleGraph
  change (G.induce (i.val : Set V)).Connected
  rw [← hp, componentPartition_part G v]
  exact hc

theorem component_touching_eq_bot : touchingGraph (G := G) (componentPartition G) = ⊥ := by
  ext i j
  simp only [SimpleGraph.bot_adj, iff_false]
  intro hij
  obtain ⟨hne, x, hx, y, hy, hxy⟩ := hij
  have hp := (componentPartition G).part_eq_of_mem i.property hx
  have hymem : y ∈ i.val := by
    rw [← hp]
    exact (Finpartition.mem_part_ofSetoid_iff_rel).mpr hxy.reachable
  exact hne (Subtype.ext ((componentPartition G).eq_of_mem_parts i.property j.property hymem hy))

theorem componentPartition_elimination :
    HasSimplicialElimination (touchingGraph (G := G) (componentPartition G)) := by
  rw [component_touching_eq_bot]
  exact elimination_bot

end HadwigerConstant.ReedSeymour
