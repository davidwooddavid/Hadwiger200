import HadwigerConstant.Graph.MinorModel
import HadwigerConstant.Graph.Density

/-!
# Degree control at singleton branches of an actual minor model

Distinct neighbour branches of a singleton branch contain distinct
original neighbours of its vertex. This elementary injection proves
that any vertex still original in a contraction process has degree no
larger than its original degree.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

namespace MinorModel
variable (M : MinorModel G H)

lemma exists_neighbor_in_branch {i j : W} {v : V} (hbranch : M.branch i = {v}) (hij : H.Adj i j) :
    ∃ w ∈ M.branch j, G.Adj v w := by
  obtain ⟨a, ha, b, hb, hab⟩ := M.adjacent i j hij
  rw [hbranch] at ha
  have hav := Set.mem_singleton_iff.mp ha
  exact ⟨b, hb, hav ▸ hab⟩

noncomputable def singletonNeighborLift {i : W} {v : V} (hbranch : M.branch i = {v})
    (j : H.neighborSet i) : G.neighborSet v :=
  ⟨(M.exists_neighbor_in_branch hbranch j.property).choose,
    (M.exists_neighbor_in_branch hbranch j.property).choose_spec.2⟩

lemma singletonNeighborLift_injective {i : W} {v : V} (hbranch : M.branch i = {v}) :
    Function.Injective (M.singletonNeighborLift hbranch) := by
  intro j k hjk
  apply Subtype.ext
  by_contra hne
  have hdisj := M.disjoint hne
  have hjmem := (M.exists_neighbor_in_branch hbranch j.property).choose_spec.1
  have hkmem := (M.exists_neighbor_in_branch hbranch k.property).choose_spec.1
  have hval := congrArg Subtype.val hjk
  change (M.exists_neighbor_in_branch hbranch j.property).choose =
    (M.exists_neighbor_in_branch hbranch k.property).choose at hval
  exact Set.disjoint_left.mp hdisj hjmem (hval.symm ▸ hkmem)

/-- Every singleton original branch has degree at most its old graph degree. -/
theorem degree_le_of_singleton_branch [Fintype V] [Fintype W]
    {i : W} {v : V} (hbranch : M.branch i = {v}) : H.degree i ≤ G.degree v := by
  have hc := Fintype.card_le_of_injective (M.singletonNeighborLift hbranch)
    (M.singletonNeighborLift_injective hbranch)
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using hc

end MinorModel
end HadwigerConstant.Graph
