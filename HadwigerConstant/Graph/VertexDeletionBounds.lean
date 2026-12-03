import HadwigerConstant.Graph.ClosedNeighbourhood
import HadwigerConstant.Districts.InducedCounts

/-!
# Edge and degree losses under vertex deletion

The two neighbourhood cases in Lemma8.8 delete arbitrary prescribed
sets. These inequalities count actual incident edges and neighbours,
and retain the original graph order in the edge-loss bound.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem rho_le_degree_sum (S : Finset V) : rho G S ≤ ∑ v ∈ S, G.degree v := by
  unfold rho incidentEdges
  simpa only [SimpleGraph.card_incidenceFinset_eq_degree] using
    Finset.card_biUnion_le (s := S) (t := fun v => G.incidenceFinset v)

theorem rho_le_card_mul_order (S : Finset V) :
    rho G S ≤ S.card * Fintype.card V := by
  calc
    rho G S ≤ ∑ v ∈ S, G.degree v := rho_le_degree_sum G S
    _ ≤ ∑ _v ∈ S, Fintype.card V := Finset.sum_le_sum (fun v _ => (G.degree_lt_card_verts v).le)
    _ = _ := by simp [Finset.sum_const]

/-- Deleting a vertex set removes at most its size times the original
order edges. The complementary graph is the actual induced graph. -/
theorem edgeCount_le_delete_add (S : Finset V) :
    edgeCount G ≤ edgeCount (G.induce ((Sᶜ : Finset V) : Set V)) + S.card * Fintype.card V := by
  have hpart := rho_add_induced_compl G S
  have hbound := rho_le_card_mul_order G S
  omega

/-- Every retained vertex loses at most one neighbour per deleted vertex. -/
theorem degree_le_delete_add (S : Finset V) (x : ((Sᶜ : Finset V) : Set V)) :
    G.degree x.val ≤ (G.induce ((Sᶜ : Finset V) : Set V)).degree x + S.card := by
  rw [degree_induce_finset]
  have hsub : G.neighborFinset x.val ⊆ (G.neighborFinset x.val ∩ Sᶜ) ∪ S := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Finset.mem_union_right _ hyS
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hy, Finset.mem_compl.mpr hyS⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using hc

end HadwigerConstant.Graph
