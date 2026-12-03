import HadwigerConstant.Knitting.NoIsolated
import HadwigerConstant.Knitting.ContractionMass
import HadwigerConstant.Knitting.RootCrossing
import HadwigerConstant.Graph.LowNonrootDegree
import HadwigerConstant.Graph.ClosedNeighbourhood

/-!
# Actual non-root neighbours and the dense neighbourhood

Section4 first extends the edge-local degree bound to all non-roots.
The common-neighbour estimate then produces a non-root edge. Once the
separate edge-deletion argument gives exact incident mass, the paper's
averaging argument produces the actual dense closed neighbourhood.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The absence of isolated non-roots extends the contraction bound to
all non-roots, including those whose first chosen neighbour is a root. -/
theorem nonroot_degree_lower {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y)
    (v : C.Vertex) (hv : v ∉ C.roots) :
    massCoefficient m a s + 1 ≤ C.graph.degree v := by
  obtain ⟨u, huv⟩ := nonroot_has_neighbour C hC hmin hs v hv
  exact (common_neighbours_minimal_counterexample C hC hmin hs P hP hcross huv.symm hv).1

/-- If a chosen neighbour is a root, its many common neighbours include
one outside the root set. Thus every non-root has a non-root neighbour. -/
theorem nonroot_has_nonroot_neighbour {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y)
    (v : C.Vertex) (hv : v ∉ C.roots) :
    ∃ w, w ∉ C.roots ∧ C.graph.Adj v w := by
  obtain ⟨u, hvu⟩ := nonroot_has_neighbour C hC hmin hs v hv
  by_cases hu : u ∈ C.roots
  · have hcommon := (common_neighbours_minimal_counterexample C hC hmin hs P hP hcross
      hvu.symm hv).2.2 hu
    by_contra hn
    push Not at hn
    have hsub : commonNeighbours C.graph u v ⊆ C.roots := by
      intro w hw
      by_contra hwR
      exact hn w hwR ((mem_commonNeighbours C.graph u v w).mp hw).2
    have hc := Finset.card_le_card hsub
    have hsize := hC.1
    unfold massCoefficient at hcommon
    omega
  · exact ⟨u, hu, hvu⟩

/-- The strict first mass condition supplies a non-root, so the preceding
vertexwise statement gives the actual edge deleted in Section4. -/
theorem exists_nonroot_edge {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y) :
    ∃ u v, u ∉ C.roots ∧ v ∉ C.roots ∧ C.graph.Adj u v := by
  obtain ⟨v, hv⟩ := hC.nonroots_nonempty
  obtain ⟨w, hw, hvw⟩ := nonroot_has_nonroot_neighbour C hC hmin hs P hP hcross v
    (Finset.mem_compl.mp hv)
  exact ⟨v, w, Finset.mem_compl.mp hv, hw, hvw⟩

/-- After the separately proved edge-deletion saturation identity, all
structural inputs to the paper's dense-neighbourhood display are discharged.
The induced graph retains the actual original vertex names. -/
theorem dense_neighbourhood_of_saturated_mass {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y)
    (hrho : rho C.graph C.rootsᶜ = massCoefficient m a s * C.rootsᶜ.card + 1) :
    ∃ v, v ∉ C.roots ∧
      Fintype.card (closedNeighbourhood C.graph v : Set C.Vertex) ≤ 2 * massCoefficient m a s + 1 ∧
      massCoefficient m a s - s + 1 ≤
        (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)).minDegree := by
  have hsize : C.roots.card ≤ massCoefficient m a s := by
    have h := hC.1
    unfold massCoefficient
    omega
  have hnonroots := nonroots_card_ge_two C.graph C.roots (massCoefficient m a s) hsize hC.2.1.1
  have hcut := cut_edges_pos_of_no_rigid hC.roots_nonempty hC.nonroots_nonempty
    (no_small_rigid_separation C hC hmin hs)
  obtain ⟨v, hv, hupper⟩ := exists_low_degree_nonroot C.graph C.roots
    (massCoefficient m a s) hnonroots hrho hcut
  have hvR : v ∉ C.roots := Finset.mem_compl.mp hv
  refine ⟨v, hvR, ?_⟩
  apply dense_closedNeighbourhood C.graph v (massCoefficient m a s) s
    (nonroot_degree_lower C hC hmin hs P hP hcross v hvR) hupper
  intro u hvu
  have hc := (common_neighbours_minimal_counterexample C hC hmin hs P hP hcross hvu.symm hvR).2
  by_cases hu : u ∈ C.roots
  · exact hc.2 hu
  · exact (Nat.sub_le _ _).trans (hc.1 hu)

end HadwigerConstant.Knitting
