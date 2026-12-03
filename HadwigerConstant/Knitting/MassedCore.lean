import HadwigerConstant.Knitting.DenseNeighbourhood
import HadwigerConstant.Knitting.NonrootNeighbours
import HadwigerConstant.Knitting.EdgeDeletionSaturation
import HadwigerConstant.Knitting.UniversalRestriction

/-!
# Assembling the minimal massed-pair contradiction

All structural steps before the partial-forest argument in Section4
are now proved. This file assembles them on the actual selected minimum.
The dense-universal implication remains an explicit input until its
forest proof and the Liu–Rolek–Yu input have been checked.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The full minimal-counterexample contradiction conditional only on
Section4's explicitly named dense-neighbourhood implication. This does
not claim that the pending dense implication has been proved. -/
theorem massed_good_of_dense_universal {m a s : ℕ}
    (hdense : DenseUniversalStatement.{u} m a s) (hs : 1 ≤ s)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (roots : Finset V) (hsize : roots.card ≤ m)
    (hmass : Massed G roots (massCoefficient m a s : ℝ)) :
    Good G roots a s := by
  by_contra hbad
  let C₀ : FiniteRootedGraph.{u} :=
    { Vertex := V
      vertexFintype := inferInstance
      vertexDecidableEq := inferInstance
      graph := G
      roots := roots }
  have hC₀ : MassedCounterexample m a s C₀ := ⟨hsize, hmass, hbad⟩
  obtain ⟨C, hC, hmin, hminEdges, hmax⟩ :=
    exists_minimal_massed_counterexample m a s ⟨C₀, hC₀⟩
  obtain ⟨P, hP, hPbad⟩ := hC.exists_failed_partition
  have hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y :=
    fun p q hpq x hx y hy => cross_part_edges_of_maximal_roots C hC hmax P hP hPbad p q hpq hx hy
  obtain ⟨u, v, hu, hv, huv⟩ := exists_nonroot_edge C hC hmin hs P hP hcross
  have hsaturated := nonroot_incident_saturation C hC hmin hminEdges hs P hP hcross huv hu hv
  obtain ⟨v, _, horder, hdegree⟩ :=
    dense_neighbourhood_of_saturated_mass C hC hmin hs P hP hcross hsaturated
  obtain ⟨K, hK⟩ := hdense (closedNeighbourhood C.graph v : Set C.Vertex)
    (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex)) horder hdegree
  have hKoriginal : Universal (C.graph.induce (Subtype.val '' K)) m a s :=
    hK.map_iso (flattenInducedIso (G := C.graph)
      (closedNeighbourhood C.graph v : Set C.Vertex) K)
  exact no_universal_piece_of_no_rigid_separation hs C.roots hC.1 hC.2.2
    (no_small_rigid_separation C hC hmin hs) (Subtype.val '' K) hKoriginal.change_fintype

/-- The final connectivity and degree paragraph of4.1, with its remaining
forest implication still exposed rather than asserted as a theorem. -/
theorem universal_of_dense_universal {m a s : ℕ}
    (hdense : DenseUniversalStatement.{u} m a s) (hm : 1 ≤ m) (hs : 1 ≤ s)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : VertexConnected G m)
    (hdegree : ∀ v, 6 * m + 4 * a + 6 * s + 20 ≤ G.degree v) :
    Universal G m a s := by
  apply universal_of_massed_good hm hs hG hdegree
  intro roots hsize hmass
  exact massed_good_of_dense_universal hdense hs G roots hsize hmass

end HadwigerConstant.Knitting
