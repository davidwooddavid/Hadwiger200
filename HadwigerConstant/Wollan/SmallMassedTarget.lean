import HadwigerConstant.Wollan.NeighbourhoodCaseOne
import HadwigerConstant.Wollan.NeighbourhoodCaseTwo
import HadwigerConstant.Wollan.SmallRoots
import HadwigerConstant.Wollan.SelectCounterexample
import HadwigerConstant.Graph.TargetUniversalIso
import HadwigerConstant.Graph.InducedFlatten

/-!
# The complete current neighbourhood proof of Lemma8.8

An actual minimal failed massed pair has at least three roots. Wollan's
structural theorem supplies a non-root of degree at most twice the mass.
The highly connected and separated neighbourhood cases each construct
an actual universal subgraph, contradicting the same structural theorem.
The exact extremal theorem remains an explicit input in this assembly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting Arithmetic.RootedTargetParameters
open scoped Classical
universe u

set_option maxHeartbeats 800000 in
theorem small_massed_target (hWood : WoodExtremalStatement.{u})
    (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t) := by
  by_contra hbad
  let F := cliqueMatchingTarget (smallCliqueSize t) t
  let mass := (52 / 5 : ℝ) * t
  have hbad' : ¬ MassedRootedTargetStatement.{u} F
      (Fintype.card (CliqueMatchingLabels (smallCliqueSize t) t)) mass := by
    simpa only [cliqueMatchingLabels_card] using hbad
  obtain ⟨C, hC⟩ := exists_minimal_of_failure F mass hbad'
  have hthree : 3 ≤ C.roots.card := hC.1.roots_three_le
  have hmass : (Fintype.card (CliqueMatchingLabels (smallCliqueSize t) t) : ℝ) ≤ mass := by
    rw [cliqueMatchingLabels_card]
    exact (target_case_margins t hlarge).2.2.2.1
  obtain ⟨_, _, hlow, _⟩ := minimal_structure C hC hmass
  obtain ⟨v, hv, hdegree⟩ := hlow hthree
  have hNo (K : Set C.Vertex) : ¬ TargetUniversal (C.graph.induce K) F :=
    no_universal_piece_of_no_rigid_separation C.roots hC.1.1 hC.1.2.2
      (no_small_rigid_separation C hC) K
  by_cases hconn : VertexConnected
      (C.graph.induce (closedNeighbourhood C.graph v : Set C.Vertex))
      (⌊(201 / 100 : ℝ) * t⌋₊ + 1)
  · apply hNo (closedNeighbourhood C.graph v : Set C.Vertex)
    exact TargetUniversal.change_fintype (neighbourhood_case_one hWood t hlarge C hC v hv hdegree hconn)
  · obtain ⟨J, hJ⟩ := neighbourhood_case_two hWood t hlarge C hC v hv hdegree hconn
    have hUniversal := hJ.iso (flattenIso C.graph (closedNeighbourhood C.graph v) J)
    exact hNo (flatSet (closedNeighbourhood C.graph v) J : Set C.Vertex)
      (TargetUniversal.change_fintype hUniversal)

end HadwigerConstant.Wollan
