import HadwigerConstant.Knitting.LRY
import HadwigerConstant.Knitting.DenseUniversalForest
import HadwigerConstant.Knitting.MassedCore

/-!
# Bounded-part knitting from connectivity and minimum degree

This completes Theorem4.1. The exact Liu--Rolek--Yu theorem discharges
the forest argument's sole external premise. The proved minimal massed
counterexample contradiction and its final connectivity paragraph then
supply every prescribed admissible terminal partition.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The proved exact LRY theorem supplies the named input of the dense
forest argument. This is now a theorem rather than an assumption. -/
theorem lry_degree_input (m : ℕ) (hm : 5 ≤ m) : DenseForest.LRYDegreeInput.{u} m := by
  intro V instV instDec G hn hdegree
  exact LRY.minimum_degree_knitted G m hm hn hdegree

/-- Section4's complete dense-graph implication, with no unproved input. -/
theorem dense_universal (m a s : ℕ) (hm : 5 ≤ m) (hs : 1 ≤ s) :
    DenseUniversalStatement.{u} m a s :=
  DenseForest.dense_universal_of_lry m a s hs (lry_degree_input m hm)

/-- Every massed pair in the domain of4.1 is good, including the complete
minimal-counterexample and partial-forest proof. -/
theorem massed_good {m a s : ℕ} (hm : 5 ≤ m) (hs : 1 ≤ s)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (roots : Finset V) (hsize : roots.card ≤ m)
    (hmass : Massed G roots (massCoefficient m a s : ℝ)) : Good G roots a s :=
  massed_good_of_dense_universal (dense_universal m a s hm hs) hs G roots hsize hmass

/-- Paper4.1: m-connectivity and the exact stated minimum degree give
all bounded-part terminal realisations. -/
theorem partition_knitting {m a s : ℕ} (hm : 5 ≤ m) (_ha : 1 ≤ a) (hs : 2 ≤ s)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : VertexConnected G m) (hdegree : 6 * m + 4 * a + 6 * s + 20 ≤ G.minDegree) :
    Universal G m a s := by
  have hs1 : 1 ≤ s := by omega
  apply universal_of_dense_universal (dense_universal m a s hm hs1) (by omega) hs1 G hG
  intro v
  exact hdegree.trans (G.minDegree_le_degree v)

end HadwigerConstant.Knitting
