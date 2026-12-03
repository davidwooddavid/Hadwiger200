import HadwigerConstant.Knitting.MinimalCounterexample
import HadwigerConstant.Graph.FirstMassTransfer

/-!
# Applying the minimal massed counterexample choice

Section4 invokes minimality for induced far-side graphs and contracted or
edge-deleted graphs. These interfaces package exactly the earlier order
and incident-count comparisons, keeping their goodness conclusion explicit.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

namespace FiniteRootedGraph

/-- An actual induced graph with roots expressed on its subtype vertices. -/
noncomputable def induced (C : FiniteRootedGraph.{u}) (A roots : Finset C.Vertex) :
    FiniteRootedGraph.{u} where
  Vertex := (A : Set C.Vertex)
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := C.graph.induce (A : Set C.Vertex)
  roots := roots.subtype (fun v => v ∈ (A : Set C.Vertex))

@[simp] lemma induced_order (C : FiniteRootedGraph.{u}) (A roots : Finset C.Vertex) :
    (C.induced A roots).order = A.card := by
  simp [induced, order]

lemma induced_roots_card (C : FiniteRootedGraph.{u}) (A roots : Finset C.Vertex)
    (hroots : roots ⊆ A) : (C.induced A roots).roots.card = roots.card := by
  change (roots.subtype (fun v => v ∈ (A : Set C.Vertex))).card = roots.card
  rw [Finset.card_subtype]
  apply congrArg Finset.card
  exact Finset.filter_eq_self.mpr (fun _ h => hroots h)

end FiniteRootedGraph

/-- Any strictly smaller massed rooted graph of the allowed root size is
good. This conclusion does not assume the sought massed-pair theorem. -/
theorem good_of_smaller_massed {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ m)
    (hsmall : D.order < C.order)
    (hmass : Massed D.graph D.roots (massCoefficient m a s : ℝ)) :
    Good D.graph D.roots a s := by
  by_contra hbad
  have hD : MassedCounterexample m a s D := ⟨hsize, hmass, hbad⟩
  exact not_lt_of_ge (hmin D hD) hsmall

/-- At equal order, a smaller incident non-root count gives the same
minimality contradiction used for the non-root edge deletion. -/
theorem good_of_fewer_nonroot_edges {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → D.order = C.order →
      C.nonrootEdges ≤ D.nonrootEdges)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ m)
    (hsame : D.order = C.order) (hfewer : D.nonrootEdges < C.nonrootEdges)
    (hmass : Massed D.graph D.roots (massCoefficient m a s : ℝ)) :
    Good D.graph D.roots a s := by
  by_contra hbad
  have hD : MassedCounterexample m a s D := ⟨hsize, hmass, hbad⟩
  exact not_lt_of_ge (hmin D hD hsame) hfewer

/-- A smaller bad pair satisfying the first mass condition must have a
strict second-condition violation. The paper applies this to completed
near-side graphs and to contractions. -/
theorem violation_of_smaller_bad_pair {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ m) (hsmall : D.order < C.order)
    (hbad : ¬ Good D.graph D.roots a s)
    (hfirst : (massCoefficient m a s : ℝ) * D.rootsᶜ.card < (rho D.graph D.rootsᶜ : ℝ)) :
    ∃ T : Separation D.graph, ViolatesMass D.graph D.roots (massCoefficient m a s : ℝ) T := by
  apply exists_violation_of_not_massed D.roots (massCoefficient m a s : ℝ) hfirst
  intro hmass
  exact hbad (good_of_smaller_massed C hmin D hsize hsmall hmass)

/-- The smallest violating far side is good by graph-order minimality.
This is the repeated extraction step in the rigid-separation and contraction
arguments, with every induced root and order comparison explicit. -/
theorem good_far_side_of_minimal_violation {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (D : FiniteRootedGraph.{u}) (hsize : D.roots.card ≤ m) (horder : D.order ≤ C.order)
    (T : Separation D.graph)
    (hT : ViolatesMass D.graph D.roots (massCoefficient m a s : ℝ) T)
    (hTmin : ∀ U : Separation D.graph,
      ViolatesMass D.graph D.roots (massCoefficient m a s : ℝ) U → T.right.card ≤ U.right.card) :
    Good (D.graph.induce (T.right : Set D.Vertex))
      (T.separator.subtype (fun v => v ∈ (T.right : Set D.Vertex))) a s := by
  let E := D.induced T.right T.separator
  have hEsize : E.roots.card ≤ m := by
    change (T.separator.subtype (fun v => v ∈ (T.right : Set D.Vertex))).card ≤ m
    rw [T.boundary_subtype_card]
    exact hT.2.2.1.le.trans hsize
  have hEsmall : E.order < C.order := by
    rw [FiniteRootedGraph.induced_order]
    exact (T.right_card_lt hT.1).trans_le horder
  exact good_of_smaller_massed C hmin E hEsize hEsmall
    (massed_of_minimal_violation D.roots (massCoefficient m a s : ℝ) T hT hTmin)

end HadwigerConstant.Knitting
