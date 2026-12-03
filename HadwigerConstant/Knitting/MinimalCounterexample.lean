import HadwigerConstant.Knitting.MassAssembly
import HadwigerConstant.Knitting.RootCompletion

/-!
# The minimal massed counterexample and its root edges

These are the first structural claims in Section4. Counterexamples are
hypothetical. If any exists, the exact three-stage minimum can be chosen,
and maximality of root edges forces every cross-part root edge of its
fixed failed partition to be present.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The hypothetical bad massed pairs selected in Section4. -/
def MassedCounterexample (m a s : ℕ) (C : FiniteRootedGraph.{u}) : Prop :=
  C.roots.card ≤ m ∧ Massed C.graph C.roots (massCoefficient m a s : ℝ) ∧
    ¬ Good C.graph C.roots a s

/-- The fixed admissible partition that is not realised in a counterexample. -/
lemma MassedCounterexample.exists_failed_partition {m a s : ℕ} {C : FiniteRootedGraph.{u}}
    (h : MassedCounterexample m a s C) :
    ∃ P : Finpartition C.roots, Admissible P a s ∧ ¬ Realises C.graph P := by
  have hbad := h.2.2
  unfold Good at hbad
  push Not at hbad
  exact hbad

lemma MassedCounterexample.roots_nonempty {m a s : ℕ} {C : FiniteRootedGraph.{u}}
    (h : MassedCounterexample m a s C) : C.roots.Nonempty := by
  by_contra hnone
  have heq : C.roots = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnone
  have hgood := good_empty C.graph a s
  rw [← heq] at hgood
  exact h.2.2 hgood

lemma MassedCounterexample.nonroots_nonempty {m a s : ℕ} {C : FiniteRootedGraph.{u}}
    (h : MassedCounterexample m a s C) : C.rootsᶜ.Nonempty := h.2.1.nonroots_nonempty C.graph

/-- Selection is conditional on the existence of a counterexample, exactly
as in the proof by contradiction in Section4. -/
theorem exists_minimal_massed_counterexample (m a s : ℕ)
    (hex : ∃ C : FiniteRootedGraph.{u}, MassedCounterexample m a s C) :
    ∃ C : FiniteRootedGraph.{u}, MassedCounterexample m a s C ∧
      (∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order) ∧
      (∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → D.order = C.order →
        C.nonrootEdges ≤ D.nonrootEdges) ∧
      (∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → D.order = C.order →
        D.nonrootEdges = C.nonrootEdges → D.rootEdges ≤ C.rootEdges) :=
  FiniteRootedGraph.exists_minimal (MassedCounterexample m a s) hex

/-- Maximality of the root-edge count gives all cross-part edges in the
fixed failed partition, the first graph-structure claim in Section4. -/
theorem cross_part_edges_of_maximal_roots {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmax : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → D.order = C.order →
      D.nonrootEdges = C.nonrootEdges → D.rootEdges ≤ C.rootEdges)
    (P : Finpartition C.roots) (hP : Admissible P a s) (hbad : ¬ Realises C.graph P)
    (p q : P.parts) (hpq : p ≠ q) {v w : C.Vertex} (hv : v ∈ p.val) (hw : w ∈ q.val) :
    C.graph.Adj v w := by
  by_contra hvw
  let D : FiniteRootedGraph.{u} := { C with graph := crossPartCompletion C.graph P }
  have hD : MassedCounterexample m a s D := by
    refine ⟨hC.1, massed_crossPartCompletion P hC.2.1, ?_⟩
    intro hgood
    exact not_realises_crossPartCompletion P hbad (hgood P hP)
  have hrho : D.nonrootEdges = C.nonrootEdges := (rho_crossPartCompletion P).symm
  have hbound := hmax D hD rfl hrho
  have hstrict : C.rootEdges < D.rootEdges := root_edge_count_lt_completion P p q hpq hv hw hvw
  exact not_lt_of_ge hbound hstrict

end HadwigerConstant.Knitting
