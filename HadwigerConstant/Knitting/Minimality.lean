import HadwigerConstant.Knitting.Definitions
import HadwigerConstant.Graph.Massed

/-!
# The three minimality criteria in the knitting proof

Section4 first minimises graph order, then the number of incident non-root
edges, then maximises the number of root edges. The last criterion is bounded
by the complete-graph edge count at the already fixed order. The selection
lemma below applies to a collection of graphs of arbitrary finite vertex types.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u v

/-- Natural well ordering, followed by a bounded maximum, justifies the exact
three successive choices of a minimal massed counterexample in Section4. -/
theorem exists_three_stage_minimal {A : Sort u} (P : A → Prop)
    (first second third : A → ℕ) (bound : ℕ → ℕ)
    (hex : ∃ a, P a) (hbound : ∀ a, P a → third a ≤ bound (first a)) :
    ∃ a, P a ∧
      (∀ b, P b → first a ≤ first b) ∧
      (∀ b, P b → first b = first a → second a ≤ second b) ∧
      (∀ b, P b → first b = first a → second b = second a → third b ≤ third a) := by
  have hfirst : ∃ n, ∃ a, P a ∧ first a = n := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨first a, a, ha, rfl⟩
  let n := Nat.find hfirst
  have hsecond : ∃ r, ∃ a, P a ∧ first a = n ∧ second a = r := by
    obtain ⟨a, ha, hfa⟩ := Nat.find_spec hfirst
    exact ⟨second a, a, ha, hfa, rfl⟩
  let r := Nat.find hsecond
  obtain ⟨a₀, ha₀, hfa₀, hsa₀⟩ := Nat.find_spec hsecond
  let Q (k : ℕ) : Prop := ∃ a, P a ∧ first a = n ∧ second a = r ∧ third a = k
  have hbase : Q (third a₀) := ⟨a₀, ha₀, hfa₀, hsa₀, rfl⟩
  have hbasebound : third a₀ ≤ bound n := by simpa only [hfa₀] using hbound a₀ ha₀
  obtain ⟨a, ha, hfa, hsa, hta⟩ := Nat.findGreatest_spec hbasebound hbase
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · intro b hb
    rw [hfa]
    exact Nat.find_min' hfirst ⟨b, hb, rfl⟩
  · intro b hb hfb
    rw [hsa]
    exact Nat.find_min' hsecond ⟨b, hb, hfb.trans hfa, rfl⟩
  · intro b hb hfb hsb
    rw [hta]
    have hbbound : third b ≤ bound n := by
      rw [← hfa, ← hfb]
      exact hbound b hb
    exact Nat.le_findGreatest hbbound ⟨b, hb, hfb.trans hfa, hsb.trans hsa, rfl⟩

/-- A bundle only for selecting finite graphs of different vertex types.
The graph itself and every mathematical property still use mathlib SimpleGraph. -/
structure FiniteRootedGraph where
  Vertex : Type u
  vertexFintype : Fintype Vertex
  vertexDecidableEq : DecidableEq Vertex
  graph : SimpleGraph Vertex
  roots : Finset Vertex

attribute [instance] FiniteRootedGraph.vertexFintype FiniteRootedGraph.vertexDecidableEq

namespace FiniteRootedGraph

def order (C : FiniteRootedGraph.{u}) : ℕ := Fintype.card C.Vertex
noncomputable def nonrootEdges (C : FiniteRootedGraph.{u}) : ℕ := rho C.graph C.rootsᶜ
noncomputable def rootEdges (C : FiniteRootedGraph.{u}) : ℕ :=
  edgeCount (C.graph.induce (C.roots : Set C.Vertex))

/-- The root-edge maximisation has a uniform bound at fixed graph order. -/
lemma rootEdges_le_choose (C : FiniteRootedGraph.{u}) : C.rootEdges ≤ C.order.choose 2 := by
  have hsub : C.rootEdges ≤ edgeCount C.graph := by
    rw [rootEdges, ← insideEdges_card C.graph C.roots]
    exact Finset.card_le_card (insideEdges_subset C.graph C.roots)
  exact hsub.trans C.graph.card_edgeFinset_le_card_choose_two

/-- The exact minimal-counterexample selection in Section4, for any nonempty
class of finite rooted graphs. No counterexample is asserted to exist. -/
theorem exists_minimal (P : FiniteRootedGraph.{u} → Prop) (hex : ∃ C, P C) :
    ∃ C, P C ∧
      (∀ D, P D → C.order ≤ D.order) ∧
      (∀ D, P D → D.order = C.order → C.nonrootEdges ≤ D.nonrootEdges) ∧
      (∀ D, P D → D.order = C.order → D.nonrootEdges = C.nonrootEdges →
        D.rootEdges ≤ C.rootEdges) :=
  exists_three_stage_minimal P order nonrootEdges rootEdges (fun n => n.choose 2) hex
    (fun C _ => C.rootEdges_le_choose)

end FiniteRootedGraph
end HadwigerConstant.Knitting
