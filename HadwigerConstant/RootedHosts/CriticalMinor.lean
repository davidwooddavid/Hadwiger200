import HadwigerConstant.RootedHosts.ProtectedDefinitions
import HadwigerConstant.Graph.OrdinaryDeletion
import HadwigerConstant.Graph.EdgeContraction

/-!
# Choosing the actual chromatic minor in the ordinary-rooted-host proof

The graph is selected by minimum order and then minimum edge count among
actual minors with chromatic number at least the prescribed threshold.
Deleting one vertex proves exact chromatic equality. The resulting
minimality condition explicitly quantifies over every actual minor.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

structure FiniteMinor (G : SimpleGraph V) where
  Vertex : Type u
  fintype : Fintype Vertex
  decEq : DecidableEq Vertex
  graph : SimpleGraph Vertex
  model : MinorModel G graph
attribute [instance] FiniteMinor.fintype FiniteMinor.decEq
namespace FiniteMinor

def order (Q : FiniteMinor G) : ℕ := Fintype.card Q.Vertex
noncomputable def edges (Q : FiniteMinor G) : ℕ := edgeCount Q.graph
noncomputable def chromatic (Q : FiniteMinor G) : ℕ := chromaticNumberNat Q.graph

noncomputable def self (G : SimpleGraph V) : FiniteMinor G :=
  { Vertex := V
    fintype := inferInstance
    decEq := Classical.decEq _
    graph := G
    model := MinorModel.ofInjectiveHom { toFun := id, map_rel' := fun h => h } Function.injective_id }

end FiniteMinor

/-- Minimality among finite minors, with properness measured by the two
strictly decreasing simple-graph size statistics. -/
def MinorMinimalChromatic {W : Type u} [Fintype W] (Q : SimpleGraph W) (R : ℕ) : Prop :=
  chromaticNumberNat Q = R ∧ ∀ H : FiniteMinor Q,
    (H.order < Fintype.card W ∨ (H.order = Fintype.card W ∧ H.edges < edgeCount Q)) → H.chromatic < R

/-- The actual minimising minor used in paper10.2, before the cited
contraction-critical connectivity theorem is invoked. -/
theorem exists_chromatic_minimal_minor (G : SimpleGraph V) (R : ℕ)
    (hR : R ≤ chromaticNumberNat G) :
    ∃ Q : FiniteMinor G, MinorMinimalChromatic Q.graph R := by
  obtain ⟨Q, hQ, hMin, hEdges, _hThird⟩ := Knitting.exists_three_stage_minimal
    (fun Q : FiniteMinor G => R ≤ Q.chromatic) FiniteMinor.order FiniteMinor.edges
    (fun _ => 0) (fun _ => 0) ⟨FiniteMinor.self G, hR⟩ (by intro _ _; rfl)
  have hEq : Q.chromatic = R := by
    by_contra hn
    have hGreater : R < Q.chromatic := lt_of_le_of_ne hQ (Ne.symm hn)
    have hNonempty : Nonempty Q.Vertex := by
      by_contra he
      haveI : IsEmpty Q.Vertex := not_nonempty_iff.mp he
      have hZero : Q.chromatic = 0 := chromaticNumberNat_zero_iff.mpr inferInstance
      omega
    obtain ⟨v⟩ := hNonempty
    let A : Set Q.Vertex := {x | x ≠ v}
    let H : FiniteMinor G :=
      { Vertex := A
        fintype := inferInstance
        decEq := inferInstance
        graph := Q.graph.induce A
        model := Q.model.comp (inducedMinorModel Q.graph A) }
    have hDelete : Q.chromatic ≤ H.chromatic + 1 := by
      have h := chromaticNumberNat_le_delete_add_card Q.graph ({v} : Set Q.Vertex)
      have hSet : ({v} : Set Q.Vertex)ᶜ = A := by ext x; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, A, Set.mem_setOf_eq]
      rw [hSet] at h
      simpa only [Fintype.card_unique, FiniteMinor.chromatic, H] using h
    have hRH : R ≤ H.chromatic := by omega
    have hOrder : H.order < Q.order := by
      have h := contractEdge_order (V := Q.Vertex) v
      change Fintype.card {x : Q.Vertex // x ≠ v} < Fintype.card Q.Vertex
      omega
    exact not_lt_of_ge (hMin H hRH) hOrder
  refine ⟨Q, hEq, ?_⟩
  intro H hSmall
  by_contra hn
  have hHR : R ≤ H.chromatic := Nat.le_of_not_gt hn
  let L : FiniteMinor G :=
    { Vertex := H.Vertex
      fintype := inferInstance
      decEq := inferInstance
      graph := H.graph
      model := Q.model.comp H.model }
  have hL : R ≤ L.chromatic := hHR
  rcases hSmall with hOrder | ⟨hOrder, hEdge⟩
  · exact not_lt_of_ge (hMin L hL) hOrder
  · exact not_lt_of_ge (hEdges L hL hOrder) hEdge

/-- The manuscript definition of contraction-criticality. A proper
minor is represented by an actual model and is not isomorphic to Q. -/
def ContractionCritical {W : Type u} [Fintype W] (Q : SimpleGraph W) (R : ℕ) : Prop :=
  chromaticNumberNat Q = R ∧ ∀ H : FiniteMinor Q,
    ¬ Nonempty (H.graph ≃g Q) → H.graph.Colorable (R-1)

/-- The exact cited theorem pre:critical. This named proposition remains
an external input until proved. The division is ceil(2R/27). -/
def CriticalConnectivityStatement : Prop :=
  ∀ (W : Type u) [Fintype W] [DecidableEq W] (Q : SimpleGraph W) (R : ℕ),
    2 ≤ R → ContractionCritical Q R → VertexConnected Q ((2*R+26)/27)

assert_no_sorry exists_chromatic_minimal_minor
#print axioms exists_chromatic_minimal_minor
end HadwigerConstant.RootedHosts
