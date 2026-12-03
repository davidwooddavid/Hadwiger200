import HadwigerConstant.RootedHosts.ProtectedRootHypotheses

/-! # The literal order-then-edge minimal counterexample in10.1 -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u

structure ProtectedInstance (k ell : ℕ) where
  Vertex : Type u
  fintype : Fintype Vertex
  decEq : DecidableEq Vertex
  graph : SimpleGraph Vertex
  roots : Fin k → Vertex
  roots_injective : Function.Injective roots
  inputs : InputFamily graph roots ell

attribute [instance] ProtectedInstance.fintype ProtectedInstance.decEq

namespace ProtectedInstance
variable {k ell Δ : ℕ}

def order (C : ProtectedInstance.{u} k ell) : ℕ := Fintype.card C.Vertex
noncomputable def edges (C : ProtectedInstance.{u} k ell) : ℕ := edgeCount C.graph

def Counterexample (Δ : ℕ) (C : ProtectedInstance.{u} k ell) : Prop :=
  C.inputs.Hypotheses Δ ∧ ¬ Nonempty (ProtectedOutput (G := C.graph) C.roots C.inputs.set Δ (ell - 3 * k / 2))

theorem exists_minimal (hex : ∃ C : ProtectedInstance.{u} k ell, Counterexample Δ C) :
    ∃ C : ProtectedInstance.{u} k ell, Counterexample Δ C ∧
      (∀ D : ProtectedInstance.{u} k ell, Counterexample Δ D → C.order ≤ D.order) ∧
      ∀ D : ProtectedInstance.{u} k ell, Counterexample Δ D → D.order = C.order → C.edges ≤ D.edges := by
  obtain ⟨C, hC, hn, he, _⟩ := Knitting.exists_three_stage_minimal (Counterexample Δ)
    order edges (fun _ => 0) (fun _ => 0) hex (by intro _ _; rfl)
  exact ⟨C, hC, hn, he⟩

noncomputable def cleared (C : ProtectedInstance.{u} k ell) : ProtectedInstance.{u} k ell :=
  { C with graph := clearRootEdges C.graph (rootSet C.roots), inputs := C.inputs.clear_root_edges }

theorem Counterexample.cleared {C : ProtectedInstance.{u} k ell} (hC : Counterexample Δ C) :
    Counterexample Δ C.cleared := by
  refine ⟨C.inputs.hypotheses_clear_root_edges hC.1, ?_⟩
  rintro ⟨D⟩
  exact hC.2 ⟨D.mono_edges (clearRootEdges_le _)⟩

/-- Deleting all root edges preserves the entire input and lifts any
output. Edge minimality therefore makes the original root set independent. -/
theorem no_root_edges (C : ProtectedInstance.{u} k ell) (hC : Counterexample Δ C)
    (hEdges : ∀ D : ProtectedInstance.{u} k ell, Counterexample Δ D → D.order = C.order → C.edges ≤ D.edges)
    (x y : C.Vertex) (hx : x ∈ rootSet C.roots) (hy : y ∈ rootSet C.roots) :
    ¬ C.graph.Adj x y := by
  intro hxy
  have hle := hEdges C.cleared hC.cleared rfl
  have hlt := clearRootEdges_edgeCount_lt (rootSet C.roots) hxy hx hy
  exact not_lt_of_ge hle hlt

assert_no_sorry exists_minimal
assert_no_sorry Counterexample.cleared
assert_no_sorry no_root_edges
#print axioms no_root_edges
end ProtectedInstance
end HadwigerConstant.RootedHosts
