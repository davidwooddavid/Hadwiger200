import HadwigerConstant.RootedHosts.ProtectedTightSeparation
import HadwigerConstant.RootedHosts.ProtectedContractionHypotheses
import HadwigerConstant.RootedHosts.ProtectedContractionLift

/-! # Every edge in a minimum protected-spare counterexample joins distinct inputs -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {k ell Δ : ℕ}
namespace ProtectedInstance

theorem edge_joins_distinct_inputs (C : ProtectedInstance.{u} k ell) (hC : C.Counterexample Δ)
    (hMin : ∀ D : ProtectedInstance.{u} k ell, D.Counterexample Δ → C.order ≤ D.order)
    (hEdges : ∀ D : ProtectedInstance.{u} k ell, D.Counterexample Δ → D.order = C.order → C.edges ≤ D.edges)
    (u v : C.Vertex) (huv : C.graph.Adj u v) :
    ∃ i j : Fin ell, i ≠ j ∧ u ∈ C.inputs.set i ∧ v ∈ C.inputs.set j := by
  have hIndependent : ∀ x ∈ rootSet C.roots, ∀ y ∈ rootSet C.roots, ¬ C.graph.Adj x y :=
    fun x hx y hy => C.no_root_edges hC hEdges x y hx hy
  have hContract : ∀ x y : C.Vertex, C.graph.Adj x y → y ∉ rootSet C.roots →
      (∀ i j, x ∈ C.inputs.set i → y ∈ C.inputs.set j → i = j) → False := by
    intro x y hxy hyRoot hNoMerge
    let f := contractionMap x y hxy.ne
    let E := C.inputs.contract hxy hNoMerge
    let D : ProtectedInstance.{u} k ell :=
      { Vertex := {w : C.Vertex // w ≠ y}
        fintype := inferInstance
        decEq := inferInstance
        graph := contractEdge C.graph x y
        roots := fun i => f (C.roots i)
        roots_injective := contraction_roots_injective C.roots_injective hxy.ne hyRoot
        inputs := E }
    have hTight : ∀ L : Separation C.graph, rootSet C.roots ⊆ L.left → L.order = k →
        Δ < (Finset.univ.filter fun i => Disjoint (C.inputs.set i) L.left).card →
        L.left = rootSet C.roots := by
      intro L hRoots hOrder hAvoid
      exact (C.tight_separation hC hMin L hRoots hOrder hAvoid).1
    have hDHyp : D.inputs.Hypotheses Δ :=
      C.inputs.hypotheses_contract hC.1 hxy hNoMerge hTight hIndependent
    have hLess : D.order < C.order := by
      have h := contractEdge_order (V := C.Vertex) y
      change Fintype.card {w : C.Vertex // w ≠ y} < Fintype.card C.Vertex
      omega
    have hOut : Nonempty (ProtectedOutput (G := D.graph) D.roots D.inputs.set Δ (ell-3*k/2)) := by
      by_contra hn
      exact not_le_of_gt hLess (hMin D ⟨hDHyp, hn⟩)
    obtain ⟨O⟩ := hOut
    exact hC.2 ⟨O.lift_contraction hxy⟩
  by_contra hNoEdge
  have hNoMerge : ∀ i j, u ∈ C.inputs.set i → v ∈ C.inputs.set j → i = j := by
    intro i j hi hj
    by_contra hij
    exact hNoEdge ⟨i, j, hij, hi, hj⟩
  by_cases hvRoot : v ∈ rootSet C.roots
  · have huRoot : u ∉ rootSet C.roots := fun hu => hIndependent u hu v hvRoot huv
    exact hContract v u huv.symm huRoot (fun i j hi hj => (hNoMerge j i hj hi).symm)
  · exact hContract u v huv hvRoot hNoMerge

assert_no_sorry edge_joins_distinct_inputs
#print axioms edge_joins_distinct_inputs
end ProtectedInstance
end HadwigerConstant.RootedHosts
