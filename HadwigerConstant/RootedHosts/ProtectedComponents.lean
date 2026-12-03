import HadwigerConstant.RootedHosts.ProtectedDefinitions

/-! # Component form of the protected-spare input condition -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {R C : Finset V}

/-- The reachability formulation is exactly the paper's requirement
that every component of the induced input set meets the root set. -/
theorem rootAttached_iff_components : RootAttached G R C ↔
    ∀ K : (G.induce (C : Set V)).ConnectedComponent, ∃ r ∈ K.supp, r.val ∈ R := by
  constructor
  · intro h K
    obtain ⟨v, hv⟩ := K.nonempty_supp
    obtain ⟨r, hrR, hvr⟩ := h v
    refine ⟨r, ?_, hrR⟩
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
    exact (SimpleGraph.ConnectedComponent.sound hvr).symm.trans hv
  · intro h v
    let K := (G.induce (C : Set V)).connectedComponentMk v
    obtain ⟨r, hr, hrR⟩ := h K
    exact ⟨r, hrR, K.reachable_of_mem_supp (by rfl) hr⟩

/-- A connected input that meets the roots also has the component form. -/
theorem rootAttached_of_connected (hC : (G.induce (C : Set V)).Connected)
    (hCR : ¬ Disjoint C R) : RootAttached G R C := by
  obtain ⟨r, hrC, hrR⟩ := Finset.not_disjoint_iff.mp hCR
  exact fun v => ⟨⟨r, hrC⟩, hrR, hC.preconnected v ⟨r, hrC⟩⟩

assert_no_sorry rootAttached_iff_components
assert_no_sorry rootAttached_of_connected
#print axioms rootAttached_iff_components
end HadwigerConstant.RootedHosts
