import HadwigerConstant.RootedHosts.ProtectedDeleteUnused
import HadwigerConstant.RootedHosts.ProtectedIsolated

/-! # A minimum protected-spare counterexample has no isolated vertex -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts.ProtectedInstance
open Graph History
open scoped Classical
universe u
variable {k ell Δ : ℕ}

theorem no_isolated (C : ProtectedInstance.{u} k ell) (hC : Counterexample Δ C)
    (hMin : ∀ D : ProtectedInstance.{u} k ell, Counterexample Δ D → C.order ≤ D.order)
    (hk : 2 ≤ k) (hr : Δ < ell - 3 * k / 2) (v : C.Vertex) :
    ¬ (∀ w, ¬ C.graph.Adj v w) := by
  intro hiso
  have hvR : v ∉ rootSet C.roots := by
    intro hv
    exact C.inputs.root_not_isolated C.roots_injective hk hr hC.1 v hv hiso
  have hvC (i : Fin ell) : v ∉ C.inputs.set i := by
    intro hv
    exact C.inputs.input_not_isolated hk hr hC.1 i v hv hvR hiso
  let A : Set C.Vertex := {w | w ≠ v}
  have hR (i : Fin k) : C.roots i ∈ A := by
    intro he
    apply hvR
    exact (mem_rootSet C.roots v).mpr ⟨i, he⟩
  have hInputs (i : Fin ell) : (C.inputs.set i : Set C.Vertex) ⊆ A := by
    intro w hw he
    exact hvC i (he ▸ hw)
  let D : ProtectedInstance.{u} k ell :=
    { Vertex := A
      fintype := inferInstance
      decEq := inferInstance
      graph := C.graph.induce A
      roots := restrictRoots C.roots A hR
      roots_injective := by
        intro i j hij
        exact C.roots_injective (congrArg Subtype.val hij)
      inputs := C.inputs.induce A hR hInputs }
  have hD : Counterexample Δ D := by
    refine ⟨C.inputs.hypotheses_delete_unused hC.1 v hiso hR hInputs, ?_⟩
    rintro ⟨out⟩
    exact hC.2 ⟨out.lift_induced A hR hInputs⟩
  have hLess : D.order < C.order := by
    have hcard : Fintype.card A = (Finset.univ.erase v).card :=
      Fintype.card_of_subtype (Finset.univ.erase v) (by intro w; simp [A])
    change Fintype.card A < Fintype.card C.Vertex
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hpos : 0 < Fintype.card C.Vertex := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  exact not_lt_of_ge (hMin D hD) hLess

assert_no_sorry no_isolated
#print axioms no_isolated
end HadwigerConstant.RootedHosts.ProtectedInstance
