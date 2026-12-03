import HadwigerConstant.RootedHosts.ProtectedNormalCounts

/-! # Actual whole singleton inputs indexed by their vertices -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell : ℕ} {roots : Fin k → V}
namespace InputFamily
variable (C : InputFamily G roots ell) (hCover : ∀ v, ∃ i, v ∈ C.set i)

noncomputable def owner (v : V) : Fin ell := (hCover v).choose
lemma owner_mem (v : V) : v ∈ C.set (C.owner hCover v) := (hCover v).choose_spec
lemma owner_eq_of_mem {i : Fin ell} {v : V} (hv : v ∈ C.set i) : C.owner hCover v = i :=
  C.index_eq_of_mem (C.owner_mem hCover v) hv

lemma owner_singleton_of_not_large (hEdges : C.EdgeNormalForm) (v : V) (hv : v ∉ C.largeVertices) :
    C.set (C.owner hCover v) = {v} := by
  obtain ⟨i, hi⟩ := C.singleton_of_not_large hEdges hCover v hv
  have hvi : v ∈ C.set i := by rw [hi]; exact Finset.mem_singleton_self v
  rw [C.owner_eq_of_mem hCover hvi]
  exact hi

include hCover in
/-- If a near side contains all nonsingleton inputs, every vertex outside
that side supplies a distinct whole avoided singleton input. -/
lemma avoided_inputs_lower (hEdges : C.EdgeNormalForm) (A : Finset V)
    (hCA : C.largeVertices ⊆ A) :
    Fintype.card V - A.card ≤ (Finset.univ.filter fun i => Disjoint (C.set i) A).card := by
  have hMap : Set.MapsTo (C.owner hCover) (Aᶜ : Finset V)
      (Finset.univ.filter fun i => Disjoint (C.set i) A) := by
    intro v hv
    have hvA : v ∉ A := Finset.mem_compl.mp hv
    have hvC : v ∉ C.largeVertices := fun h => hvA (hCA h)
    have hSingle := C.owner_singleton_of_not_large hCover hEdges v hvC
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hSingle]
      exact Finset.disjoint_singleton_left.mpr hvA⟩
  have hInj : ((Aᶜ : Finset V) : Set V).InjOn (C.owner hCover) := by
    intro v hv w hw he
    have hvC : v ∉ C.largeVertices := fun h => (Finset.mem_compl.mp hv) (hCA h)
    have hwC : w ∉ C.largeVertices := fun h => (Finset.mem_compl.mp hw) (hCA h)
    have hEq := (C.owner_singleton_of_not_large hCover hEdges v hvC).symm.trans
      ((congrArg C.set he).trans (C.owner_singleton_of_not_large hCover hEdges w hwC))
    exact Finset.singleton_injective hEq
  have h := Finset.card_le_card_of_injOn (C.owner hCover) hMap hInj
  simpa only [Finset.card_compl] using h

assert_no_sorry owner
assert_no_sorry owner_mem
assert_no_sorry owner_eq_of_mem
assert_no_sorry owner_singleton_of_not_large
assert_no_sorry avoided_inputs_lower
#print axioms avoided_inputs_lower
end InputFamily
end HadwigerConstant.RootedHosts
