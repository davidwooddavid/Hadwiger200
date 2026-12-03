import HadwigerConstant.RootedHosts.OrdinaryHost
import HadwigerConstant.Graph.MinorSize

/-!
# Retaining the literal original root names in the ordinary host

The finite root/spare labels are renamed by one actual original vertex
in each branch. Root branches use their prescribed original roots.
The renamed host has a vertex set contained in the original vertex type.
-/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {a R : ℕ} {roots : Fin a → V}

structure NamedOrdinaryHost (G : SimpleGraph V) (roots : Fin a → V) (R : ℕ) where
  vertices : Set V
  graph : SimpleGraph vertices
  model : MinorModel G graph
  roots_mem : ∀ i, roots i ∈ vertices
  rooted : ∀ i, roots i ∈ model.branch ⟨roots i, roots_mem i⟩
  connectivity : VertexConnected graph (4*a)
  chromatic : R-3*a/2 ≤ chromaticNumberNat graph

/-- Replacing finite labels by actual original branch vertices preserves
the host graph up to an explicit isomorphism and keeps every root name. -/
noncomputable def LabelledOrdinaryHost.named (H : LabelledOrdinaryHost G roots R) :
    NamedOrdinaryHost G roots R := by
  let name : (Fin a ⊕ Fin H.spareCount) → V :=
    Sum.elim roots (fun h => H.model.representative (.inr h))
  have hName : H.model.RootedAt name := by
    intro j
    cases j with
    | inl i => exact H.rooted i
    | inr h => exact H.model.representative_mem (.inr h)
  have hInj : Function.Injective name := H.model.rootedAt_injective hName
  let S : Set V := Set.range name
  let e : (Fin a ⊕ Fin H.spareCount) ≃ S := Equiv.ofInjective name hInj
  let Q := H.graph.comap e.symm
  let iso : Q ≃g H.graph := SimpleGraph.Iso.comap e.symm H.graph
  let M := H.model.comp (MinorModel.ofInjectiveHom iso.toHom iso.injective)
  have hMem (i : Fin a) : roots i ∈ S := ⟨.inl i, rfl⟩
  have hIndex (i : Fin a) : e.symm ⟨roots i, hMem i⟩ = .inl i := by
    have he : e (.inl i) = ⟨roots i, hMem i⟩ := Subtype.ext rfl
    rw [← he]
    exact e.symm_apply_apply _
  refine
    { vertices := S
      graph := Q
      model := M
      roots_mem := hMem
      rooted := ?_
      connectivity := (H.connectivity.iso iso.symm).change_fintype
      chromatic := ?_ }
  · intro i
    change ∃ j ∈ ({iso ⟨roots i, hMem i⟩} : Set (Fin a ⊕ Fin H.spareCount)), roots i ∈ H.model.branch j
    refine ⟨.inl i, ?_, H.rooted i⟩
    exact Set.mem_singleton_iff.mpr (hIndex i).symm
  · rw [chromaticNumberNat_iso iso]
    exact H.chromatic

/-- Full paper10.2, with the original W literally contained in the host
vertex set. Only the exact named pre:critical theorem is still an input. -/
theorem ordinary_host_named (hCritical : CriticalConnectivityStatement.{u}) (ha : 2 ≤ a)
    (hG : VertexConnected G a) (hR : 75*a ≤ chromaticNumberNat G)
    (roots : Fin a → V) (hRoots : Function.Injective roots) :
    Nonempty (NamedOrdinaryHost G roots (chromaticNumberNat G)) := by
  obtain ⟨H⟩ := ordinary_host hCritical ha hG hR roots hRoots
  exact ⟨H.named⟩

assert_no_sorry LabelledOrdinaryHost.named
assert_no_sorry ordinary_host_named
#print axioms ordinary_host_named
end HadwigerConstant.RootedHosts
