import HadwigerConstant.RootedHosts.ProtectedDefinitions

/-! # Whole input representatives transfer the exact missed-spare bound -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ r : ℕ} {roots : Fin k → V}

/-- The final normal-form construction uses one whole singleton input
inside each rooted branch as its adjacency representative. -/
noncomputable def InputFamily.output_of_representatives (C : InputFamily G roots ell)
    (hC : C.Hypotheses Δ) (M : MinorModel G (⊥ : SimpleGraph (Fin k ⊕ Fin r)))
    (hRoots : ∀ i, roots i ∈ M.branch (.inl i)) (source : Fin r ↪ Fin ell)
    (hWhole : ∀ h, (C.set (source h) : Set V) ⊆ M.branch (.inr h))
    (hFree : ∀ h, Disjoint (C.set (source h)) (rootSet roots))
    (rep : Fin k → Fin ell) (hRep : ∀ i, (C.set (rep i) : Set V) ⊆ M.branch (.inl i)) :
    ProtectedOutput (G := G) roots C.set Δ r := by
  refine ⟨M, hRoots, source, hWhole, hFree, ?_⟩
  intro i
  let bad := Finset.univ.filter fun h => ¬ AdjacentSets G (M.branch (.inl i)) (M.branch (.inr h))
  let oldbad := Finset.univ.filter fun j => j ≠ rep i ∧ j ∈ C.freeIndices ∧
    ¬ AdjacentSets G (C.set (rep i) : Set V) (C.set j : Set V)
  have hMap : Set.MapsTo source (bad : Set (Fin r)) (oldbad : Set (Fin ell)) := by
    intro h hh
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, (C.mem_freeIndices _).mpr (hFree h), ?_⟩
    · intro he
      obtain ⟨v, hv⟩ := C.nonempty (rep i)
      have hvSp : v ∈ M.branch (.inr h) := hWhole h (he ▸ hv)
      exact Set.disjoint_left.mp (M.disjoint (by simp)) (hRep i hv) hvSp
    · rintro ⟨x, hx, y, hy, hxy⟩
      exact (Finset.mem_filter.mp hh).2 ⟨x, hRep i hx, y, hWhole h hy, hxy⟩
  exact (Finset.card_le_card_of_injOn source hMap source.injective.injOn).trans (hC.1 (rep i))

assert_no_sorry InputFamily.output_of_representatives
#print axioms InputFamily.output_of_representatives
end HadwigerConstant.RootedHosts
