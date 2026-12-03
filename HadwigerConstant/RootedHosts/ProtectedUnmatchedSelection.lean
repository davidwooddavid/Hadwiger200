import HadwigerConstant.RootedHosts.ProtectedMatchingBranches

/-! # Choosing the actual unmatched singleton spare vertices in10.1 -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell : ℕ} {roots : Fin k → V}
namespace InputFamily

theorem exists_unmatched_spares (C : InputFamily G roots ell) (hEdges : C.EdgeNormalForm)
    (hRoots : Function.Injective roots) (hCover : ∀ v, ∃ i, v ∈ C.set i)
    (hSize : 3*k/2 ≤ ell) (f : C.largeVertices → V) (hf : Function.Injective f)
    (hfR : ∀ x, f x ∉ rootSet roots) :
    ∃ spare : Fin (ell-3*k/2) ↪ V,
      ∀ h, spare h ∉ rootSet roots ∪ (Finset.univ.image f) := by
  let used := rootSet roots ∪ (Finset.univ.image f)
  have hDisjoint : Disjoint (rootSet roots) (Finset.univ.image f) := by
    apply Finset.disjoint_left.mpr
    intro v hvR hvF
    obtain ⟨x, _hx, rfl⟩ := Finset.mem_image.mp hvF
    exact hfR x hvR
  have hUsed : used.card = k + C.largeVertices.card := by
    rw [Finset.card_union_of_disjoint hDisjoint, rootSet_card roots hRoots,
      Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_coe]
  have hCount : ell-3*k/2 ≤ usedᶜ.card := by
    rw [Finset.card_compl, hUsed]
    have hSingle := C.singleton_count_lower hEdges hRoots hCover
    have hUsedLe := Finset.card_le_univ used
    rw [hUsed] at hUsedLe
    have hOut := protected_output_count hSize
    omega
  obtain ⟨A, hA, hCard⟩ := Finset.exists_subset_card_eq hCount
  let e : Fin (ell-3*k/2) ≃ A := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_coe, hCard])
  let spare : Fin (ell-3*k/2) ↪ V :=
    { toFun := fun h => (e h).val
      inj' := fun _ _ he => e.injective (Subtype.ext he) }
  exact ⟨spare, fun h => Finset.mem_compl.mp (hA (e h).property)⟩

assert_no_sorry exists_unmatched_spares
#print axioms exists_unmatched_spares
end InputFamily
end HadwigerConstant.RootedHosts
