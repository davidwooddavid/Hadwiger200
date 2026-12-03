import HadwigerConstant.RootedHosts.ProtectedFreeIndices

/-! # The r=Delta case of protected-spare transport -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell Δ r : ℕ} {roots : Fin k → V}

/-- When no root is required to meet a spare, actual singleton roots and
whole root-free inputs give all required output sets. -/
theorem trivial_protected_output (C : InputFamily G roots ell)
    (hRoots : Function.Injective roots) (hr : r ≤ ell - k) (hrΔ : r ≤ Δ) :
    Nonempty (ProtectedOutput (G := G) roots C.set Δ r) := by
  obtain ⟨f, hf⟩ := C.exists_free_embedding hr
  let branch : Fin k ⊕ Fin r → Set V := Sum.elim (fun i => {roots i}) (fun h => (C.set (f h) : Set V))
  have hdisjoint : Pairwise fun i j => Disjoint (branch i) (branch j) := by
    intro i j hij
    cases i with
    | inl i =>
        cases j with
        | inl j =>
            exact Set.disjoint_singleton.mpr (fun h => hij (congrArg Sum.inl (hRoots h)))
        | inr j =>
            apply Set.disjoint_left.mpr
            intro v hvR hvC
            have he : v = roots i := Set.mem_singleton_iff.mp hvR
            exact Finset.disjoint_left.mp ((C.mem_freeIndices _).mp (hf j)) hvC
              ((mem_rootSet roots v).mpr ⟨i, he.symm⟩)
    | inr i =>
        cases j with
        | inl j =>
            apply Set.disjoint_left.mpr
            intro v hvC hvR
            have he : v = roots j := Set.mem_singleton_iff.mp hvR
            exact Finset.disjoint_left.mp ((C.mem_freeIndices _).mp (hf i)) hvC
              ((mem_rootSet roots v).mpr ⟨j, he.symm⟩)
        | inr j =>
            have hne : f i ≠ f j := fun h => hij (congrArg Sum.inr (f.injective h))
            exact Set.disjoint_left.mpr (fun _ hi hj => Finset.disjoint_left.mp (C.disjoint hne) hi hj)
  let M : MinorModel G (⊥ : SimpleGraph (Fin k ⊕ Fin r)) :=
    { branch := branch
      connected := by
        intro i
        cases i with
        | inl i => exact (singletonCliqueModel G (roots i)).connected 0
        | inr i => exact C.free_connected (f i) (hf i)
      disjoint := hdisjoint
      adjacent := by intro i j hij; exact hij.elim }
  refine ⟨
    { model := M
      rooted := fun _ => Set.mem_singleton _
      source := f
      contains := fun _ => Set.Subset.rfl
      avoids_roots := fun h => (C.mem_freeIndices _).mp (hf h)
      misses := ?_ }⟩
  intro i
  exact (Finset.card_filter_le _ _).trans (by simpa only [Finset.card_univ, Fintype.card_fin] using hrΔ)

/-- This includes the first case of10.1 with its exact number of spares. -/
theorem protected_spares_base (C : InputFamily G roots ell)
    (hRoots : Function.Injective roots) (hrΔ : ell - 3 * k / 2 ≤ Δ) :
    Nonempty (ProtectedOutput (G := G) roots C.set Δ (ell - 3 * k / 2)) :=
  trivial_protected_output C hRoots (by omega) hrΔ

assert_no_sorry trivial_protected_output
assert_no_sorry protected_spares_base
#print axioms protected_spares_base
end HadwigerConstant.RootedHosts
