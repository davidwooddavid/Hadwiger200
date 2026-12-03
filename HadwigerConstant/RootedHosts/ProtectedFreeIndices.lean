import HadwigerConstant.RootedHosts.ProtectedDefinitions

/-! # Counting the original input sets that avoid all roots -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts.InputFamily
open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell : ℕ} {roots : Fin k → V}
variable (C : InputFamily G roots ell)

/-- Disjointness permits at most one root-using input per chosen root.
This counts whole inputs and does not assume that the inputs are connected. -/
theorem nonfree_card_le : ((Finset.univ : Finset (Fin ell)) \ C.freeIndices).card ≤ k := by
  let B := (Finset.univ : Finset (Fin ell)) \ C.freeIndices
  have hChoose (j : B) : ∃ i : Fin k, roots i ∈ C.set j.val := by
    have hj : j.val ∉ C.freeIndices := (Finset.mem_sdiff.mp j.property).2
    have hNot : ¬ Disjoint (C.set j.val) (rootSet roots) := by simpa only [mem_freeIndices] using hj
    obtain ⟨v, hvC, hvR⟩ := Finset.not_disjoint_iff.mp hNot
    obtain ⟨i, hi⟩ := (mem_rootSet roots v).mp hvR
    exact ⟨i, by rw [hi]; exact hvC⟩
  choose f hf using hChoose
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : i.val ≠ j.val := fun h => hne (Subtype.ext h)
    have hv : roots (f i) ∈ C.set j.val := by rw [hij]; exact hf j
    exact Finset.disjoint_left.mp (C.disjoint hval) (hf i) hv
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [B, Fintype.card_coe, Fintype.card_fin] using hcard

/-- At least ell-k entire original input sets avoid all roots. -/
theorem free_card_lower : ell - k ≤ C.freeIndices.card := by
  have h := C.nonfree_card_le
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C.freeIndices)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Selecting spares retains actual distinct input indices. -/
theorem exists_free_embedding {r : ℕ} (hr : r ≤ ell - k) :
    ∃ f : Fin r ↪ Fin ell, ∀ i, f i ∈ C.freeIndices := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq (hr.trans C.free_card_lower)
  let e : Fin r ≃ A := Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_coe, hcard])
  let f : Fin r ↪ Fin ell :=
    { toFun := fun i => (e i).val
      inj' := fun _ _ h => e.injective (Subtype.ext h) }
  exact ⟨f, fun i => hA (e i).property⟩

assert_no_sorry nonfree_card_le
assert_no_sorry free_card_lower
assert_no_sorry exists_free_embedding
#print axioms exists_free_embedding
end HadwigerConstant.RootedHosts.InputFamily
