import HadwigerConstant.RootedHosts.ProtectedSingletonOwners
import Mathlib.Combinatorics.Hall.Finite

/-! # The literal deficient-neighbourhood separation in the final Hall argument -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def hallSeparation (R X Y : Finset V) (hXR : X ⊆ R)
    (hN : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ R → y ∈ Y) : Separation G where
  left := R ∪ Y
  right := Finset.univ \ X
  cover := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v ∈ X
    · exact Or.inl (Or.inl (hXR hv))
    · exact Or.inr hv
  no_cross := by
    intro x _hx hxNot y _hy hyNot hxy
    have hxX : x ∈ X := by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hxNot
    have hyR : y ∉ R := fun h => hyNot (Finset.mem_union_left _ h)
    exact hyNot (Finset.mem_union_right _ (hN x hxX y hxy hyR))

lemma hallSeparation_order (R X Y : Finset V) (hXR : X ⊆ R)
    (hN : ∀ x ∈ X, ∀ y, G.Adj x y → y ∉ R → y ∈ Y) (hRY : Disjoint R Y) :
    (hallSeparation R X Y hXR hN).order = R.card + Y.card - X.card := by
  have hSep : (hallSeparation R X Y hXR hN).separator = (R ∪ Y) \ X := by
    ext v
    simp only [Separation.separator, hallSeparation, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [Separation.order, hSep, Finset.card_sdiff_of_subset (hXR.trans (Finset.subset_union_left)),
    Finset.card_union_of_disjoint hRY]

assert_no_sorry hallSeparation
assert_no_sorry hallSeparation_order
#print axioms hallSeparation_order
end HadwigerConstant.RootedHosts
