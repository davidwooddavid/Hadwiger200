import HadwigerConstant.RootedHosts.ProtectedNormalInputs

/-! # Exact normal-form counts before the final Hall matching in10.1 -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell : ℕ} {roots : Fin k → V}
namespace InputFamily
variable (C : InputFamily G roots ell)

lemma total_input_card (hCover : ∀ v, ∃ i, v ∈ C.set i) :
    (∑ i, (C.set i).card) = Fintype.card V := by
  have hUnion : Finset.univ.biUnion C.set = (Finset.univ : Finset V) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hCover v
  rw [← Finset.card_biUnion (fun i _ j _ hij => C.disjoint hij), hUnion, Finset.card_univ]

lemma nonlarge_card_one {i : Fin ell} (hi : i ∉ C.largeIndices) : (C.set i).card = 1 := by
  have hn : ¬ 2 ≤ (C.set i).card := fun h => hi ((C.mem_largeIndices i).mpr h)
  have hp := Finset.card_pos.mpr (C.nonempty i)
  omega

lemma normal_card_identity (hCover : ∀ v, ∃ i, v ∈ C.set i) :
    Fintype.card V + C.largeIndices.card = ell + C.largeVertices.card := by
  have hPoint (i : Fin ell) : (C.set i).card + (if i ∈ C.largeIndices then 1 else 0) =
      1 + (if i ∈ C.largeIndices then (C.set i).card else 0) := by
    by_cases hi : i ∈ C.largeIndices
    · simp only [if_pos hi]; omega
    · simp only [if_neg hi, C.nonlarge_card_one hi]
  have hSum : (∑ i : Fin ell, ((C.set i).card + (if i ∈ C.largeIndices then 1 else 0))) =
      ∑ i : Fin ell, (1 + (if i ∈ C.largeIndices then (C.set i).card else 0)) :=
    Finset.sum_congr rfl (fun i _hi => hPoint i)
  simp only [Finset.sum_add_distrib] at hSum
  have hOnes : (∑ i : Fin ell, if i ∈ C.largeIndices then 1 else 0) = C.largeIndices.card := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
  have hLarge : (∑ i : Fin ell, if i ∈ C.largeIndices then (C.set i).card else 0) = C.largeVertices.card := by
    rw [C.largeVertices_card, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [C.total_input_card hCover, hOnes, hLarge] at hSum
  simpa using hSum

lemma singleton_count_lower (hEdges : C.EdgeNormalForm) (hRoots : Function.Injective roots)
    (hCover : ∀ v, ∃ i, v ∈ C.set i) :
    ell - k / 2 ≤ Fintype.card V - C.largeVertices.card := by
  have hCk : C.largeVertices.card ≤ k := by
    have h := Finset.card_le_card (C.large_subset_roots hEdges)
    simpa only [rootSet_card roots hRoots] using h
  have hTwice := C.twice_largeIndices_le
  have hIdentity := C.normal_card_identity hCover
  have hCorder : C.largeVertices.card ≤ Fintype.card V := Finset.card_le_univ _
  omega

assert_no_sorry total_input_card
assert_no_sorry nonlarge_card_one
assert_no_sorry normal_card_identity
assert_no_sorry singleton_count_lower
#print axioms singleton_count_lower
end InputFamily
end HadwigerConstant.RootedHosts
