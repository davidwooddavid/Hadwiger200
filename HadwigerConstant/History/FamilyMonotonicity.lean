import HadwigerConstant.History.SnapshotCounts

/-!
# Preserving old exceptions when a saved family is extended

Appending a final first system enlarges the first path family and the
snapshot list. Every old exceptional vertex remains exceptional in the
extended family at the same snapshot. The proof uses an actual injection
of touching-path indices.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {I J K L : Type}
  [Fintype I] [Fintype J] [Fintype K] [Fintype L] (G : SimpleGraph V)

omit [DecidableEq V] in
theorem touchingContained_card_le (P : I → GraphPath G) (Q : J → GraphPath G)
    (f : I → J) (hf : Function.Injective f) (hpath : ∀ i, Q (f i) = P i)
    (snapshot : Finset V) (v : V) :
    (touchingContained G P snapshot v).card ≤ (touchingContained G Q snapshot v).card := by
  classical
  have hsub : (touchingContained G P snapshot v).image f ⊆ touchingContained G Q snapshot v := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simp only [touchingContained, containedPaths, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    simpa only [hpath i] using hi
  rw [← Finset.card_image_of_injective _ hf]
  exact Finset.card_le_card hsub

theorem exceptional_subset_of_embedding (P : I → GraphPath G) (Q : J → GraphPath G)
    (f : I → J) (hf : Function.Injective f) (hpath : ∀ i, Q (f i) = P i)
    (snapshot : Finset V) (t : ℕ) (η : ℝ) :
    exceptional G P snapshot t η ⊆ exceptional G Q snapshot t η := by
  intro v hv
  have hc : ((touchingContained G P snapshot v).card : ℝ) ≤ (touchingContained G Q snapshot v).card := by
    exact_mod_cast touchingContained_card_le G P Q f hf hpath snapshot v
  obtain ⟨hvOutside, hvMany⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvOutside, hvMany.trans hc⟩

theorem smallSet_subset_of_embedding (P : I → GraphPath G) (P' : J → GraphPath G)
    (Q : K → GraphPath G) (snapshots : L → Finset V)
    {N : Type} [Fintype N] (snapshots' : N → Finset V)
    (f : I → J) (hf : Function.Injective f) (hpath : ∀ i, P' (f i) = P i)
    (g : L → N) (hsnapshot : ∀ i, snapshots' (g i) = snapshots i)
    (X X' : Finset V) (hX : X ⊆ X') (t : ℕ) (η : ℝ) :
    smallSet G X P Q snapshots t η ⊆ smallSet G X' P' Q snapshots' t η := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvX | hvExc
  · exact Finset.mem_union_left _ (hX hvX)
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hvExc
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    refine ⟨g i, Finset.mem_univ _, ?_⟩
    rw [hsnapshot i]
    rcases Finset.mem_union.mp hi with hp | hq
    · exact Finset.mem_union_left _ (exceptional_subset_of_embedding G P P' f hf hpath _ t η hp)
    · exact Finset.mem_union_right _ hq

assert_no_sorry touchingContained_card_le
assert_no_sorry exceptional_subset_of_embedding
assert_no_sorry smallSet_subset_of_embedding
#print axioms smallSet_subset_of_embedding
end HadwigerConstant.History
