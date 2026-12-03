import HadwigerConstant.Paths.WeightedSystems

/-!
# The selected new tips of the actual mixed system

Exactly a distinct vertices of C are selected. The mixed paths meet C
only in those vertices when the old and new start sets are disjoint.
This supplies the region/footprint intersection invariant in Section9.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Paths.RelativeAugmentation
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {W C T : Finset V} {a : ℕ}

noncomputable def newTips (P : MixedSystem G W C T a) : Finset V :=
  Finset.univ.image (fun i : Fin a => (P.path (.inr i)).start)

theorem newTips_start_injective (P : MixedSystem G W C T a) :
    Function.Injective (fun i : Fin a => (P.path (.inr i)).start) := by
  intro i j heq
  by_contra hij
  have hd : Disjoint (P.path (.inr i)).vertices (P.path (.inr j)).vertices :=
    P.disjoint (fun h => hij (Sum.inr_injective h))
  apply Set.disjoint_left.mp hd (P.path (.inr i)).start_mem
  change (P.path (.inr i)).start = (P.path (.inr j)).start at heq
  rw [heq]
  exact (P.path (.inr j)).start_mem

theorem newTips_card (P : MixedSystem G W C T a) : (newTips P).card = a := by
  rw [newTips, Finset.card_image_of_injective _ (newTips_start_injective P)]
  exact Finset.card_fin a

theorem newTips_subset_C (P : MixedSystem G W C T a) : newTips P ⊆ C := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
  exact P.start_C i

theorem mixed_meets_C_only_tips (P : MixedSystem G W C T a) (hWC : Disjoint W C) :
    P.vertices ∩ (C : Set V) = (newTips P : Set V) := by
  ext v
  constructor
  · rintro ⟨⟨i, hi⟩, hvC⟩
    have he := P.C_only_start i v hi hvC
    cases i with
    | inl w =>
      have hvW : v ∈ W := by rw [he, P.start_Z]; exact w.property
      exact (Finset.disjoint_left.mp hWC hvW hvC).elim
    | inr i =>
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he.symm⟩
  · intro hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨⟨.inr i, (P.path (.inr i)).start_mem⟩, P.start_C i⟩

theorem new_region_intersection (P : MixedSystem G W C T a) (hWC : Disjoint W C)
    (F : Set V) (hCF : Disjoint (C : Set V) F) :
    (C : Set V) ∩ (F ∪ P.vertices) = (newTips P : Set V) := by
  rw [Set.inter_union_distrib_left, Set.disjoint_iff_inter_eq_empty.mp hCF, Set.empty_union,
    Set.inter_comm, mixed_meets_C_only_tips P hWC]

assert_no_sorry newTips_start_injective
assert_no_sorry newTips_card
assert_no_sorry newTips_subset_C
assert_no_sorry mixed_meets_C_only_tips
assert_no_sorry new_region_intersection
#print axioms new_region_intersection
end HadwigerConstant.History
