import HadwigerConstant.RootedHosts.ProtectedSingletonOwners

/-! # The rooted edges and singleton roots in the final protected-spare output -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell : ℕ} {roots : Fin k → V}
namespace InputFamily
variable (C : InputFamily G roots ell) (f : C.largeVertices → V)

noncomputable def matchingRootBranch (i : Fin k) : Set V :=
  {v | v = roots i ∨ ∃ hi : roots i ∈ C.largeVertices, v = f ⟨roots i, hi⟩}

noncomputable def matchingRepresentative (i : Fin k) : V :=
  if h : roots i ∈ C.largeVertices then f ⟨roots i, h⟩ else roots i

lemma matchingRootBranch_root (i : Fin k) : roots i ∈ C.matchingRootBranch f i := Or.inl rfl
lemma matchingRepresentative_mem (i : Fin k) : C.matchingRepresentative f i ∈ C.matchingRootBranch f i := by
  by_cases hi : roots i ∈ C.largeVertices
  · exact Or.inr ⟨hi, by simp only [matchingRepresentative, dif_pos hi]⟩
  · exact Or.inl (by simp only [matchingRepresentative, dif_neg hi])

lemma matchingRepresentative_not_large (hEdges : C.EdgeNormalForm)
    (hfR : ∀ x, f x ∉ rootSet roots) (i : Fin k) :
    C.matchingRepresentative f i ∉ C.largeVertices := by
  by_cases hi : roots i ∈ C.largeVertices
  · rw [matchingRepresentative, dif_pos hi]
    exact fun h => hfR _ (C.large_subset_roots hEdges h)
  · simpa only [matchingRepresentative, dif_neg hi] using hi

lemma matchingRootBranch_connected (hfAdj : ∀ x, G.Adj x.val (f x)) (i : Fin k) :
    (G.induce (C.matchingRootBranch f i)).Connected := by
  by_cases hi : roots i ∈ C.largeVertices
  · have he : C.matchingRootBranch f i = {roots i, f ⟨roots i, hi⟩} := by
      ext v
      simp only [matchingRootBranch, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨_h, h⟩)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨hi, h⟩
    rw [he]
    exact SimpleGraph.induce_pair_connected_of_adj (hfAdj ⟨roots i, hi⟩)
  · have he : C.matchingRootBranch f i = {roots i} := by
      ext v
      simp only [matchingRootBranch, Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h.resolve_right (by rintro ⟨h, _⟩; exact hi h), Or.inl⟩
    rw [he]
    exact (singletonCliqueModel G (roots i)).connected 0

lemma matchingRootBranch_disjoint (hRoots : Function.Injective roots)
    (hf : Function.Injective f) (hfR : ∀ x, f x ∉ rootSet roots) :
    Pairwise fun i j => Disjoint (C.matchingRootBranch f i) (C.matchingRootBranch f j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro v hvI hvJ
  rcases hvI with heI | ⟨hi, heI⟩
  · rcases hvJ with heJ | ⟨hj, heJ⟩
    · exact hij (hRoots (heI.symm.trans heJ))
    · exact hfR ⟨roots j, hj⟩ ((heI.symm.trans heJ) ▸
        ((mem_rootSet roots _).mpr ⟨i, rfl⟩))
  · rcases hvJ with heJ | ⟨hj, heJ⟩
    · exact hfR ⟨roots i, hi⟩ ((heJ.symm.trans heI) ▸
        ((mem_rootSet roots _).mpr ⟨j, rfl⟩))
    · have he := hf (heI.symm.trans heJ)
      exact hij (hRoots (congrArg (fun x : C.largeVertices => x.val) he))

lemma matchingRootBranch_used (i : Fin k) (v : V) (hv : v ∈ C.matchingRootBranch f i) :
    v ∈ rootSet roots ∪ (Finset.univ.image f) := by
  rcases hv with rfl | ⟨hi, rfl⟩
  · exact Finset.mem_union_left _ ((mem_rootSet roots _).mpr ⟨i, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)

assert_no_sorry matchingRootBranch_root
assert_no_sorry matchingRepresentative_mem
assert_no_sorry matchingRepresentative_not_large
assert_no_sorry matchingRootBranch_connected
assert_no_sorry matchingRootBranch_disjoint
assert_no_sorry matchingRootBranch_used
#print axioms matchingRootBranch_disjoint
end InputFamily
end HadwigerConstant.RootedHosts
