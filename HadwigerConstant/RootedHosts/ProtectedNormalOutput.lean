import HadwigerConstant.RootedHosts.ProtectedUnmatchedSelection
import HadwigerConstant.RootedHosts.ProtectedRepresentatives

/-!
# The actual final protected-spare output in the normal form

Roots in nonsingleton inputs take their matching edges. Other roots
remain singletons. The selected unmatched vertices are whole distinct
singleton inputs, and the original adjacency hypothesis gives every
required missed-spare bound through a whole singleton representative.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}
namespace InputFamily

theorem output_of_large_matching (C : InputFamily G roots ell) (hC : C.Hypotheses Δ)
    (hEdges : C.EdgeNormalForm) (hRoots : Function.Injective roots)
    (hCover : ∀ v, ∃ i, v ∈ C.set i) (hSize : 3*k/2 ≤ ell)
    (f : C.largeVertices → V) (hf : Function.Injective f)
    (hfAdj : ∀ x, G.Adj x.val (f x)) (hfR : ∀ x, f x ∉ rootSet roots) :
    Nonempty (ProtectedOutput (G := G) roots C.set Δ (ell-3*k/2)) := by
  obtain ⟨spare, hSpare⟩ := C.exists_unmatched_spares hEdges hRoots hCover hSize f hf hfR
  have hSpareR (h) : spare h ∉ rootSet roots := fun hv => hSpare h (Finset.mem_union_left _ hv)
  have hSpareC (h) : spare h ∉ C.largeVertices := fun hv => hSpareR h (C.large_subset_roots hEdges hv)
  have hSingle (h) : C.set (C.owner hCover (spare h)) = {spare h} :=
    C.owner_singleton_of_not_large hCover hEdges (spare h) (hSpareC h)
  let source : Fin (ell-3*k/2) ↪ Fin ell :=
    { toFun := fun h => C.owner hCover (spare h)
      inj' := by
        intro h j he
        apply spare.injective
        exact Finset.singleton_injective ((hSingle h).symm.trans ((congrArg C.set he).trans (hSingle j))) }
  let branch : (Fin k ⊕ Fin (ell-3*k/2)) → Set V :=
    Sum.elim (C.matchingRootBranch f) (fun h => {spare h})
  have hDisjoint : Pairwise fun i j => Disjoint (branch i) (branch j) := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact C.matchingRootBranch_disjoint f hRoots hf hfR (fun h => hij (congrArg Sum.inl h))
      | inr h =>
        apply Set.disjoint_left.mpr
        intro v hvI hvJ
        have he : v = spare h := Set.mem_singleton_iff.mp hvJ
        exact hSpare h (he ▸ C.matchingRootBranch_used f i v hvI)
    | inr h =>
      cases j with
      | inl j =>
        apply Set.disjoint_left.mpr
        intro v hvI hvJ
        have he : v = spare h := Set.mem_singleton_iff.mp hvI
        exact hSpare h (he ▸ C.matchingRootBranch_used f j v hvJ)
      | inr j =>
        apply Set.disjoint_left.mpr
        intro v hvI hvJ
        exact hij (congrArg Sum.inr (spare.injective
          ((Set.mem_singleton_iff.mp hvI).symm.trans (Set.mem_singleton_iff.mp hvJ))))
  let M : MinorModel G (⊥ : SimpleGraph (Fin k ⊕ Fin (ell-3*k/2))) :=
    { branch := branch
      connected := by
        intro i
        cases i with
        | inl i => exact C.matchingRootBranch_connected f hfAdj i
        | inr h => exact (singletonCliqueModel G (spare h)).connected 0
      disjoint := hDisjoint
      adjacent := by intro i j hij; exact hij.elim }
  have hWhole (h) : (C.set (source h) : Set V) ⊆ M.branch (.inr h) := by
    change (C.set (C.owner hCover (spare h)) : Set V) ⊆ {spare h}
    rw [hSingle]
    simp only [Finset.coe_singleton]
    exact Set.Subset.rfl
  have hFree (h) : Disjoint (C.set (source h)) (rootSet roots) := by
    change Disjoint (C.set (C.owner hCover (spare h))) _
    rw [hSingle]
    exact Finset.disjoint_singleton_left.mpr (hSpareR h)
  let rep (i : Fin k) := C.owner hCover (C.matchingRepresentative f i)
  have hRep (i) : (C.set (rep i) : Set V) ⊆ M.branch (.inl i) := by
    have h := C.owner_singleton_of_not_large hCover hEdges (C.matchingRepresentative f i)
      (C.matchingRepresentative_not_large f hEdges hfR i)
    change (C.set (C.owner hCover (C.matchingRepresentative f i)) : Set V) ⊆ C.matchingRootBranch f i
    rw [h]
    simp only [Finset.coe_singleton]
    exact Set.singleton_subset_iff.mpr (C.matchingRepresentative_mem f i)
  exact ⟨C.output_of_representatives hC M (C.matchingRootBranch_root f) source hWhole hFree rep hRep⟩

assert_no_sorry output_of_large_matching
#print axioms output_of_large_matching
end InputFamily
end HadwigerConstant.RootedHosts
