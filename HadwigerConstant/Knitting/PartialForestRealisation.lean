import HadwigerConstant.Knitting.PartialForests

/-!
# Connected owner forests give the original terminal realisation

If each owner has one component, its actual connected tree support is
the required branch. Consequently an unrealised partition supplies two
different tree components of the same owner, with terminals x and y in
different components, exactly as the paper's second exchange requires.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical
open Graph

universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

theorem realises_of_owner_unique (F : PartialForest G groups)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hunique : ∀ A ∈ F.components, ∀ B ∈ F.components, A.owner = B.owner → A = B) :
    Nonempty (TerminalRealisation G groups) := by
  have hex (i : I) : ∃ A ∈ F.components, A.owner = i := by
    obtain ⟨r, hr⟩ := hnonempty i
    obtain ⟨A, hA, howner, _⟩ := F.covers i r hr
    exact ⟨A, hA, howner⟩
  choose component hmem howner using hex
  refine ⟨{
    model :=
      { branch := fun i => ((component i).tree.vertices : Set V)
        connected := fun i => (component i).tree.connected
        disjoint := ?_
        adjacent := by intro i j h; exact h.elim }
    contains := ?_ }⟩
  · intro i j hij
    have hne : component i ≠ component j := by
      intro h
      apply hij
      exact (howner i).symm.trans ((congrArg ForestPiece.owner h).trans (howner j))
    exact Set.disjoint_left.mpr (fun _ hv hw =>
      Finset.disjoint_left.mp (F.disjoint _ (hmem i) _ (hmem j) hne) hv hw)
  · intro i r hr
    obtain ⟨A, hA, hAi, hrA⟩ := F.covers i r hr
    have heq : A = component i := hunique A hA _ (hmem i) (hAi.trans (howner i).symm)
    change r ∈ (component i).tree.vertices
    subst A
    exact (component i).tree.contains hrA

theorem disconnected_owner_of_not_realised (F : PartialForest G groups)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hnot : ¬ Nonempty (TerminalRealisation G groups)) :
    ∃ A ∈ F.components, ∃ B ∈ F.components, A ≠ B ∧ A.owner = B.owner := by
  by_contra h
  apply hnot
  apply F.realises_of_owner_unique hnonempty
  intro A hA B hB howner
  by_contra hne
  exact h ⟨A, hA, B, hB, hne, howner⟩

theorem terminals_in_distinct_components (F : PartialForest G groups)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hnot : ¬ Nonempty (TerminalRealisation G groups)) :
    ∃ A ∈ F.components, ∃ B ∈ F.components, ∃ x ∈ A.roots, ∃ y ∈ B.roots,
      A ≠ B ∧ A.owner = B.owner ∧ x ≠ y := by
  obtain ⟨A, hA, B, hB, hne, howner⟩ := F.disconnected_owner_of_not_realised hnonempty hnot
  obtain ⟨x, hx⟩ := A.tree.terminal_nonempty
  obtain ⟨y, hy⟩ := B.tree.terminal_nonempty
  refine ⟨A, hA, B, hB, x, hx, y, hy, hne, howner, ?_⟩
  intro hxy
  exact Finset.disjoint_left.mp (F.disjoint A hA B hB hne) (A.tree.contains hx) (hxy ▸ B.tree.contains hy)

variable [Fintype I]

theorem exists_minimum_of_terminal_count (bound : ℕ)
    (hdisj : Pairwise fun i j => Disjoint (groups i) (groups j))
    (hcount : (Finset.univ.biUnion groups).card ≤ bound) :
    ∃ F : PartialForest G groups, F.IsMinimum bound := by
  apply exists_minimum bound
  refine ⟨singletonPartialForest G groups hdisj, ?_⟩
  simpa only [order, singletonPartialForest_vertices] using hcount

assert_no_sorry realises_of_owner_unique
assert_no_sorry terminals_in_distinct_components
assert_no_sorry exists_minimum_of_terminal_count
#print axioms terminals_in_distinct_components

end HadwigerConstant.Knitting.PartialForest
