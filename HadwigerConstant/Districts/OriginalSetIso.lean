import HadwigerConstant.Districts.OriginalSets

/-!
# Connectivity of a set of current original vertices

Original-original adjacency is unchanged throughout the canonical
process. The explicit original-name equivalence is therefore a graph
isomorphism of the two actual induced graphs, so connected eligibility
can be tested in the current graph or in the original graph exactly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted.State

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}
variable (S : State G)

noncomputable def originalSetIso (A : Finset V) (hAO : A ⊆ S.originals) :
    S.graph.induce (S.originalSet A : Set S.Vertex) ≃g G.induce (A : Set V) where
  toEquiv := S.originalSetEquiv A hAO
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    cases x with
    | inl B => exact (S.inl_not_mem_originalSet A B hx).elim
    | inr v =>
      cases y with
      | inl B => exact (S.inl_not_mem_originalSet A B hy).elim
      | inr w =>
        change G.Adj v.val w.val ↔ S.graph.Adj (Sum.inr v) (Sum.inr w)
        exact (S.original_adj v w).symm

lemma originalSet_connected_iff (A : Finset V) (hAO : A ⊆ S.originals) :
    (S.graph.induce (S.originalSet A : Set S.Vertex)).Connected ↔ (G.induce (A : Set V)).Connected := by
  let e := S.originalSetIso A hAO
  exact ⟨fun h => h.map e.toHom e.surjective, fun h => h.map e.symm.toHom e.symm.surjective⟩

lemma originalSet_singleton (v : S.originals) : S.originalSet {v.val} = {Sum.inr v} := by
  ext x
  cases x with
  | inl A => simp [originalSet]
  | inr w =>
    rw [S.inr_mem_originalSet]
    simp only [Finset.mem_singleton, Sum.inr.injEq]
    exact Subtype.ext_iff.symm

end HadwigerConstant.Districts.Weighted.State
