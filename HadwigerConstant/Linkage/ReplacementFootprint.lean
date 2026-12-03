import HadwigerConstant.Linkage.PartialSwap

/-! # The exact global vertex footprint of a one-vertex path replacement -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V}

lemma replace_vertices_erase (L : Partial G ends bound) (j : Fin k) (v : V) (hv : v ∉ L.vertices)
    (q : GraphPath G) (hs : q.start = ends j false) (ht : q.finish = ends j true) (hlen : q.length ≤ bound)
    (hsub : q.walk.support.toFinset ⊆ insert v (L.branch j))
    (u : V) (hu : u ∈ L.branch j)
    (hfoot : q.walk.support.toFinset = insert v ((L.branch j).erase u)) :
    (L.replace j v hv q hs ht hlen hsub).vertices = insert v (L.vertices.erase u) := by
  let K := L.replace j v hv q hs ht hlen hsub
  ext x
  constructor
  · intro hx
    obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hx
    by_cases hlj : l = j
    · subst l
      rw [L.replace_branch_self, hfoot] at hxl
      rcases Finset.mem_insert.mp hxl with hxv | hxe
      · exact Finset.mem_insert.mpr (Or.inl hxv)
      · obtain ⟨hxu, hxj⟩ := Finset.mem_erase.mp hxe
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩⟩)
    · rw [L.replace_branch_other j l hlj] at hxl
      have hxu : x ≠ u := by
        intro h
        subst x
        exact Finset.disjoint_left.mp (L.disjoint (fun h => hlj h.symm)) hu hxl
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hxl⟩⟩)
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hxe
    · apply Finset.mem_biUnion.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [L.replace_branch_self, hfoot]
      exact Finset.mem_insert_self _ _
    · obtain ⟨hxu, hxL⟩ := Finset.mem_erase.mp hxe
      obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hxL
      apply Finset.mem_biUnion.mpr
      refine ⟨l, Finset.mem_univ _, ?_⟩
      by_cases hlj : l = j
      · subst l
        rw [L.replace_branch_self, hfoot]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxu, hxl⟩)
      · rwa [L.replace_branch_other j l hlj]

end HadwigerConstant.Linkage.ThomasWollan.Partial
