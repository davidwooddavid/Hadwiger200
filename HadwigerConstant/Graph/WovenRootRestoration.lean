import HadwigerConstant.Graph.RootReplacement
import HadwigerConstant.Graph.PairEndEmbedding

/-!
# Restoring original roots after constructing a disjoint linkage

This is the final step of8.7. Add each original root to its replacement's
clique branch. A replaced root is a prescribed pair end. Disjointness of
the linkage therefore forces every new branch/path intersection to be
an end of that very path, exactly as required by wovenness.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
lemma Linkage.end_mem {p : ℕ} {ends : Fin p → Bool → V}
    (Q : Linkage G ends) (i : Fin p) (b : Bool) : ends i b ∈ (Q.path i).vertices := by
  cases b
  · rw [← Q.start_eq]; exact (Q.path i).start_mem
  · rw [← Q.finish_eq]; exact (Q.path i).finish_mem

/-- A prescribed end lying on a linkage path belongs to that path's own pair. -/
lemma Linkage.endpoint_of_mem_pairEnds {p : ℕ} {ends : Fin p → Bool → V}
    (Q : Linkage G ends) (i : Fin p) {v : V}
    (hv : v ∈ (Q.path i).vertices) (hz : v ∈ pairEnds ends) :
    v = ends i false ∨ v = ends i true := by
  obtain ⟨j, hj⟩ := (mem_pairEnds_iff ends v).mp hz
  by_cases heq : i = j
  · simpa only [← heq] using hj
  · have hvj : v ∈ (Q.path j).vertices := by
      rcases hj with rfl | rfl
      · exact Q.end_mem j false
      · exact Q.end_mem j true
    exact (Set.disjoint_left.mp (Q.disjoint heq) hv hvj).elim

/-- Restoring roots to a clique model disjoint from all linkage paths
produces the exact woven realisation, including permitted root/end overlaps. -/
theorem restore_woven_roots {R : Finset V} {p : ℕ}
    {ends : Fin p → Bool → V}
    (D : RootReplacementData G R (pairEnds ends))
    (N : MinorModel G (⊤ : SimpleGraph R)) (hN : N.RootedAt D.root)
    (Q : Linkage G ends)
    (havoid : ∀ i r, Disjoint (Q.path i).vertices (N.branch r)) :
    Nonempty (WovenRealisation G R ends) := by
  classical
  have hroot_separate (i j : R) (hij : i ≠ j) : i.val ∉ N.branch j := by
    intro hi
    by_cases hz : i.val ∈ pairEnds ends
    · obtain ⟨q, hq⟩ := (mem_pairEnds_iff ends i.val).mp hz
      have hpath : i.val ∈ (Q.path q).vertices := by
        rcases hq with heq | heq
        · rw [heq]; exact Q.end_mem q false
        · rw [heq]; exact Q.end_mem q true
      exact Set.disjoint_left.mp (havoid q j) hpath hi
    · have hown : i.val ∈ N.branch i := by
        rw [← D.unchanged i hz]
        exact hN i
      exact Set.disjoint_left.mp (N.disjoint hij) hown hi
  let M : MinorModel G (⊤ : SimpleGraph R) :=
    { branch r := insert r.val (N.branch r)
      connected := by
        intro r
        rcases D.step r with heq | hadj
        · have hmem : r.val ∈ N.branch r := heq ▸ hN r
          change (G.induce (insert r.val (N.branch r))).Connected
          rw [Set.insert_eq_of_mem hmem]
          exact N.connected r
        · have hc := SimpleGraph.induce_union_connected (N.connected r).preconnected
            (SimpleGraph.induce_pair_connected_of_adj hadj).preconnected
            (show (N.branch r ∩ {r.val, D.root r}).Nonempty from
              ⟨D.root r, hN r, by simp⟩)
          have heq : N.branch r ∪ {r.val, D.root r} = insert r.val (N.branch r) := by
            ext v
            simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
            constructor
            · rintro (hv | hv | hv)
              · exact Or.inr hv
              · exact Or.inl hv
              · exact Or.inr (hv ▸ hN r)
            · rintro (hv | hv)
              · exact Or.inr (Or.inl hv)
              · exact Or.inl hv
          rwa [heq] at hc
      disjoint := by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro v hvi hvj
        rcases hvi with heq | hvi
        · subst v
          rcases hvj with heq | hvj
          · exact hij (Subtype.ext heq)
          · exact hroot_separate i j hij hvj
        · rcases hvj with heq | hvj
          · subst v
            exact hroot_separate j i hij.symm hvi
          · exact Set.disjoint_left.mp (N.disjoint hij) hvi hvj
      adjacent := by
        intro i j hij
        obtain ⟨x, hx, y, hy, hxy⟩ := N.adjacent i j hij
        exact ⟨x, Or.inr hx, y, Or.inr hy, hxy⟩ }
  refine ⟨{
    model := M
    rooted := fun r => Or.inl rfl
    linkage := Q
    intersection := ?_ }⟩
  intro i v hv ⟨r, hr⟩
  change v = r.val ∨ v ∈ N.branch r at hr
  rcases hr with heq | hr
  · subst v
    have hz : r.val ∈ pairEnds ends := by
      by_contra hn
      have hmem : r.val ∈ N.branch r := by rw [← D.unchanged r hn]; exact hN r
      exact Set.disjoint_left.mp (havoid i r) hv hmem
    exact ⟨r.property, Q.endpoint_of_mem_pairEnds i hv hz⟩
  · exact (Set.disjoint_left.mp (havoid i r) hv hr).elim

end HadwigerConstant.Graph
