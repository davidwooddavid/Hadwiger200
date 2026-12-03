import HadwigerConstant.Linkage.CommonNeighbourCounts
import HadwigerConstant.Combinatorics.DistinctRepresentatives
import HadwigerConstant.Graph.Linkedness
import HadwigerConstant.Graph.Woven

/-!
# The actual length-two linkage in Thomas--Wollan Lemma3.1

Every unresolved pair receives a different actual common neighbour
outside all terminals. Adjacent pairs use their actual edge. The resulting
walks are pruned to simple paths on those same three-vertex supports.
-/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma one_edge_path {s t : V} (h : G.Adj s t) :
    ∃ p : GraphPath G, p.start = s ∧ p.finish = t ∧ p.length ≤ 2 ∧
      ∀ v ∈ p.vertices, v = s ∨ v = t := by
  let w : G.Walk s t := .cons h .nil
  refine ⟨GraphPath.ofWalk w, rfl, rfl, ?_, ?_⟩
  · exact (GraphPath.ofWalk_length_le w).trans (by simp [w])
  · intro v hv
    have hmem := GraphPath.ofWalk_vertices_subset w hv
    change v ∈ w.support at hmem
    simpa [w] using hmem

omit [Fintype V] [DecidableEq V] in
lemma two_edge_path {s t v : V} (hsv : G.Adj s v) (hvt : G.Adj v t) :
    ∃ p : GraphPath G, p.start = s ∧ p.finish = t ∧ p.length ≤ 2 ∧
      ∀ x ∈ p.vertices, x = s ∨ x = t ∨ x = v := by
  let w : G.Walk s t := .cons hsv (.cons hvt .nil)
  refine ⟨GraphPath.ofWalk w, rfl, rfl, GraphPath.ofWalk_length_le w, ?_⟩
  intro x hx
  have hmem := GraphPath.ofWalk_vertices_subset w hx
  change x ∈ w.support at hmem
  simp [w] at hmem
  tauto

/-- Source Lemma3.1's actual short linkage for any prescribed injective
pair family, using its exact common-neighbour count. -/
theorem short_linkage {k : ℕ} (ends : Fin k → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends))
    (hdegree : Fintype.card V + 3 * k ≤ 2 * G.minDegree + 4) :
    ∃ Q : Graph.Linkage G ends, ∀ i, (Q.path i).length ≤ 2 := by
  let X := pairEnds ends
  have hX : X.card ≤ 2 * k := pairEnds_card_le ends
  have hend (i j : Fin k) (b c : Bool) (hij : i ≠ j) : ends i b ≠ ends j c := by
    intro heq
    exact hij (congrArg Prod.fst (@hinj (i, b) (j, c) heq))
  let I := {i : Fin k // ¬ G.Adj (ends i false) (ends i true)}
  let C (i : I) := (commonNeighbours G (ends i.val false) (ends i.val true)) \ X
  have hC : ∀ i, Fintype.card I ≤ (C i).card := by
    intro i
    have hi : ends i.val false ≠ ends i.val true := by
      intro heq
      have hbool : false = true := congrArg Prod.snd (@hinj (i.val, false) (i.val, true) heq)
      cases hbool
    have hm := common_outside_many k X hX hdegree (ends i.val false) (ends i.val true) hi
      (left_mem_pairEnds ends i.val) (right_mem_pairEnds ends i.val) i.property
    have hc : Fintype.card I ≤ Fintype.card (Fin k) := Fintype.card_subtype_le _
    rw [Fintype.card_fin] at hc
    exact hc.trans hm
  obtain ⟨f, hfi, hf⟩ := Combinatorics.distinct_representatives C hC
  have hfresh (i : I) : f i ∉ X := (Finset.mem_sdiff.mp (hf i)).2
  have hpath (i : Fin k) : ∃ p : GraphPath G,
      p.start = ends i false ∧ p.finish = ends i true ∧ p.length ≤ 2 ∧
      ∀ v ∈ p.vertices, v = ends i false ∨ v = ends i true ∨ ∃ j : I, j.val = i ∧ v = f j := by
    by_cases hi : G.Adj (ends i false) (ends i true)
    · obtain ⟨p, hs, ht, hl, hv⟩ := one_edge_path hi
      exact ⟨p, hs, ht, hl, fun v h => (hv v h).elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · let j : I := ⟨i, hi⟩
      have hm := (mem_commonNeighbours G _ _ _).mp (Finset.mem_sdiff.mp (hf j)).1
      obtain ⟨p, hs, ht, hl, hv⟩ := two_edge_path hm.1 hm.2.symm
      refine ⟨p, hs, ht, hl, ?_⟩
      intro v h
      rcases hv v h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, rfl, h⟩)
  choose path hstart hfinish hlength hwithin using hpath
  have hdisjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    have hi := hwithin i v hvi
    have hj := hwithin j v hvj
    rcases hi with hi | hi | ⟨ii, hii, hi⟩
    · rcases hj with hj | hj | ⟨jj, hjj, hj⟩
      · exact hend i j false false hij (hi.symm.trans hj)
      · exact hend i j false true hij (hi.symm.trans hj)
      · exact hfresh jj (hj ▸ (hi ▸ left_mem_pairEnds ends i))
    · rcases hj with hj | hj | ⟨jj, hjj, hj⟩
      · exact hend i j true false hij (hi.symm.trans hj)
      · exact hend i j true true hij (hi.symm.trans hj)
      · exact hfresh jj (hj ▸ (hi ▸ right_mem_pairEnds ends i))
    · rcases hj with hj | hj | ⟨jj, hjj, hj⟩
      · exact hfresh ii (hi ▸ (hj ▸ left_mem_pairEnds ends j))
      · exact hfresh ii (hi ▸ (hj ▸ right_mem_pairEnds ends j))
      · have heq := hfi (hi.symm.trans hj)
        exact hij (hii.symm.trans ((congrArg Subtype.val heq).trans hjj))
  exact ⟨⟨path, hstart, hfinish, hdisjoint⟩, hlength⟩

/-- Source Lemma3.1, with its necessary graph-order convention explicit. -/
theorem linked_of_minDegree {k : ℕ} (horder : 2 * k ≤ Fintype.card V)
    (hdegree : Fintype.card V + 3 * k ≤ 2 * G.minDegree + 4) : Linked G k := by
  refine ⟨horder, ?_⟩
  intro ends hinj
  obtain ⟨Q, _⟩ := short_linkage ends hinj hdegree
  exact ⟨Q⟩

end HadwigerConstant.Linkage.ThomasWollan
