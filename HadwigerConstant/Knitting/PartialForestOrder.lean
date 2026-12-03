import HadwigerConstant.Knitting.PartialForestConnected
import HadwigerConstant.Knitting.PartialForestRealisation
import HadwigerConstant.Knitting.PartialForestConnectors
import HadwigerConstant.Paths.OutsideConnector
import HadwigerConstant.Paths.SeparatedNeighborhoods

/-!
# The minimum partial forest has order at least delta(H)-4

An assumed order gap of five gives outside neighbours at both prescribed
terminals. The actual connected remaining graph supplies a shortest
connector. The proved merge exchange forces length at least seven.
Distance levels then justify the paper's three disjoint neighbourhoods
and contradict the dense graph's order bound.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.PartialForest

open scoped Classical
open Paths

universe u v
variable {V : Type u} [Fintype V] [Nonempty V] {I : Type v} [Fintype I]
variable {G : SimpleGraph V} {groups : I → Finset V} {m a s : ℕ}

omit [Nonempty V] in
theorem order_near_minDegree (F : PartialForest G groups) (hF : F.IsMinimum G.minDegree)
    (hadm : AdmissibleFamily groups a s) (hcount : ∑ i, (groups i).card ≤ m)
    (hne : ∀ i, (groups i).Nonempty) (hnot : ¬ Nonempty (TerminalRealisation G groups))
    (hconn : (G.induce (F.remaining : Set V)).Connected)
    (horder : Fintype.card V ≤ 2 * massCoefficient m a s + 1)
    (hdelta : massCoefficient m a s - s + 1 ≤ G.minDegree) :
    G.minDegree ≤ F.order + 4 := by
  by_contra h
  have hgap : F.order + 5 ≤ G.minDegree := by omega
  obtain ⟨A, hA, B, hB, x, hx, y, hy, hAB, howner, hxy⟩ :=
    F.terminals_in_distinct_components hne hnot
  have hxA := A.tree.contains hx
  have hyB := B.tree.contains hy
  have hxF := F.component_subset A hA hxA
  have hyF := F.component_subset B hB hyB
  have hneighbor (v : V) : ∃ z, z ∉ F.vertices ∧ G.Adj v z := by
    have hnsub : ¬ G.neighborFinset v ⊆ F.vertices := by
      intro hs
      have hc := Finset.card_le_card hs
      rw [G.card_neighborFinset_eq_degree] at hc
      have hd := G.minDegree_le_degree v
      change (G.neighborFinset v).card ≤ F.order at hc
      rw [G.card_neighborFinset_eq_degree] at hc
      omega
    obtain ⟨z, hzN, hzF⟩ := Finset.not_subset.mp hnsub
    exact ⟨z, hzF, (G.mem_neighborFinset v z).mp hzN⟩
  have hremain : (F.remaining : Set V) = {v | v ∉ F.vertices} := by ext v; simp [remaining]
  rw [hremain] at hconn
  obtain ⟨p, hpx, hpy, hshort⟩ := exists_shortest_outside_connector F.vertices x y hconn
    (hneighbor x) (hneighbor y)
  let allowed : Set V := {v | v ∉ F.vertices} ∪ {x, y}
  let q := liftInducedPath p
  have hqstart : q.start = x := hpx
  have hqfinish : q.finish = y := hpy
  have hqavoid : ∀ v ∈ q.vertices, v ∈ F.vertices → v = q.start ∨ v = q.finish := by
    intro v hv hvF
    obtain ⟨z, _, rfl⟩ := liftInducedPath_vertices p ▸ hv
    rcases z.property with hz | hz
    · exact (hz hvF).elim
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      simpa only [hqstart, hqfinish] using hz
  have hqlength : q.length = p.length := GraphPath.length_mapInjective p _ _
  have hseven : 7 ≤ p.length := by
    have hs : q.start ∈ A.tree.vertices := by rw [hqstart]; exact hxA
    have hf : q.finish ∈ B.tree.vertices := by rw [hqfinish]; exact hyB
    have h := hF.connector_length_seven F hgap A B hA hB hAB howner q hs hf hqavoid
    rwa [hqlength] at h
  have hlen7 : 7 ≤ p.walk.length := hseven
  have hshortWalk : p.walk.length = (G.induce allowed).dist p.start p.finish := hshort
  have hout (n : ℕ) (hn0 : 0 < n) (hnlength : n < p.walk.length) :
      (p.walk.getVert n).val ∉ F.vertices := by
    intro hvF
    rcases (p.walk.getVert n).property with hv | hv
    · exact hv hvF
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with hv | hv
      · have heq : p.walk.getVert n = p.start := Subtype.ext (hv.trans hpx.symm)
        have hi := p.simple.getVert_injOn hnlength.le (Nat.zero_le p.walk.length) (by simpa using heq)
        omega
      · have heq : p.walk.getVert n = p.finish := Subtype.ext (hv.trans hpy.symm)
        have hi := p.simple.getVert_injOn hnlength.le (le_refl p.walk.length) (by simpa using heq)
        omega
  let u := p.walk.getVert (p.walk.length - 3)
  let w := p.walk.getVert 1
  have huF : u.val ∉ F.vertices := hout _ (by omega) (by omega)
  have hwF : w.val ∉ F.vertices := hout _ (by omega) (by omega)
  have huR : u.val ∈ F.remaining := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huF⟩
  have hwR : w.val ∈ F.remaining := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwF⟩
  have huDegree := F.remaining_degree hF hadm hcount (⟨u.val, huR⟩ : (F.remaining : Set V))
  have hwDegree := F.remaining_degree hF hadm hcount (⟨w.val, hwR⟩ : (F.remaining : Set V))
  rw [Graph.degree_induce_finset] at huDegree hwDegree
  change G.minDegree - m - a ≤ (G.neighborFinset u.val ∩ F.remaining).card at huDegree
  change G.minDegree - m - a ≤ (G.neighborFinset w.val ∩ F.remaining).card at hwDegree
  have huLevel : (G.induce allowed).dist p.start u + 3 = p.length := by
    change (G.induce allowed).dist p.start u + 3 = p.walk.length
    have hl := shortest_walk_level p.walk hshortWalk (p.walk.length - 3) (by omega)
    change (G.induce allowed).dist p.start u = p.walk.length - 3 at hl
    omega
  have hwLevel : (G.induce allowed).dist p.start w = 1 := shortest_walk_level p.walk hshortWalk 1 (by omega)
  have hpack := three_neighborhood_packing allowed F.remaining
    (fun _ hv => Or.inl (Finset.mem_sdiff.mp hv).2) p.start p.finish u w p.length hseven
    hshort.symm huLevel hwLevel
  have hyDegree := G.minDegree_le_degree p.finish.val
  dsimp [massCoefficient] at horder hdelta
  omega

assert_no_sorry order_near_minDegree
#print axioms order_near_minDegree

end HadwigerConstant.Knitting.PartialForest
