import HadwigerConstant.SmallGraphs.CutTestFamily
import HadwigerConstant.SmallGraphs.CutSeparatorDegree

/-! # A surviving small separator yields one of the fixed cut tests -/

namespace HadwigerConstant.SmallGraphs
open Graph Extraction
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Uniform sampling inside the first side yields an admissible test R
whose neighbourhood contains that side and avoids the other side. -/
theorem split_cut_test_witness {k : ℕ} (hk : 0 < k) {n : ℝ}
    (hn : (Fintype.card V : ℝ) ≤ n) {U : Finset V}
    (S : VertexSplit G (Finset.univ \ U)) (hcut : S.cut.card < k / 5)
    (hdegree : ∀ v, (88 / 100 : ℝ) * k ≤ (outsideNeighbours G U v).card) :
    ∃ r : CutTestIndex G k n, S.left ⊆ neighbourhoodUnion G r.val ∧
      Disjoint S.right (neighbourhoodUnion G r.val) := by
  have hdegs := split_internal_degrees S hcut hdegree
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hLeftLarge : 2 * (k : ℝ) / 3 < S.left.card := by
    obtain ⟨v, hv⟩ := S.left_nonempty
    have hd := hdegs.1 v hv
    have hb : ((S.left.filter (G.Adj v)).card : ℝ) ≤ S.left.card := by
      exact_mod_cast Finset.card_filter_le S.left (G.Adj v)
    linarith
  have hRightLarge : 2 * (k : ℝ) / 3 < S.right.card := by
    obtain ⟨v, hv⟩ := S.right_nonempty
    have hd := hdegs.2 v hv
    have hb : ((S.right.filter (G.Adj v)).card : ℝ) ≤ S.right.card := by
      exact_mod_cast Finset.card_filter_le S.right (G.Adj v)
    linarith
  have hAn : (S.left.card : ℝ) ≤ n := by
    apply (show (S.left.card : ℝ) ≤ Fintype.card V by exact_mod_cast Finset.card_le_univ S.left).trans hn
  obtain ⟨R, hRA, hRcard, hDom⟩ := exists_small_dominating_set G S.left S.left_nonempty
    hk0 hAn hdegs.1
  have hAB : S.left ⊆ neighbourhoodUnion G R := by
    intro v hv
    obtain ⟨r, hr, hvr⟩ := hDom v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, hr, hvr.symm⟩
  have hBD : Disjoint S.right (neighbourhoodUnion G R) := by
    apply Finset.disjoint_left.mpr
    intro v hv hB
    obtain ⟨r, hr, hrv⟩ := (Finset.mem_filter.mp hB).2
    exact S.no_cross r (hRA hr) v hv hrv
  have hValid : AdmissibleCut G k R := by
    constructor
    · exact hLeftLarge.trans_le (by exact_mod_cast Finset.card_le_card hAB)
    · have hsub : S.right ⊆ Finset.univ \ neighbourhoodUnion G R := by
        intro v hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hb => Finset.disjoint_left.mp hBD hv hb⟩
      exact hRightLarge.trans_le (by exact_mod_cast Finset.card_le_card hsub)
  exact ⟨⟨R, hRcard, hValid⟩, hAB, hBD⟩

/-- A crossing edge of the selected matching must meet U or the actual
small separator. Both endpoints outside these sets would join the sides. -/
theorem split_test_edge_cover {k : ℕ} (hG : VertexConnected G k) (n : ℝ)
    {U : Finset V} (S : VertexSplit G (Finset.univ \ U)) (r : CutTestIndex G k n)
    (hLeft : S.left ⊆ neighbourhoodUnion G r.val)
    (hRight : Disjoint S.right (neighbourhoodUnion G r.val)) :
    ∀ e ∈ cutTestMatching G hG n r, e.1 ∈ U ∪ S.cut ∨ e.2 ∈ U ∪ S.cut := by
  intro e he
  have hEdge := (cutTestMatching_spec G hG n r).1.2 e he
  by_contra! hbad
  have hxU : e.1 ∉ U := fun h => hbad.1 (Finset.mem_union_left _ h)
  have hyU : e.2 ∉ U := fun h => hbad.2 (Finset.mem_union_left _ h)
  have hxZ : e.1 ∉ S.cut := fun h => hbad.1 (Finset.mem_union_right _ h)
  have hyZ : e.2 ∉ S.cut := fun h => hbad.2 (Finset.mem_union_right _ h)
  have side {v : V} (hvU : v ∉ U) (hvZ : v ∉ S.cut) : v ∈ S.left ∨ v ∈ S.right := by
    have hv : v ∈ (S.left ∪ S.right) ∪ S.cut := by
      rw [S.cover]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union.mp h
    · exact (hvZ h).elim
  have hxA : e.1 ∈ S.left := by
    rcases side hxU hxZ with h | h
    · exact h
    · exact (Finset.disjoint_left.mp hRight h hEdge.1).elim
  have hyB : e.2 ∈ S.right := by
    rcases side hyU hyZ with h | h
    · exact (hEdge.2.1 (hLeft h)).elim
    · exact h
  exact S.no_cross e.1 hxA e.2 hyB hEdge.2.2

end
end HadwigerConstant.SmallGraphs
