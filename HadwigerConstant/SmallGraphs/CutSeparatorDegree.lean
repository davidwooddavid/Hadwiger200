import HadwigerConstant.Extraction.Separator

/-! # The exact internal degree inequality in a surviving small cut -/

namespace HadwigerConstant.SmallGraphs
open Graph Extraction
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Neighbours remaining in the original graph after U is deleted. -/
def outsideNeighbours (G : SimpleGraph V) (U : Finset V) (v : V) : Finset V :=
  (Finset.univ \ U).filter (G.Adj v)

lemma split_left_degree_bound {U : Finset V} (S : VertexSplit G (Finset.univ \ U))
    {v : V} (hv : v ∈ S.left) :
    (outsideNeighbours G U v).card ≤ (S.left.filter (G.Adj v)).card + S.cut.card := by
  have hsub : outsideNeighbours G U v ⊆ S.left.filter (G.Adj v) ∪ S.cut := by
    intro x hx
    obtain ⟨hxdom, hvx⟩ := Finset.mem_filter.mp hx
    rw [← S.cover] at hxdom
    rcases Finset.mem_union.mp hxdom with hlr | hxcut
    · rcases Finset.mem_union.mp hlr with hxleft | hxright
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxleft, hvx⟩)
      · exact (S.no_cross v hv x hxright hvx).elim
    · exact Finset.mem_union_right _ hxcut
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma split_right_degree_bound {U : Finset V} (S : VertexSplit G (Finset.univ \ U))
    {v : V} (hv : v ∈ S.right) :
    (outsideNeighbours G U v).card ≤ (S.right.filter (G.Adj v)).card + S.cut.card := by
  have hsub : outsideNeighbours G U v ⊆ S.right.filter (G.Adj v) ∪ S.cut := by
    intro x hx
    obtain ⟨hxdom, hvx⟩ := Finset.mem_filter.mp hx
    rw [← S.cover] at hxdom
    rcases Finset.mem_union.mp hxdom with hlr | hxcut
    · rcases Finset.mem_union.mp hlr with hxleft | hxright
      · exact (S.no_cross x hxleft v hv hvx.symm).elim
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxright, hvx⟩)
    · exact Finset.mem_union_right _ hxcut
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The retained0.88k neighbours and a separator smaller than floor(k/5)
leave strictly more than0.68k neighbours on each side. -/
theorem split_internal_degrees {k : ℕ} {U : Finset V}
    (S : VertexSplit G (Finset.univ \ U)) (hcut : S.cut.card < k / 5)
    (hdegree : ∀ v, (88 / 100 : ℝ) * k ≤ (outsideNeighbours G U v).card) :
    (∀ v ∈ S.left, (68 / 100 : ℝ) * k < ((S.left.filter (G.Adj v)).card : ℝ)) ∧
    (∀ v ∈ S.right, (68 / 100 : ℝ) * k < ((S.right.filter (G.Adj v)).card : ℝ)) := by
  have hc : (S.cut.card : ℝ) < (k : ℝ) / 5 := by
    have hbound : S.cut.card * 5 < k := by omega
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    exact_mod_cast hbound
  constructor
  · intro v hv
    have h := split_left_degree_bound S hv
    have hR : (outsideNeighbours G U v).card ≤
        ((S.left.filter (G.Adj v)).card : ℝ) + S.cut.card := by exact_mod_cast h
    linarith [hdegree v]
  · intro v hv
    have h := split_right_degree_bound S hv
    have hR : (outsideNeighbours G U v).card ≤
        ((S.right.filter (G.Adj v)).card : ℝ) + S.cut.card := by exact_mod_cast h
    linarith [hdegree v]

end
end HadwigerConstant.SmallGraphs
