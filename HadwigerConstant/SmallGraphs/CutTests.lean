import HadwigerConstant.SmallGraphs.CutTestWitness
import HadwigerConstant.SmallGraphs.CrossMatchingCover

/-! # Full deterministic cut-test lemma sg:cut-tests -/

namespace HadwigerConstant.SmallGraphs
open Graph Extraction
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The fixed literal matching family detects every surviving small cut. -/
theorem cut_tests_robust {k : ℕ} (hk : 55 ≤ k) (hG : VertexConnected G k) {n : ℝ}
    (hn : (Fintype.card V : ℝ) ≤ n) (U : Finset V)
    (hdegree : ∀ v, (88 / 100 : ℝ) * k ≤ (outsideNeighbours G U v).card)
    (hTests : ∀ r : CutTestIndex G k n,
      ((matchingEnds (cutTestMatching G hG n r) ∩ U).card : ℝ) < (k : ℝ) / 10) :
    VertexConnected (G.induce ((Finset.univ \ U : Finset V) : Set V)) (k / 5) := by
  have hk0 : 0 < k := by omega
  have hkR : (55 : ℝ) ≤ k := by exact_mod_cast hk
  have horder : k / 5 < (Finset.univ \ U : Finset V).card := by
    haveI : Nonempty V := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le k) hG.1)
    let v : V := Classical.choice inferInstance
    have hcard : (outsideNeighbours G U v).card ≤ (Finset.univ \ U : Finset V).card :=
      Finset.card_filter_le _ _
    have hcardR : ((outsideNeighbours G U v).card : ℝ) ≤ (Finset.univ \ U : Finset V).card := by
      exact_mod_cast hcard
    have hfloor : ((k / 5 : ℕ) : ℝ) ≤ (k : ℝ) / 5 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
      exact_mod_cast Nat.div_mul_le_self k 5
    have hlt : ((k / 5 : ℕ) : ℝ) < (Finset.univ \ U : Finset V).card := by
      nlinarith [hdegree v]
    exact_mod_cast hlt
  by_contra hnot
  obtain ⟨S, hcut⟩ := exists_vertexSplit (Finset.univ \ U) (k / 5) horder hnot
  obtain ⟨r, hLeft, hRight⟩ := split_cut_test_witness hk0 hn S hcut hdegree
  have hM := (cutTestMatching_spec G hG n r).1
  have hcover := split_test_edge_cover hG n S r hLeft hRight
  have hcount := hM.card_le_ends_cover U S.cut hcover
  rw [(cutTestMatching_spec G hG n r).2] at hcount
  have hcountR : ((k / 3 : ℕ) : ℝ) ≤
      ((matchingEnds (cutTestMatching G hG n r) ∩ U).card : ℝ) + S.cut.card := by
    exact_mod_cast hcount
  have hcutR : (S.cut.card : ℝ) < (k : ℝ) / 5 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5)).mpr
    exact_mod_cast (show S.cut.card * 5 < k by omega)
  have hrem : k ≤ 3 * (k / 3) + 2 := by omega
  have hremR : (k : ℝ) ≤ 3 * ((k / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hrem
  have hlarge : 3 * (k : ℝ) / 10 < ((k / 3 : ℕ) : ℝ) := by linarith
  linarith [hTests r]

/-- Paper sg:cut-tests, expressed using its canonically indexed actual
family. Every matching and every endpoint set is constructed above. -/
theorem cut_tests (G : SimpleGraph V) {k : ℕ} (hk : 55 ≤ k)
    (hG : VertexConnected G k) {n : ℝ} (hn : (Fintype.card V : ℝ) ≤ n) :
    (Fintype.card (CutTestIndex G k n) : ℝ) ≤ (n + 1) ^ (cutSampleCount n k + 1) ∧
    (∀ r : CutTestIndex G k n,
      IsCrossMatching G (neighbourhoodUnion G r.val) (cutTestMatching G hG n r) ∧
        (cutTestMatching G hG n r).card = k / 3) ∧
    ∀ U : Finset V,
      (∀ v, (88 / 100 : ℝ) * k ≤ (outsideNeighbours G U v).card) →
      (∀ r : CutTestIndex G k n,
        ((matchingEnds (cutTestMatching G hG n r) ∩ U).card : ℝ) < (k : ℝ) / 10) →
      VertexConnected (G.induce ((Finset.univ \ U : Finset V) : Set V)) (k / 5) :=
  ⟨cutTestIndex_card_le G k hn, cutTestMatching_spec G hG n,
    fun U hdegree hTests => cut_tests_robust hk hG hn U hdegree hTests⟩

end
end HadwigerConstant.SmallGraphs
