import HadwigerConstant.SmallGraphs.CrossMatchingConnectivity
import HadwigerConstant.SmallGraphs.DominatingSampling
import HadwigerConstant.Arithmetic.SmallSubsetCount

/-! # The actual finite family of cross-cut matching tests -/

namespace HadwigerConstant.SmallGraphs
open Graph
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def neighbourhoodUnion (G : SimpleGraph V) (R : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∃ r ∈ R, G.Adj r v)

def AdmissibleCut (G : SimpleGraph V) (k : ℕ) (R : Finset V) : Prop :=
  2 * (k : ℝ) / 3 < (neighbourhoodUnion G R).card ∧
    2 * (k : ℝ) / 3 < (Finset.univ \ neighbourhoodUnion G R).card

abbrev CutTestIndex (G : SimpleGraph V) (k : ℕ) (n : ℝ) :=
  {R : Finset V // R.card ≤ cutSampleCount n k ∧ AdmissibleCut G k R}

/-- Before sampling, select one actual matching for each admissible R. -/
noncomputable def cutTestMatching (G : SimpleGraph V) {k : ℕ} (hG : VertexConnected G k)
    (n : ℝ) (r : CutTestIndex G k n) : Finset (V × V) :=
  (cut_cross_matching G hG (neighbourhoodUnion G r.val) r.property.2.1 r.property.2.2).choose

lemma cutTestMatching_spec (G : SimpleGraph V) {k : ℕ} (hG : VertexConnected G k)
    (n : ℝ) (r : CutTestIndex G k n) :
    IsCrossMatching G (neighbourhoodUnion G r.val) (cutTestMatching G hG n r) ∧
      (cutTestMatching G hG n r).card = k / 3 :=
  (cut_cross_matching G hG (neighbourhoodUnion G r.val) r.property.2.1 r.property.2.2).choose_spec

lemma cutTestMatching_ends_le (G : SimpleGraph V) {k : ℕ} (hG : VertexConnected G k)
    (n : ℝ) (r : CutTestIndex G k n) :
    ((matchingEnds (cutTestMatching G hG n r)).card : ℝ) ≤ 2 * (k : ℝ) / 3 := by
  rw [(cutTestMatching_spec G hG n r).1.ends_card, (cutTestMatching_spec G hG n r).2]
  have hdiv : (k / 3) * 3 ≤ k := Nat.div_mul_le_self k 3
  have hreal : ((k / 3 : ℕ) : ℝ) * 3 ≤ (k : ℝ) := by exact_mod_cast hdiv
  push_cast
  linarith

/-- The actual index family is no larger than the source's family bound. -/
theorem cutTestIndex_card_le (G : SimpleGraph V) (k : ℕ) {n : ℝ}
    (hn : (Fintype.card V : ℝ) ≤ n) :
    (Fintype.card (CutTestIndex G k n) : ℝ) ≤ (n + 1) ^ (cutSampleCount n k + 1) := by
  let f : CutTestIndex G k n → {R : Finset V // R.card ≤ cutSampleCount n k} :=
    fun r => ⟨r.val, r.property.1⟩
  have hf : Function.Injective f := by
    intro a b he
    exact Subtype.ext (congrArg (fun r : {R : Finset V // R.card ≤ cutSampleCount n k} => r.val) he)
  have hCard := Fintype.card_le_of_injective f hf
  have hBound := Arithmetic.SmallSubsetCount.small_subsets_card_le (V := V) (cutSampleCount n k)
  have hNat : Fintype.card (CutTestIndex G k n) ≤ (Fintype.card V + 1) ^ cutSampleCount n k := by
    apply hCard.trans
    simpa only [Fintype.card_subtype] using hBound
  have hReal : (Fintype.card (CutTestIndex G k n) : ℝ) ≤
      ((Fintype.card V : ℝ) + 1) ^ cutSampleCount n k := by exact_mod_cast hNat
  have hn0 : 0 ≤ n := (Nat.cast_nonneg (Fintype.card V)).trans hn
  calc
    _ ≤ ((Fintype.card V : ℝ) + 1) ^ cutSampleCount n k := hReal
    _ ≤ (n + 1) ^ cutSampleCount n k := by gcongr
    _ ≤ (n + 1) ^ (cutSampleCount n k + 1) := by
      rw [pow_succ]
      have hp : 0 ≤ (n + 1) ^ cutSampleCount n k := by positivity
      nlinarith

end
end HadwigerConstant.SmallGraphs
