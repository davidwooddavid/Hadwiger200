import HadwigerConstant.IntermediateDensity.PartitionParameters
import HadwigerConstant.Graph.ClosedNeighbourhood

/-!
# Degree and common-neighbour means for the actual partition experiment

The conditional degree mean has the precise factor(N-1)/(n-1) from the
manuscript. The two neighbourhoods also give the actual27t-2 marked
common neighbours required by the complementary sample.
-/

set_option autoImplicit false
namespace HadwigerConstant.IntermediateDensity
open Graph Arithmetic.IntermediateDensity
open scoped Classical
universe u

theorem conditional_degree_mean_margin (r : Arithmetic.IntermediateDensityRow)
    (n t N d : ℝ) (ht : 1000 ≤ t) (hn : 27 * t ≤ n)
    (hupper : n ≤ 90 * t + 2) (hr : rowRange r n t)
    (hNlow : (4 / 5 : ℝ) * n ≤ N) (hNhigh : N ≤ n)
    (hd : (n + 27 * t - 2) / 2 ≤ d) :
    (rowP r + 1 / 250) * N < d * (N - 1) / (n - 1) := by
  let A := (n + 27 * t) / 2
  have hn1 : 1 < n := by linarith
  have hN1 : 1 < N := by linarith
  have hA : A ≤ n := by dsimp [A]; linarith
  have hAmul := mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr hNhigh)
  have hpositive := mul_nonneg (show 0 ≤ n - 1 by linarith) (show 0 ≤ 2 * N - n by linarith)
  have hcomparison : (A - 2) * N * (n - 1) ≤ (A - 1) * (N - 1) * n := by
    nlinarith only [hAmul, hpositive]
  have hdA : A - 1 ≤ d := by dsimp [A]; linarith
  have hdProduct := mul_le_mul_of_nonneg_right hdA
    (show 0 ≤ (N - 1) * n by positivity)
  have hratio : (A - 2) * N / n ≤ d * (N - 1) / (n - 1) := by
    apply (div_le_div_iff₀ (by linarith : 0 < n) (by linarith : 0 < n - 1)).mpr
    nlinarith only [hcomparison, hdProduct]
  have hrow := row_degree_mean_margin r n t ht hn hupper hr
  have hrowProduct := mul_lt_mul_of_pos_right hrow (by linarith : 0 < N)
  have hstrict : (rowP r + 1 / 250) * N < (A - 2) * N / n := by
    apply (lt_div_iff₀ (by linarith : 0 < n)).mpr
    dsimp only [A]
    nlinarith only [hrowProduct]
  exact hstrict.trans_le hratio

theorem common_neighbour_card_lower {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (t : ℕ)
    (hdegree : ∀ v, ((Fintype.card V : ℝ) + 27 * t - 2) / 2 ≤ (G.degree v : ℝ))
    (v w : V) :
    27 * (t : ℝ) - 2 ≤ (commonNeighbours G v w).card := by
  have hcount := Finset.card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have hcountR : ((G.neighborFinset v ∪ G.neighborFinset w).card : ℝ) +
      (commonNeighbours G v w).card = G.degree v + G.degree w := by
    simpa only [commonNeighbours, SimpleGraph.card_neighborFinset_eq_degree,
      Nat.cast_add] using congrArg (fun k : ℕ => (k : ℝ)) hcount
  have hcard : ((G.neighborFinset v ∪ G.neighborFinset w).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ (G.neighborFinset v ∪ G.neighborFinset w)
  have hv := hdegree v
  have hw := hdegree w
  linarith

end HadwigerConstant.IntermediateDensity
