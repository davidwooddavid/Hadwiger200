import HadwigerConstant.Graph.FractionalChromaticNumber
import HadwigerConstant.Graph.IndependentSetThinning
import HadwigerConstant.Graph.IndependentSetPartition
import HadwigerConstant.Graph.IndependentSetNormalization
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Small independent sets with exact marginals

This is the full proof of paper Lemma `sg:sampling` (Lemma 5.3). The manuscript
credits the splitting argument to Liu and Luo, Lemma 4.1. The construction first
thins to exact marginals, then partitions nonempty sampled independent sets,
retains the original empty-set mass, adds an empty-set deficit, and normalizes.
All parameters are real, as in the manuscript. The last theorem gives the
statement as a genuine mathlib PMF with an explicit support bound.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Paper `sg:sampling`: bounded independent sets and exactly equal vertex
probabilities, expressed by finite real probability masses. -/
theorem exists_bounded_distribution_exact_marginals
    (n r K : ℝ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hcard : (Fintype.card V : ℝ) ≤ n) (hχ : fractionalChromaticNumber G ≤ r) :
    ∃ p : IndependentSetDistribution G,
      (∀ I : Finset V, p.weights.weight I ≠ 0 → I.card ≤ Nat.ceil (K * n / r)) ∧
      ∀ x, p.marginal x = 1 / ((1 + 1 / K) * r) := by
  have hnpos : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  obtain ⟨p, hp⟩ := (fractionalChromaticNumber_le_iff_distribution G r hrpos).mp hχ
  obtain ⟨q, hq⟩ := exists_distribution_exact_marginals p (1 / r)
    (one_div_pos.mpr hrpos) hp
  let σ : ℕ := Nat.ceil (K * n / r)
  have hσ : 0 < σ := Nat.ceil_pos.mpr (div_pos (mul_pos hKpos hnpos) hrpos)
  have hσpos : (0 : ℝ) < σ := Nat.cast_pos.mpr hσ
  have hσr : K * n ≤ r * (σ : ℝ) := by
    have hceil : K * n / r ≤ (σ : ℝ) := Nat.le_ceil _
    simpa only [mul_comm] using (div_le_iff₀ hrpos).mp hceil
  have hratio : ((Fintype.card V : ℝ) / r) / (σ : ℝ) ≤ 1 / K := by
    rw [div_div]
    apply (div_le_div_iff₀ (mul_pos hrpos hσpos) hKpos).mpr
    have hKn := mul_le_mul_of_nonneg_left hcard hKpos.le
    nlinarith
  have hsize : (∑ I : Finset V, (I.card : ℝ) * q.weights.weight I) =
      (Fintype.card V : ℝ) / r := by
    rw [q.sum_card_eq_of_marginals (1 / r) hq]
    ring
  let w : IndependentSetWeights G := q.splitBounded σ hσ
  let β : ℝ := 1 + 1 / K
  have hβ : 0 < β := by dsimp [β]; positivity
  have htotal : w.total ≤ β := by
    calc
      w.total ≤ 1 + ((Fintype.card V : ℝ) / r) / (σ : ℝ) := by
        simpa only [w, hsize] using q.splitBounded_total_le σ hσ
      _ ≤ β := add_le_add le_rfl hratio
  refine ⟨w.normalizeWithEmpty β hβ htotal, ?_, ?_⟩
  · intro I hI
    by_contra hlarge
    have hIzero := w.normalizeWithEmpty_off_large β hβ htotal σ
      (q.splitBounded_off_large σ hσ) I (Nat.lt_of_not_ge hlarge)
    exact hI hIzero
  · intro x
    rw [IndependentSetWeights.normalizeWithEmpty_marginal]
    change (q.splitBounded σ hσ).marginal x / β = _
    rw [q.splitBounded_marginal σ hσ x, hq x]
    dsimp [β]
    rw [div_div]
    congr 1
    ring

/-- Paper `sg:sampling`: a genuine probability distribution supported on
independent sets of size at most `ceil(Kn/r)`, with exact membership probabilities. -/
theorem exists_bounded_pmf_exact_marginals
    (n r K : ℝ) (hn : 1 ≤ n) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hcard : (Fintype.card V : ℝ) ≤ n) (hχ : fractionalChromaticNumber G ≤ r) :
    ∃ p : PMF (Finset V),
      (∀ I ∈ p.support, G.IsIndepSet (I : Set V) ∧ I.card ≤ Nat.ceil (K * n / r)) ∧
      ∀ x, (p.toOuterMeasure {I : Finset V | x ∈ I}).toReal =
        1 / ((1 + 1 / K) * r) := by
  obtain ⟨p, hsize, hp⟩ := exists_bounded_distribution_exact_marginals n r K hn hr hK hcard hχ
  refine ⟨p.toPMF, ?_, ?_⟩
  · intro I hI
    have hnonzero : p.weights.weight I ≠ 0 := by
      intro hzero
      have hpzero : p.toPMF I = 0 := by rw [p.toPMF_apply, hzero]; simp
      exact (p.toPMF.mem_support_iff I).mp hI hpzero
    refine ⟨?_, hsize I hnonzero⟩
    by_contra hindependent
    exact hnonzero (p.weights.off_independent I hindependent)
  · intro x
    rw [p.toPMF_membership_toReal, hp x]

end

end HadwigerConstant.Graph
