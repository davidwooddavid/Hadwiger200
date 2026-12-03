import HadwigerConstant.SmallGraphs.Survival
import HadwigerConstant.Graph.Sampling
import HadwigerConstant.Probability.FiniteUnion

/-! # The final eligible independent-set sampling round -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

/-- An exact-marginal independent-set law obtained from the actual fractional
colouring. There is no bounded-size splitting or beta loss in cleanup. -/
theorem exists_independent_pmf_exact_marginals (G : SimpleGraph V) (r : ℝ)
    (hr : 0 < r) (hχ : fractionalChromaticNumber G ≤ r) :
    ∃ p : PMF (Finset V), (∀ I ∈ p.support, G.IsIndepSet (I : Set V)) ∧
      ∀ v, (p.toOuterMeasure {I | v ∈ I}).toReal = 1/r := by
  obtain ⟨p, hp⟩ := (fractionalChromaticNumber_le_iff_distribution G r hr).mp hχ
  obtain ⟨q, hq⟩ := exists_distribution_exact_marginals p (1/r) (one_div_pos.mpr hr) hp
  refine ⟨q.toPMF, ?_, ?_⟩
  · intro I hI
    by_contra hind
    have hw := q.weights.off_independent I hind
    have hz : q.toPMF I = 0 := by rw [q.toPMF_apply, hw]; simp
    exact (q.toPMF.mem_support_iff I).mp hI hz
  · intro v
    rw [q.toPMF_membership_toReal, hq v]

/-- The cleanup argument with its literal eligible samples. A union bound
over vertices supplies original independent sets that remove every vertex. -/
theorem exists_cleanup_cover (G : SimpleGraph V) {N : ℕ} (r φ : ℝ)
    (hr : 1 ≤ r) (hφ : 0 < φ) (hχ : fractionalChromaticNumber G ≤ r)
    (E : Fin N → Finset V) (hcover : ∀ v, (N : ℝ)/φ ≤ eligibleCount E v)
    (hfailure : (Fintype.card V : ℝ)*Real.exp (-(1/r*(N : ℝ)/φ)) < 1) :
    ∃ I : Fin N → Finset V, (∀ k, G.IsIndepSet (I k : Set V)) ∧
      ∀ v, ∃ k, v ∈ I k ∩ E k := by
  have hr0 : 0 < r := by linarith
  obtain ⟨p, hp, hmarginal⟩ := exists_independent_pmf_exact_marginals G r hr0 hχ
  have hs1 : 1/r ≤ 1 := (div_le_one hr0).mpr hr
  let Good (v : V) (a : CopySamples p N) := v ∉ copySurviving E a
  have hv (v : V) : ((copyLaw p N).toOuterMeasure {a | ¬ Good v a}).toReal ≤
      Real.exp (-(1/r*(N : ℝ)/φ)) := by
    have h := survivingCopy_probability_le_exp p E v (1/r) φ
      (one_div_nonneg.mpr hr0.le) hs1 hφ (hmarginal v) (hcover v)
    change ((copyLaw p N).toOuterMeasure {a | ¬ v ∉ copySurviving E a}).toReal ≤ _
    change (((copyLaw p N).map (copySurviving E)).toOuterMeasure {W | v ∈ W}).toReal ≤ _ at h
    rw [PMF.toOuterMeasure_map_apply] at h
    have hset : {a : CopySamples p N | ¬ v ∉ copySurviving E a} =
        copySurviving E ⁻¹' {W | v ∈ W} := by ext a; simp
    rw [hset]
    calc
      _ ≤ Real.exp (-(1/r)*(N : ℝ)/φ) := h
      _ = _ := by congr 1; ring
  have hsum : (∑ v : V, ((copyLaw p N).toOuterMeasure {a | ¬ Good v a}).toReal) < 1 := by
    calc
      _ ≤ ∑ _v : V, Real.exp (-(1/r*(N : ℝ)/φ)) := Finset.sum_le_sum (fun v _ => hv v)
      _ = (Fintype.card V : ℝ)*Real.exp (-(1/r*(N : ℝ)/φ)) := by simp
      _ < 1 := hfailure
  obtain ⟨a, _, ha⟩ := exists_support_forall_of_sum_failure_lt_one (copyLaw p N) Good hsum
  refine ⟨(fun k => (a k).val), (fun k => hp _ (a k).property), ?_⟩
  intro v
  have hnot : v ∉ survivingSet E (fun k => (a k).val) := ha v
  rw [survivingSet, Finset.mem_compl, not_not] at hnot
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hnot
  exact ⟨k, hk⟩

end
end HadwigerConstant.SmallGraphs
