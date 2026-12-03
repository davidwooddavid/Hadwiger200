import HadwigerConstant.Probability.IIDFailure
import HadwigerConstant.Probability.UniformSubsetEvent
import HadwigerConstant.Probability.FiniteUnion

/-! # The actual random dominating set in the cut-test construction -/

namespace HadwigerConstant.SmallGraphs
open Probability
open scoped Classical BigOperators
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The exact sample count in paper sg:cut-tests. -/
def cutSampleCount (n k : ℝ) : ℕ := Nat.ceil (10 * (n / k) * Real.log (2 * n))

omit [Fintype V] in
/-- The source samples independently and uniformly inside A. The selected
vertices are retained as an actual set R, with repetitions discarded. -/
theorem exists_small_dominating_set (G : SimpleGraph V) (A : Finset V) (hA : A.Nonempty)
    {n k : ℝ} (hk : 0 < k) (hn : (A.card : ℝ) ≤ n)
    (hdeg : ∀ v ∈ A, (68 / 100 : ℝ) * k < ((A.filter (G.Adj v)).card : ℝ)) :
    ∃ R ⊆ A, R.card ≤ cutSampleCount n k ∧
      ∀ v ∈ A, ∃ r ∈ R, G.Adj v r := by
  have ha0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hn0 : 0 < n := ha0.trans_le hn
  have hn1 : 1 ≤ n := by
    have ha1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hA.card_pos
    exact ha1.trans hn
  have hlog0 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  let s := cutSampleCount n k
  let p := finiteUniform A (by simpa only [Fintype.card_coe] using hA.card_pos)
  let P := productPMF (fun _ : Fin s => p)
  let Good : A → (Fin s → A) → Prop := fun v x => ∃ i, G.Adj v.val (x i).val
  have hEach (v : A) : (P.toOuterMeasure {x | ¬ Good v x}).toReal ≤
      Real.exp (-(34 / 5 : ℝ) * Real.log (2 * n)) := by
    let S : Set A := Subtype.val ⁻¹' {a | G.Adj v.val a}
    have hpi : (68 / 100 : ℝ) * k / n ≤ eventProbability p S := by
      rw [finiteUniform_subtype_event A hA {a | G.Adj v.val a}]
      apply div_le_div₀ (by exact_mod_cast Nat.zero_le (A.filter (G.Adj v.val)).card)
        (hdeg v.val v.property).le ha0 hn
    have hs : 10 * (n / k) * Real.log (2 * n) ≤ (s : ℝ) := Nat.le_ceil _
    have hprod : (34 / 5 : ℝ) * Real.log (2 * n) ≤ eventProbability p S * s := by
      calc
        _ = ((68 / 100 : ℝ) * k / n) * (10 * (n / k) * Real.log (2 * n)) := by
          field_simp [hn0.ne', hk.ne']
          ring
        _ ≤ _ := mul_le_mul hpi hs (by positivity) (eventProbability_nonneg p S)
    have ht := iid_avoid_probability_le_exp (I := Fin s) p S
    rw [Fintype.card_fin] at ht
    have he : {x : Fin s → A | ¬ Good v x} = {x | ∀ i, x i ∉ S} := by
      ext x
      simp only [Set.mem_setOf_eq, Good, S, Set.mem_preimage, not_exists]
    rw [he]
    exact ht.trans (Real.exp_le_exp.mpr (by linarith))
  have hSum : (∑ v : A, (P.toOuterMeasure {x | ¬ Good v x}).toReal) < 1 := by
    have hlog : Real.exp (-(34 / 5 : ℝ) * Real.log (2 * n)) ≤ Real.exp (-Real.log (2 * n)) := by
      apply Real.exp_le_exp.mpr
      linarith
    have hExp : Real.exp (-Real.log (2 * n)) = 1 / (2 * n) := by
      rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 * n)]
      exact one_div (2 * n) |>.symm
    have hTotal : (A.card : ℝ) * Real.exp (-(34 / 5 : ℝ) * Real.log (2 * n)) ≤ (1 / 2 : ℝ) := by
      calc
        _ ≤ n * (1 / (2 * n)) := mul_le_mul hn (hlog.trans_eq hExp) (Real.exp_pos _).le hn0.le
        _ = _ := by field_simp
    have hBound := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset A)) => hEach v)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hBound
    linarith
  obtain ⟨x, _, hx⟩ := exists_support_forall_of_sum_failure_lt_one P Good hSum
  let R := Finset.univ.image (fun i => (x i).val)
  refine ⟨R, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact (x i).property
  · change R.card ≤ s
    exact (Finset.card_image_le).trans (by simp)
  · intro v hv
    obtain ⟨i, hi⟩ := hx ⟨v, hv⟩
    exact ⟨(x i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

end
end HadwigerConstant.SmallGraphs
