import HadwigerConstant.SmallGraphs.Allocation
import HadwigerConstant.SmallGraphs.BasicConcentration
import HadwigerConstant.Probability.TwoBlockAzuma
import HadwigerConstant.Probability.MGFBudget

/-!
# Allocation with one surviving copy held fixed

Paper `sg:concentration` fixes `W_i` and its weighting before exposing any
other sample or allocation seed. This file reconstructs exactly that family
of copies. The other original samples and vertex seeds retain their separate
product laws. Every bounded-differences hypothesis is discharged for all
sample and seed values. Transport to the original conditioned experiment and
the final stage-numerical comparison are separate steps.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The original samples in all copies other than the fixed one in `sg:concentration`. -/
abbrev OtherSampleIndex {q : ℕ} (i : Fin q) (N : ℕ) := {j : Fin q // j ≠ i} × Fin N

/-- All actual possible other-copy samples in the conditional allocation argument. -/
abbrev OtherSamples (p : PMF (Finset V)) {q : ℕ} (i : Fin q) (N : ℕ) :=
  OtherSampleIndex i N → p.support

/-- The exact independent law of all other original samples in `sg:concentration`. -/
def otherSampleLaw (p : PMF (Finset V)) {q : ℕ} (i : Fin q) (N : ℕ) :
    PMF (OtherSamples p i N) := productPMF (fun _ => onSupport p)

/-- Reconstruct all copies with the specified surviving set fixed in `sg:concentration`. -/
def fixedCopies {p : PMF (Finset V)} {q N : ℕ} (i : Fin q) (E : Fin N → Finset V)
    (fixed : Finset V) (a : OtherSamples p i N) (j : Fin q) : Finset V :=
  if h : j = i then fixed else survivingSet E (fun k => (a (⟨j, h⟩, k)).val)

/-- Every copy is unchanged outside the old/new changed sample sets while
the specified copy is held fixed, exactly as in `sg:concentration`. -/
theorem fixedCopies_mem_iff_off_changed {p : PMF (Finset V)} {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V)
    (a a' : OtherSamples p i N) (s : OtherSampleIndex i N)
    (hag : ∀ k, k ≠ s → a k = a' k) (v : V) (hv : v ∉ (a s).val ∪ (a' s).val) (j : Fin q) :
    v ∈ fixedCopies i E fixed a j ↔ v ∈ fixedCopies i E fixed a' j := by
  have hvA : v ∉ (a s).val := fun h => hv (Finset.mem_union_left _ h)
  have hvA' : v ∉ (a' s).val := fun h => hv (Finset.mem_union_right _ h)
  by_cases hji : j = i
  · simp only [fixedCopies, dif_pos hji]
  · simp only [fixedCopies, dif_neg hji, mem_survivingSet]
    have hpoint (k : Fin N) :
        v ∈ (a (⟨j, hji⟩, k)).val ↔ v ∈ (a' (⟨j, hji⟩, k)).val := by
      by_cases h : (⟨j, hji⟩, k) = s
      · rw [h]
        simp [hvA, hvA']
      · rw [hag _ h]
    simp only [hpoint]

/-- The actual allocation functional under the fixed-copy conditional law
in paper `sg:concentration`. The weighting is held fixed. -/
def conditionalAllocationWeight {p : PMF (Finset V)} {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V)
    (C : Finset (Fin q)) (w : V → ℝ) (a : OtherSamples p i N × Seeds V q) : ℝ :=
  allocationWeight C (fixedCopies i E fixed a.1) i w a.2

/-- Other-copy sample coordinates have sensitivity `2σ` under the exact
conditional allocation reconstruction in paper `sg:concentration`. -/
theorem conditionalAllocationWeight_samples_bounded {p : PMF (Finset V)} {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V) (C : Finset (Fin q))
    (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) (σ : ℕ)
    (hp : ∀ I ∈ p.support, I.card ≤ σ) (seeds : Seeds V q) :
    BoundedDifferences
      (fun a : OtherSamples p i N => conditionalAllocationWeight i E fixed C w (a, seeds))
      (fun _ => 2 * (σ : ℝ)) := by
  intro s a a' hag
  have h := allocationWeight_change_le C (fixedCopies i E fixed a) (fixedCopies i E fixed a')
    i w hw seeds ((a s).val ∪ (a' s).val)
    (fun v hv j => fixedCopies_mem_iff_off_changed i E fixed a a' s hag v hv j)
  have hcard : (((a s).val ∪ (a' s).val).card : ℝ) ≤ 2 * (σ : ℝ) := by
    have hU := Finset.card_union_le (a s).val (a' s).val
    have hA := hp _ (a s).property
    have hA' := hp _ (a' s).property
    have hb : ((a s).val ∪ (a' s).val).card ≤ 2 * σ := by omega
    exact_mod_cast hb
  exact h.trans hcard

/-- Allocation seeds have sensitivity one under the exact fixed-copy law
in paper `sg:concentration`. -/
theorem conditionalAllocationWeight_seeds_bounded {p : PMF (Finset V)} {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V) (C : Finset (Fin q))
    (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) (a : OtherSamples p i N) :
    BoundedDifferences (fun seeds : Seeds V q => conditionalAllocationWeight i E fixed C w (a, seeds))
      (fun _ => 1) := by
  intro v seeds seeds' hag
  exact allocationWeight_seed_change_le C (fixedCopies i E fixed a) i w hw seeds seeds' v hag

omit [DecidableEq V] in
/-- The exact sum of squared sensitivities of the conditional allocation law
in paper `sg:concentration`. -/
theorem conditional_allocation_squared_budget {q : ℕ} (i : Fin q) (N σ : ℕ) :
    (∑ _ : OtherSampleIndex i N, (2 * (σ : ℝ)) ^ 2) + (∑ _ : V, (1 : ℝ) ^ 2) =
      4 * (Fintype.card (OtherSampleIndex i N) : ℝ) * (σ : ℝ) ^ 2 + Fintype.card V := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_pow, mul_one]
  ring

/-- The conditional allocation tail under its exact remaining-sample/seed
product law, before the common budget and final stage comparison in `sg:concentration`. -/
theorem conditional_allocation_product_concentration {p : PMF (Finset V)} {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V) (C : Finset (Fin q))
    (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) (σ : ℕ)
    (hp : ∀ I ∈ p.support, I.card ≤ σ) (s : ℝ) (hs : 0 ≤ s) :
    ((pairPMF (otherSampleLaw p i N) (seedLaw V q)).toOuterMeasure
      {a | s ≤ |conditionalAllocationWeight i E fixed C w a -
        expect (pairPMF (otherSampleLaw p i N) (seedLaw V q))
          (conditionalAllocationWeight i E fixed C w)|}).toReal ≤
      2 * Real.exp (-s ^ 2 /
        (2 * (4 * (Fintype.card (OtherSampleIndex i N) : ℝ) * (σ : ℝ) ^ 2 + Fintype.card V))) := by
  have h := bounded_differences_pair_products_pmf
    (fun _ : OtherSampleIndex i N => onSupport p) (fun _ : V => allocationSeedLaw q)
    (conditionalAllocationWeight i E fixed C w) (fun _ => 2 * (σ : ℝ)) (fun _ => 1)
    (fun _ => by positivity) (fun _ => zero_le_one)
    (conditionalAllocationWeight_samples_bounded i E fixed C w hw σ hp)
    (conditionalAllocationWeight_seeds_bounded i E fixed C w hw) s hs
  rw [conditional_allocation_squared_budget] at h
  exact h

omit [DecidableEq V] in
/-- The common squared-sensitivity budget of paper `sg:concentration`, using
its elementary bound `|V(G)| ≤ q N σ²`. -/
theorem conditional_allocation_budget_le {q : ℕ} (i : Fin q) (N σ : ℕ)
    (horder : (Fintype.card V : ℝ) ≤ (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2) :
    4 * (Fintype.card (OtherSampleIndex i N) : ℝ) * (σ : ℝ) ^ 2 + Fintype.card V ≤
      5 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2 := by
  have hcopies : Fintype.card {j : Fin q // j ≠ i} ≤ q := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun j : Fin q => j ≠ i)
  have hindices : Fintype.card (OtherSampleIndex i N) ≤ q * N := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_right N hcopies
  have hindicesR : (Fintype.card (OtherSampleIndex i N) : ℝ) ≤ (q : ℝ) * (N : ℝ) := by
    exact_mod_cast hindices
  nlinarith [mul_le_mul_of_nonneg_right hindicesR (sq_nonneg (σ : ℝ))]

/-- The paper's common-denominator allocation tail under the exact conditional
remaining-product law, before the final numerical comparison with `t^(1/3)`. -/
theorem conditional_allocation_product_concentration_common {p : PMF (Finset V)} {q N : ℕ}
    (i : Fin q) (E : Fin N → Finset V) (fixed : Finset V) (C : Finset (Fin q))
    (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc 0 1) (σ : ℕ)
    (hp : ∀ I ∈ p.support, I.card ≤ σ)
    (horder : (Fintype.card V : ℝ) ≤ (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2)
    (s : ℝ) (hs : 0 ≤ s) :
    ((pairPMF (otherSampleLaw p i N) (seedLaw V q)).toOuterMeasure
      {a | s ≤ |conditionalAllocationWeight i E fixed C w a -
        expect (pairPMF (otherSampleLaw p i N) (seedLaw V q))
          (conditionalAllocationWeight i E fixed C w)|}).toReal ≤
      2 * Real.exp (-s ^ 2 / (10 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2)) := by
  have hmgf := expect_exp_centered_pair_products_le
    (fun _ : OtherSampleIndex i N => onSupport p) (fun _ : V => allocationSeedLaw q)
    (conditionalAllocationWeight i E fixed C w) (fun _ => 2 * (σ : ℝ)) (fun _ => 1)
    (fun _ => by positivity) (fun _ => zero_le_one)
    (conditionalAllocationWeight_samples_bounded i E fixed C w hw σ hp)
    (conditionalAllocationWeight_seeds_bounded i E fixed C w hw)
  have hbudget : (∑ _ : OtherSampleIndex i N, (2 * (σ : ℝ)) ^ 2) +
      (∑ _ : V, (1 : ℝ) ^ 2) ≤ 5 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2 := by
    rw [conditional_allocation_squared_budget]
    exact conditional_allocation_budget_le i N σ horder
  have h := pmf_tail_of_centered_mgf_budget _ (conditionalAllocationWeight i E fixed C w)
    (5 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2) (by positivity)
    (expect_exp_centered_budget_mono _ _ _ _ hbudget hmgf) s hs
  have hden : 2 * (5 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2) =
      10 * (q : ℝ) * (N : ℝ) * (σ : ℝ) ^ 2 := by ring
  simpa only [otherSampleLaw, seedLaw, hden] using h

end

end HadwigerConstant.SmallGraphs
