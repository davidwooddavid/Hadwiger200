import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Actual finite probability laws for the small-graph sampling

Paper `sg:concentration` uses independent independent-set samples, independent
copies of their surviving sets, and fresh independent allocation variables.
This file constructs actual product PMFs and their exact finite expectations.
The real-mass adapters retain zero-probability outcomes and do not replace
joint independence by a list of marginal identities.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v w

variable {α : Type u} {β : Type v} {ι : Type w}

/-- Real point mass for the finite probability laws in paper `sg:concentration`. -/
def realMass (p : PMF α) (a : α) : ℝ := (p a).toReal

/-- Real point masses are nonnegative in the sampling of `sg:concentration`. -/
theorem realMass_nonneg (p : PMF α) (a : α) : 0 ≤ realMass p a := ENNReal.toReal_nonneg

/-- Actual finite PMF masses sum to one in paper `sg:concentration`. -/
theorem sum_pmf [Fintype α] (p : PMF α) : (∑ a, p a) = 1 := by
  simpa only [tsum_fintype] using p.tsum_coe

/-- Conversion of all finite point masses to the reals preserves normalization
in paper `sg:concentration`. -/
theorem sum_realMass [Fintype α] (p : PMF α) : (∑ a, realMass p a) = 1 := by
  change (∑ a, (p a).toReal) = 1
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), sum_pmf]
  simp

/-- Finite expectation used by the exact sampling laws in `sg:concentration`. -/
def expect [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ := ∑ a, realMass p a * f a

/-- The finite expectation is the actual PMF integral in paper `sg:concentration`. -/
theorem expect_eq_integral [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (p : PMF α) (f : α → ℝ) : expect p f = ∫ a, f a ∂p.toMeasure := by
  rw [PMF.integral_eq_sum]
  rfl

/-- Constant expectations for the probability laws of `sg:concentration`. -/
theorem expect_const [Fintype α] (p : PMF α) (c : ℝ) : expect p (fun _ => c) = c := by
  rw [expect, ← Finset.sum_mul, sum_realMass, one_mul]

/-- Monotonicity of finite expectation in the concentration argument. -/
theorem expect_mono [Fintype α] (p : PMF α) (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
    expect p f ≤ expect p g :=
  Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (h a) (realMass_nonneg p a))

/-- Finite-expectation additivity in the bounded-differences argument. -/
theorem expect_add [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

/-- Finite-expectation subtraction in the bounded-differences argument. -/
theorem expect_sub [Fintype α] (p : PMF α) (f g : α → ℝ) :
    expect p (fun a => f a - g a) = expect p f - expect p g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

/-- Finite-expectation scaling in the bounded-differences argument. -/
theorem expect_mul_const [Fintype α] (p : PMF α) (f : α → ℝ) (c : ℝ) :
    expect p (fun a => f a * c) = expect p f * c := by
  simp [expect, ← mul_assoc, Finset.sum_mul]

/-- Left scaling of finite expectation in the bounded-differences argument. -/
theorem expect_const_mul [Fintype α] (p : PMF α) (c : ℝ) (f : α → ℝ) :
    expect p (fun a => c * f a) = c * expect p f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

/-- Averaging preserves a pointwise oscillation bound in `sg:concentration`. -/
theorem abs_expect_sub_le [Fintype α] (p : PMF α) (f g : α → ℝ) (b : ℝ)
    (h : ∀ a, |f a - g a| ≤ b) : |expect p f - expect p g| ≤ b := by
  rw [abs_le]
  have hupper := expect_mono p (fun a => f a - g a) (fun _ => b)
    (fun a => (abs_le.mp (h a)).2)
  have hlower := expect_mono p (fun _ => -b) (fun a => f a - g a)
    (fun a => (abs_le.mp (h a)).1)
  rw [expect_sub, expect_const] at hupper
  rw [expect_sub, expect_const] at hlower
  exact ⟨hlower, hupper⟩

/-- The actual joint independent product law used in paper `sg:concentration`. -/
def productPMF [Fintype ι] {A : ι → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) : PMF (∀ i, A i) :=
  PMF.ofFintype (fun a => ∏ i, p i (a i)) (by
    rw [← Fintype.prod_sum]
    simp only [sum_pmf, Finset.prod_const_one])

/-- The full point mass factors over all independent coordinates in `sg:concentration`. -/
theorem productPMF_apply [Fintype ι] {A : ι → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) (a : ∀ i, A i) : productPMF p a = ∏ i, p i (a i) := rfl

/-- The exact real factorization of the joint sampling law in `sg:concentration`. -/
theorem realMass_productPMF [Fintype ι] {A : ι → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) (a : ∀ i, A i) :
    realMass (productPMF p) a = ∏ i, realMass (p i) (a i) := by
  simp only [realMass, productPMF_apply, ENNReal.toReal_prod]

/-- The finite product PMF is exactly mathlib's product measure, so it carries
the full independence needed by paper `sg:concentration`. -/
theorem productPMF_toMeasure [Fintype ι] {A : ι → Type u} [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (p : ∀ i, PMF (A i)) :
    (productPMF p).toMeasure = MeasureTheory.Measure.pi (fun i => (p i).toMeasure) := by
  apply MeasureTheory.Measure.ext_of_singleton
  intro a
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    MeasureTheory.Measure.pi_singleton, productPMF_apply]
  apply Finset.prod_congr rfl
  intro i _
  exact (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)).symm

/-- Coordinate variables of the actual sampling product are jointly independent
in mathlib's native sense, as required in paper `sg:concentration`. -/
theorem productPMF_iIndepFun [Fintype ι] {A : ι → Type u} [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (p : ∀ i, PMF (A i)) :
    ProbabilityTheory.iIndepFun (fun i (a : ∀ i, A i) => a i) (productPMF p).toMeasure := by
  rw [productPMF_toMeasure]
  simpa only [id_eq] using (ProbabilityTheory.iIndepFun_pi
    (μ := fun i => (p i).toMeasure) (X := fun _ => id) (fun _ => aemeasurable_id))

/-- Two independent finite laws, including a fixed copy and all remaining
samples/seeds packaged together, in paper `sg:concentration`. -/
def pairPMF [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) : PMF (α × β) :=
  PMF.ofFintype (fun a => p a.1 * q a.2) (by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_pmf, mul_one]
    exact sum_pmf p)

/-- The exact point masses of the independent pair law in `sg:concentration`. -/
theorem pairPMF_apply [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) (a : α × β) :
    pairPMF p q a = p a.1 * q a.2 := rfl

/-- Averaging first over one independent block and then the other gives the
actual joint expectation in paper `sg:concentration`. -/
theorem expect_pairPMF [Fintype α] [Fintype β] (p : PMF α) (q : PMF β) (f : α × β → ℝ) :
    expect (pairPMF p q) f = expect p (fun a => expect q (fun b => f (a, b))) := by
  simp only [expect, realMass, pairPMF_apply, ENNReal.toReal_mul, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

end

end HadwigerConstant.Probability
