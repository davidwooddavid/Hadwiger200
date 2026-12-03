import HadwigerConstant.Probability.FiniteHoeffding
import HadwigerConstant.Probability.FiniteEvents

/-! # The sharp finite one-coordinate Hoeffding estimate

The exact hypergeometric bound needs range width b, giving the variance
proxy b²/4. The minimum of the actual finite function fixes that interval.
-/
set_option autoImplicit false
namespace HadwigerConstant.Probability
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
noncomputable section
universe u
variable {α : Type u} [Fintype α]

lemma expect_exp_centered_sharp_oscillation (p : PMF α) (F : α → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hF : ∀ a a', |F a - F a'| ≤ b) (t : ℝ) :
    expect p (fun a => Real.exp (t * (F a - expect p F))) ≤ Real.exp (b^2*t^2/8) := by
  letI : MeasurableSpace α := ⊤
  obtain ⟨a, _ha⟩ := p.support_nonempty
  obtain ⟨a₀, _hmem, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset α) F
    ⟨a, Finset.mem_univ _⟩
  have hbounded : ∀ᵐ a ∂p.toMeasure, F a ∈ Set.Icc (F a₀) (F a₀+b) := by
    apply ae_of_all
    intro a
    have hlo := hmin a (Finset.mem_univ a)
    have hhi := (abs_le.mp (hF a a₀)).2
    exact ⟨hlo, by linarith⟩
  have hsub := hasSubgaussianMGF_of_mem_Icc (measurable_of_finite F).aemeasurable hbounded
  have h := hsub.mgf_le t
  rw [mgf, ← expect_eq_integral p F, ← expect_eq_integral] at h
  have hparameter : (((‖(F a₀+b)-F a₀‖₊ / 2)^2 : NNReal) : ℝ) = b^2/4 := by
    simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hb]
    ring
  rw [hparameter] at h
  convert h using 1
  congr 1
  ring

/-- An exact finite MGF bound supplies the exact one-sided lower tail.
The event is the actual PMF event, including equality at the threshold. -/
theorem lower_tail_of_sharp_mgf (p : PMF α) (F : α → ℝ) (m : ℝ) (hm : 0 < m)
    (hmgf : ∀ t : ℝ, expect p (fun a => Real.exp (t * (F a - expect p F))) ≤
      Real.exp (m*t^2/8)) (a : ℝ) (ha : 0 ≤ a) :
    (p.toOuterMeasure {x | F x ≤ expect p F-a}).toReal ≤ Real.exp (-2*a^2/m) := by
  letI : MeasurableSpace α := ⊤
  let c : NNReal := ⟨m/4, by positivity⟩
  have hbound : ∀ t : ℝ, expect p (fun x => Real.exp (t * (F x - expect p F))) ≤
      Real.exp ((c : ℝ)*t^2/2) := by
    intro t
    have hc : (c : ℝ) = m/4 := rfl
    rw [hc]
    convert hmgf t using 1
    congr 1
    ring
  have hsub := hasSubgaussianMGF_of_expect_exp_le p (fun x => F x-expect p F) c hbound
  have ht := hsub.neg.measure_ge_le ha
  change p.toMeasure.real {x | a ≤ -(F x-expect p F)} ≤
    Real.exp (-a^2/(2*(c : ℝ))) at ht
  have hevent : {x | a ≤ -(F x-expect p F)} = {x | F x ≤ expect p F-a} := by
    ext x
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [hevent, measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial)] at ht
  have hexponent : -a^2/(2*(c : ℝ)) = -2*a^2/m := by
    change -a^2/(2*(m/4)) = -2*a^2/m
    field_simp
    ring
  rw [hexponent] at ht
  exact ht

end
end HadwigerConstant.Probability
