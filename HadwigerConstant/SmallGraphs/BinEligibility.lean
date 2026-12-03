import HadwigerConstant.SmallGraphs.Binning
import HadwigerConstant.Arithmetic.SmallGraphCoefficient
import HadwigerConstant.Arithmetic.SmallGraphBinFailure

/-! # The numerical occupancy mean and tail for the actual small-graph lists -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphCoefficient
open scoped BigOperators Classical
noncomputable section
universe u v
variable {C : Type u} {B : Type v} [Fintype C] [Fintype B]
variable [DecidableEq C] [DecidableEq B]

lemma binGap_pos : 0 < binGap := by linarith [bin_gap_bound]

/-- The actual bin-count budget and list size give the occupancy mean used
in the proof. No independence between different bins is asserted or needed. -/
theorem actual_bin_mean {t : ℝ} (_ht : 0 < t) (hB : 0 < Fintype.card B)
    (hBbound : (Fintype.card B : ℝ) ≤ binDenominator*t)
    (L : Finset C) (hL : smallGraphL*t ≤ (L.card : ℝ)) (batch : Finset B) :
    (1/(1000000 : ℝ) + binGap) * batch.card ≤
      expect (binAssignmentLaw (C := C) hB) (occupiedBinCount L batch) := by
  have hD : 0 < binDenominator := by norm_num [binDenominator]
  have hsmall : 0 < smallGraphL := by norm_num [smallGraphL]
  have hBpos : (0 : ℝ) < Fintype.card B := by exact_mod_cast hB
  have hratio : smallGraphL/binDenominator ≤ (L.card : ℝ)/Fintype.card B := by
    apply (div_le_div_iff₀ hD hBpos).mpr
    have h₁ := mul_le_mul_of_nonneg_left hBbound hsmall.le
    have h₂ := mul_le_mul_of_nonneg_right hL hD.le
    nlinarith
  let b : B := Classical.choice (Fintype.card_pos_iff.mp hB)
  have hmiss := binAssignment_avoid_le_exp (C := C) hB L b
  rw [binAssignment_avoid_probability] at hmiss
  have hexp : Real.exp (-(L.card : ℝ)/Fintype.card B) ≤
      Real.exp (-smallGraphL/binDenominator) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg hratio
  have hpow := hmiss.trans hexp
  rw [expect_occupiedBinCount]
  have hm := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg batch.card : (0 : ℝ) ≤ batch.card)
  simp only [one_div] at hm
  dsimp [binGap]
  norm_num
  nlinarith

/-- The literal Azuma exponent is at least the common exponent displayed
in the paper, for every batch including the cleanup batch. -/
theorem actual_bin_exponent_lower {t g m : ℝ} (ht : 0 < t)
    (hu : 740 ≤ Real.log t) (hm : 0 < m) (hmsize : m ≤ (smallGraphL+1)*t)
    (hg : 1000001*laterStageCoefficient*t/(10000*Real.log t) ≤ g) :
    binConcentrationCoefficient*t/(Real.log t)^2 ≤ (binGap*g)^2/(2*m) := by
  have hu0 : 0 < Real.log t := by linarith
  have hγ := binGap_pos
  have hL : 0 < smallGraphL+1 := by norm_num [smallGraphL]
  have hc : 0 < laterStageCoefficient := by norm_num [laterStageCoefficient]
  let gmin := 1000001*laterStageCoefficient*t/(10000*Real.log t)
  have hgmin : 0 ≤ gmin := by dsimp [gmin]; positivity
  have hnum : (binGap*gmin)^2 ≤ (binGap*g)^2 :=
    pow_le_pow_left₀ (mul_nonneg hγ.le hgmin) (mul_le_mul_of_nonneg_left hg hγ.le) 2
  have hden : 2*m ≤ 2*(smallGraphL+1)*t := by nlinarith
  have hbound := div_le_div₀ (sq_nonneg (binGap*g)) hnum
    (by positivity : 0 < 2*m) hden
  have heq : binConcentrationCoefficient*t/(Real.log t)^2 =
      (binGap*gmin)^2/(2*(smallGraphL+1)*t) := by
    dsimp [binConcentrationCoefficient, gmin]
    field_simp
    ring
  rw [heq]
  exact hbound

/-- The common failure bound for one vertex and one batch of the actual
finite bin experiment. -/
theorem actual_bin_lower_tail {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hB : 0 < Fintype.card B) (hBbound : (Fintype.card B : ℝ) ≤ binDenominator*t)
    (L : Finset C) (hL : smallGraphL*t ≤ (L.card : ℝ))
    (hLupper : (L.card : ℝ) ≤ (smallGraphL+1)*t) (batch : Finset B)
    (hg : 1000001*laterStageCoefficient*t/(10000*Real.log t) ≤ (batch.card : ℝ)) :
    ((binAssignmentLaw (C := C) hB).toOuterMeasure
      {f | occupiedBinCount L batch f < (batch.card : ℝ)/1000000}).toReal ≤
      2*Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) := by
  have hm : (0 : ℝ) < L.card := lt_of_lt_of_le
    (mul_pos (by norm_num [smallGraphL] : 0 < smallGraphL) ht) hL
  have h := occupiedBinCount_lower_tail hB L batch 1000000 binGap binGap_pos.le
    (actual_bin_mean ht hB hBbound L hL batch)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have he := actual_bin_exponent_lower ht hu hm hLupper hg
  simpa only [neg_div, neg_mul] using neg_le_neg he

/-- The paper's actual numerical ranges give one common map of all colours
to bins that makes every vertex eligible for the required batch fraction. -/
theorem exists_actual_eligible_bin_assignment
    {V : Type*} {T : Type*} [Fintype V] [Fintype T]
    {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (horder : (Fintype.card V : ℝ) ≤ t^(6/5 : ℝ))
    (hbatches : (Fintype.card T : ℝ) ≤ 2*t)
    (hB : 0 < Fintype.card B) (hBbound : (Fintype.card B : ℝ) ≤ binDenominator*t)
    (L : V → Finset C) (hL : ∀ v, smallGraphL*t ≤ ((L v).card : ℝ))
    (hLupper : ∀ v, ((L v).card : ℝ) ≤ (smallGraphL+1)*t)
    (batch : T → Finset B)
    (hg : ∀ b, 1000001*laterStageCoefficient*t/(10000*Real.log t) ≤ ((batch b).card : ℝ)) :
    ∃ f : C → B, ∀ v b,
      ((batch b).card : ℝ)/1000000 ≤ occupiedBinCount (L v) (batch b) f := by
  let Good (vb : V × T) (f : C → B) :=
    ((batch vb.2).card : ℝ)/1000000 ≤ occupiedBinCount (L vb.1) (batch vb.2) f
  have htail (vb : V × T) :
      ((binAssignmentLaw (C := C) hB).toOuterMeasure {f | ¬ Good vb f}).toReal ≤
        2*Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) := by
    simpa only [Good, not_le] using actual_bin_lower_tail ht hu hB hBbound
      (L vb.1) (hL vb.1) (hLupper vb.1) (batch vb.2) (hg vb.2)
  have hfailure := Arithmetic.SmallGraphBinFailure.actual_bin_failure_bound ht hu hbatches
    (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V) horder
  have hsum : (∑ vb : V × T,
      ((binAssignmentLaw (C := C) hB).toOuterMeasure {f | ¬ Good vb f}).toReal) < 1 := by
    calc
      _ ≤ ∑ _vb : V × T, 2*Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) :=
        Finset.sum_le_sum (fun vb _ => htail vb)
      _ = 2*(Fintype.card T : ℝ)*(Fintype.card V : ℝ)*
          Real.exp (-binConcentrationCoefficient*t/(Real.log t)^2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, nsmul_eq_mul]
        ring
      _ < 1 := hfailure
  obtain ⟨f, _, hf⟩ := exists_support_forall_of_sum_failure_lt_one
    (binAssignmentLaw (C := C) hB) Good hsum
  exact ⟨f, fun v b => hf (v, b)⟩

end
end HadwigerConstant.SmallGraphs
