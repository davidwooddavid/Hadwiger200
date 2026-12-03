import HadwigerConstant.Recursion.Statement
import HadwigerConstant.Graph.WoodExtremalInput

/-!
# The actual small-label contradiction in recursive weaving

The extremal theorem applies to every induced subgraph. Reverse
list-greedy colouring gives the paper's 9h sqrt(log h)+1 bound. The
reserve then excludes every a<=a0 instance, before any recursion.
-/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical
universe u

lemma reserve_log_bound : Real.log (6*(paperReserveThreshold : ℝ)) < 744 := by
  have h740 : (1 : ℝ) ≤ Real.exp 740 := by
    exact (Real.one_le_exp_iff.mpr (by norm_num))
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hCeil := paper_reserve_threshold_upper
  have hUp : (paperReserveThreshold : ℝ) ≤ Real.exp 741 := by
    rw [show (741 : ℝ)=740+1 by norm_num, Real.exp_add]
    nlinarith
  have h3 : (6 : ℝ) < Real.exp 3 := by
    have h := Real.add_one_le_exp (3/2 : ℝ)
    rw [show (3 : ℝ)=3/2+3/2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (3/2 : ℝ)]
  have hPos : (0 : ℝ) < 6*(paperReserveThreshold : ℝ) := by
    have h := paper_reserve_threshold_large
    positivity
  apply (Real.log_lt_iff_lt_exp hPos).2
  rw [show (744 : ℝ)=3+741 by norm_num, Real.exp_add]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hUp (by norm_num))
    (mul_lt_mul_of_pos_right h3 (Real.exp_pos _))

lemma small_label_numerical {a h : ℕ} (ha : 1 ≤ a) (hh : 2 ≤ h)
    (hha : h ≤ 6*a) (ha0 : a ≤ paperReserveThreshold) :
    9*(h : ℝ)*Real.sqrt (Real.log h)+1 < 10000*a := by
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hhR : (0 : ℝ) < h := by exact_mod_cast (show 0<h by omega)
  have hBound : (h : ℝ) ≤ 6*(paperReserveThreshold : ℝ) := by
    exact_mod_cast (show h ≤ 6*paperReserveThreshold from hha.trans (Nat.mul_le_mul_left 6 ha0))
  have hLog := (Real.log_le_log hhR hBound).trans_lt reserve_log_bound
  have hSqrt : Real.sqrt (Real.log h) < 28 := by
    apply (Real.sqrt_lt (Real.log_nonneg (by exact_mod_cast (show 1 ≤ h by omega))) (by norm_num : (0 : ℝ) ≤ 28)).2
    norm_num
    linarith
  have hhA : (h : ℝ) ≤ 6*a := by exact_mod_cast hha
  have hMul := mul_le_mul_of_nonneg_right hhA (Real.sqrt_nonneg (Real.log h))
  have hMul2 := mul_lt_mul_of_pos_right hSqrt (show (0 : ℝ)<a by linarith)
  nlinarith

/-- The exact small-a contradiction used before the strong-induction step.
The only supplied result is the exact cited extremal graph statement. -/
theorem no_small_label_instance (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (listCase : Bool) {a m h : ℕ} (hDomain : Domain a m h)
    (hh : 2 ≤ h) (ha0 : a ≤ paperReserveThreshold)
    (hno : ¬ HasCliqueMinor G h)
    (hχ : psi listCase a h ≤ ((colourKind listCase).value G : ℝ)) : False := by
  have hr : 0 ≤ (9 : ℝ)/2*h*Real.sqrt (Real.log h) := by positivity
  have hsub : ∀ S : Set V, S.Nonempty →
      density (G.induce S) < (9 : ℝ)/2*h*Real.sqrt (Real.log h) := by
    intro S hS
    exact hWood.density_lt (G.induce S) h hh hS.to_subtype (noCliqueMinor_induce G S hno)
  have hGreedy := listChromaticNumber_le_of_induced_density_bound G hr hsub
  have hv := (colourKind listCase).value_le_list G
  have hvR : ((colourKind listCase).value G : ℝ) ≤ listChromaticNumber G := by exact_mod_cast hv
  have hNum := small_label_numerical hDomain.1 hh hDomain.2.2.1 ha0
  have hReserve : (10000 : ℝ)*a ≤ psi listCase a h := by
    dsimp [psi]
    rw [Nat.min_eq_left ha0]
    have hC := (recursive_coefficient_pos listCase).le
    have hx : (0 : ℝ) ≤ historyCoefficient := by norm_num [historyCoefficient]
    have hP₁ : (0 : ℝ) ≤ historyCoefficient*h := mul_nonneg hx (Nat.cast_nonneg _)
    have hP₂ : (0 : ℝ) ≤ recursiveCoefficient listCase*a := mul_nonneg hC (Nat.cast_nonneg _)
    linarith
  nlinarith

assert_no_sorry no_small_label_instance
#print axioms no_small_label_instance
end HadwigerConstant.Recursion
