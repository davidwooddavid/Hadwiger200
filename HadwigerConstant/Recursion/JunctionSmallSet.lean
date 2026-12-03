import HadwigerConstant.Recursion.JunctionPaths

/-! # The actual exceptional union satisfies the deletion small-set bound -/
set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Paths History Deletion Arithmetic.HistoryEstimates
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {Z J : Finset V}

theorem deletion_small_set (hNP : NorinPostleStatement.{u})
    (P : PathSystem G (Z : Set V) (J : Set V) Z.card) (hZJ : Disjoint Z J)
    (h j : ℕ) (hh : Real.exp 740 ≤ (h : ℝ)) (hno : ¬ HasCliqueMinor G h)
    (hZ : Z.card ≤ 4*h) (hj : j ≤ 4*h) (hjpos : 1 ≤ j)
    (hJ : (J.card : ℝ) < (10 : ℝ)^16*j*Real.log j) :
    (1+incidenceCoefficient h (1/1000))*(deletionX P h).card ≤ (h : ℝ)^(6/5 : ℝ) := by
  have hp : (0 : ℝ)<h := (Real.exp_pos _).trans_le hh
  have hu : 740 ≤ Real.log (h : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 740) hh
  have ht3 : 3 ≤ h := by
    have hb := Real.add_one_le_exp (740 : ℝ)
    exact_mod_cast (show (3 : ℝ)≤h by linarith)
  have hf : 0 ≤ incidenceCoefficient h (1/1000) := by
    rw [incidenceCoefficient_star]
    exact (incidence_factor_bound hu).1
  have hE := path_exceptions_card hNP P hZJ h ht3 hno
  have hZr : (Z.card : ℝ) ≤ 4*h := by exact_mod_cast hZ
  have hEC : ((pathExceptions P h).card : ℝ) ≤ 4*h*incidenceCoefficient h (1/1000) := by
    have hm := mul_le_mul_of_nonneg_left hZr hf
    nlinarith
  have hjR : (j : ℝ) ≤ 4*h := by exact_mod_cast hj
  have hj0 : (0 : ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have hLog : Real.log (j : ℝ) ≤ Real.log (4*h) := Real.log_le_log hj0 hjR
  have hjLog : (0 : ℝ) ≤ Real.log (j : ℝ) := Real.log_nonneg (by exact_mod_cast hjpos)
  have hJ4 : (J.card : ℝ) ≤ 4*(10 : ℝ)^16*h*Real.log (4*h) := by
    have hm : (j : ℝ)*Real.log j ≤ (4*h)*Real.log (4*h) :=
      mul_le_mul hjR hLog hjLog (by positivity)
    have hm' := mul_le_mul_of_nonneg_left hm (show (0 : ℝ)≤10^16 by positivity)
    nlinarith
  have hCard : ((deletionX P h).card : ℝ) ≤ Z.card+J.card+(pathExceptions P h).card := by
    have h₁ := Finset.card_union_le (Z ∪ J) (pathExceptions P h)
    have h₂ := Finset.card_union_le Z J
    exact_mod_cast (show (deletionX P h).card ≤ Z.card+J.card+(pathExceptions P h).card by
      dsimp [deletionX]
      omega)
  have hTotal : ((deletionX P h).card : ℝ) ≤
      4*(10 : ℝ)^16*h*Real.log (4*h)+4*h+4*h*incidenceCoefficient h (1/1000) := by linarith
  exact (mul_le_mul_of_nonneg_left hTotal (by linarith : 0≤1+incidenceCoefficient h (1/1000))).trans
    (junction_reserve_bound hh)

assert_no_sorry deletion_small_set
#print axioms deletion_small_set
end HadwigerConstant.Recursion
