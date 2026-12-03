import Mathlib

/-!
# The final numerical exponent in small-graph concentration

The constants and inequalities are those in the proof of `sg:concentration`.
The exponential-versus-polynomial estimate is certified by a positive Taylor
term instead of a decimal logarithm approximation. This changes no parameter
or probability estimate in the manuscript.
-/

namespace HadwigerConstant.Arithmetic.SmallGraphConcentration

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The fixed deviation parameter in paper `sg:constants`. -/
def deviation : ℝ := 1 / 10 ^ 7

/-- The coefficient after substituting `y ≤ 10000 log t` in the last exponent. -/
def exponentCoefficient : ℝ :=
  10 * 1000001 ^ 2 * (6 * 10 ^ 10) * 10 ^ 14 * 10000 ^ 5

/-- A polynomial Taylor lower bound valid on the numerical domain of
paper `sg:concentration`. -/
theorem twenty_thousand_mul_le_exp {u : ℝ} (hu : 740 ≤ u) :
    20000 * u ≤ Real.exp u := by
  have he := Real.pow_div_factorial_le_exp u (by linarith : 0 ≤ u) 3
  norm_num [Nat.factorial] at he
  have hu2 : (740 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hu2 (show 0 ≤ u by linarith)
  nlinarith

/-- A coarse logarithm estimate sufficient for the manuscript's numerical
comparison, throughout its actual domain. -/
theorem log_twenty_thousand_mul_le {u : ℝ} (hu : 740 ≤ u) :
    Real.log (20000 * u) ≤ u := by
  exact (Real.log_le_iff_le_exp (by linarith : 0 < 20000 * u)).mpr
    (twenty_thousand_mul_le_exp hu)

/-- An exact rational Taylor certificate for the final exponent comparison. -/
theorem exponent_coefficient_certificate :
    exponentCoefficient ≤ (4 / 15 : ℝ) ^ 150 * 740 ^ 144 / (Nat.factorial 150 : ℝ) := by
  norm_num [exponentCoefficient, Nat.factorial]

/-- The exponential growth inequality used at the end of `sg:concentration`. -/
theorem final_exponential_comparison {u : ℝ} (hu : 740 ≤ u) :
    exponentCoefficient * u ^ 5 * Real.log (20000 * u) ≤ Real.exp (4 * u / 15) := by
  have hu0 : 0 ≤ u := by linarith
  have hC0 : 0 ≤ exponentCoefficient := by norm_num [exponentCoefficient]
  have hpow : (740 : ℝ) ^ 144 ≤ u ^ 144 := pow_le_pow_left₀ (by norm_num) hu 144
  have hcoef : exponentCoefficient ≤
      (4 / 15 : ℝ) ^ 150 * u ^ 144 / (Nat.factorial 150 : ℝ) := by
    apply exponent_coefficient_certificate.trans
    gcongr
  calc
    _ ≤ exponentCoefficient * u ^ 5 * u := by
      exact mul_le_mul_of_nonneg_left (log_twenty_thousand_mul_le hu)
        (mul_nonneg hC0 (pow_nonneg hu0 _))
    _ = exponentCoefficient * u ^ 6 := by ring
    _ ≤ ((4 / 15 : ℝ) ^ 150 * u ^ 144 / (Nat.factorial 150 : ℝ)) * u ^ 6 :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg hu0 _)
    _ = (4 * u / 15) ^ 150 / (Nat.factorial 150 : ℝ) := by ring
    _ ≤ Real.exp (4 * u / 15) :=
      Real.pow_div_factorial_le_exp (4 * u / 15) (by positivity) 150


/-- The denominator estimate after substituting the paper's bounds on `A₀`
and `y`, with the exact fixed value of `δ`. -/
theorem reduced_denominator_bound {t y A : ℝ} (ht : 0 < t)
    (hu : 740 ≤ Real.log t) (hy : 1 ≤ y) (hyupper : y ≤ 10000 * Real.log t)
    (_hA0 : 0 ≤ A) (hA : A ≤ 6 * 10 ^ 10) :
    10 * 1000001 ^ 2 * A * y ^ 5 * Real.log (2 * y) ≤
      deviation ^ 2 * t ^ (4 / 15 : ℝ) := by
  have hu0 : 0 ≤ Real.log t := by linarith
  have hlog : Real.log (2 * y) ≤ Real.log (20000 * Real.log t) := by
    apply Real.log_le_log (by linarith : 0 < 2 * y)
    linarith
  have hlog0 : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
  calc
    _ ≤ 10 * 1000001 ^ 2 * (6 * 10 ^ 10) * (10000 * Real.log t) ^ 5 *
        Real.log (20000 * Real.log t) := by
      gcongr
    _ = deviation ^ 2 * (exponentCoefficient * (Real.log t) ^ 5 *
        Real.log (20000 * Real.log t)) := by
      norm_num [deviation, exponentCoefficient]
      ring
    _ ≤ deviation ^ 2 * Real.exp (4 * Real.log t / 15) :=
      mul_le_mul_of_nonneg_left (final_exponential_comparison hu) (sq_nonneg _)
    _ = deviation ^ 2 * t ^ (4 / 15 : ℝ) := by
      rw [Real.rpow_def_of_pos ht]
      congr 2
      ring

/-- The power identity connecting the two stage-parameter bounds to the
final concentration exponent. -/
theorem concentration_power_identity {t : ℝ} (ht : 0 < t) :
    t ^ (4 / 15 : ℝ) * (t ^ (1 / 5 : ℝ)) ^ 2 * t ^ (1 / 3 : ℝ) = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
    ← Real.rpow_add ht]
  norm_num

/-- The paper's two stage-parameter bounds imply its final exponent bound.
Here `M = q N` and `σ` is interpreted as a real number. -/
theorem concentration_exponent_bound {t y A M σ r : ℝ} (ht : 0 < t)
    (hu : 740 ≤ Real.log t) (hy : 1 ≤ y) (hyupper : y ≤ 10000 * Real.log t)
    (hA0 : 0 ≤ A) (hA : A ≤ 6 * 10 ^ 10) (hM : 0 < M) (hσ0 : 0 < σ)
    (hMupper : M ≤ A * t * y * Real.log (2 * y))
    (hσ : σ ≤ 1000001 * t ^ (1 / 5 : ℝ) * y) (hr : t / y ≤ r) :
    t ^ (1 / 3 : ℝ) ≤ deviation ^ 2 * r ^ 2 / (10 * M * σ ^ 2) := by
  have hy0 : 0 < y := by linarith
  have ht15 : 0 ≤ t ^ (1 / 5 : ℝ) := (Real.rpow_pos_of_pos ht _).le
  have ht13 : 0 ≤ t ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos ht _).le
  have ht415 : 0 ≤ t ^ (4 / 15 : ℝ) := (Real.rpow_pos_of_pos ht _).le
  have hlog : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
  have hry : t ≤ r * y := (div_le_iff₀ hy0).mp hr
  have hr0 : 0 ≤ r := by nlinarith
  have hred := reduced_denominator_bound ht hu hy hyupper hA0 hA
  have hchain : (10 * M * σ ^ 2 * t ^ (1 / 3 : ℝ)) * y ^ 2 ≤
      (deviation ^ 2 * r ^ 2) * y ^ 2 := by
    calc
      _ ≤ (10 * (A * t * y * Real.log (2 * y)) *
          (1000001 * t ^ (1 / 5 : ℝ) * y) ^ 2 * t ^ (1 / 3 : ℝ)) * y ^ 2 := by
        gcongr
      _ = (10 * 1000001 ^ 2 * A * y ^ 5 * Real.log (2 * y)) *
          (t * (t ^ (1 / 5 : ℝ)) ^ 2 * t ^ (1 / 3 : ℝ)) := by ring
      _ ≤ (deviation ^ 2 * t ^ (4 / 15 : ℝ)) *
          (t * (t ^ (1 / 5 : ℝ)) ^ 2 * t ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hred (by positivity)
      _ = deviation ^ 2 * t ^ 2 := by
        calc
          _ = deviation ^ 2 * t *
              (t ^ (4 / 15 : ℝ) * (t ^ (1 / 5 : ℝ)) ^ 2 * t ^ (1 / 3 : ℝ)) := by ring
          _ = _ := by rw [concentration_power_identity ht]; ring
      _ ≤ deviation ^ 2 * (r * y) ^ 2 := by gcongr
      _ = _ := by ring
  have hcancel := (mul_le_mul_iff_left₀ (sq_pos_of_pos hy0)).mp hchain
  apply (le_div_iff₀ (by positivity : 0 < 10 * M * σ ^ 2)).mpr
  simpa only [mul_comm] using hcancel

end

end HadwigerConstant.Arithmetic.SmallGraphConcentration
