import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The four literal parameter rows in the intermediate-density proof

The row ranges, relative degree thresholds, branch sizes and exponential
domination parameters are those in final:intermediate-density. The
selector uses the actual integer minor order and excluded minor order.
-/

set_option autoImplicit false
namespace HadwigerConstant.Arithmetic

abbrev IntermediateDensityRow := Fin 4

namespace IntermediateDensity

noncomputable def rowP : IntermediateDensityRow → ℝ := ![945 / 1000, 88 / 100, 795 / 1000, 64 / 100]
def rowB : IntermediateDensityRow → ℕ := ![21, 23, 27, 35]
def rowAlpha : IntermediateDensityRow → ℕ := ![53, 44, 38, 29]

def rowRange (r : IntermediateDensityRow) (n t : ℝ) : Prop :=
  ![n ≤ 30 * t, 30 * t < n ∧ n ≤ 35 * t,
    35 * t < n ∧ n ≤ 45 * t, 45 * t < n] r

def rowOf (n t : ℕ) : IntermediateDensityRow :=
  if n ≤ 30 * t then 0 else if n ≤ 35 * t then 1 else if n ≤ 45 * t then 2 else 3

theorem rowOf_range (n t : ℕ) : rowRange (rowOf n t) n t := by
  unfold rowOf
  split_ifs with h30 h35 h45
  · simpa [rowRange] using (show (n : ℝ) ≤ 30 * t by exact_mod_cast h30)
  · have hlo : 30 * (t : ℝ) < n := by exact_mod_cast (show 30 * t < n by omega)
    have hhi : (n : ℝ) ≤ 35 * t := by exact_mod_cast h35
    simpa [rowRange] using And.intro hlo hhi
  · have hlo : 35 * (t : ℝ) < n := by exact_mod_cast (show 35 * t < n by omega)
    have hhi : (n : ℝ) ≤ 45 * t := by exact_mod_cast h45
    simpa [rowRange] using And.intro hlo hhi
  · have hlo : 45 * (t : ℝ) < n := by exact_mod_cast (show 45 * t < n by omega)
    simpa [rowRange] using hlo

theorem row_bounds (r : IntermediateDensityRow) :
    0 < rowP r ∧ rowP r < 1 ∧ 5 ≤ rowB r ∧ rowB r ≤ 35 ∧
      29 ≤ rowAlpha r ∧ 1012 ≤ rowAlpha r * rowB r := by
  fin_cases r <;> norm_num [rowP, rowB, rowAlpha]

end IntermediateDensity
end HadwigerConstant.Arithmetic
