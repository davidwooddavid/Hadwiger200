import HadwigerConstant.Recursion.SmallBase
import HadwigerConstant.WoodExtremal.Result

/-! # The finite theorem's small excluded-order case uses only the extremal bound -/
set_option autoImplicit false
namespace HadwigerConstant.FiniteColouring
open Graph Arithmetic.EntryMargins
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t : ℕ}

theorem small_order_list_bound (ht : 2 ≤ t) (hSmall : (t : ℝ)<Real.exp 740)
    (hno : ¬ HasCliqueMinor G t) : (listChromaticNumber G : ℝ)<10000*(paperReserveThreshold : ℝ) := by
  have haNat : (10 : ℕ)^10<paperReserveThreshold := by exact_mod_cast paper_reserve_threshold_large
  have ha1 : 1 ≤ paperReserveThreshold := by omega
  have hR : (t : ℝ) ≤ paperReserveThreshold :=
    hSmall.le.trans (Nat.le_ceil (Real.exp (740 : ℝ)))
  have htA : t ≤ paperReserveThreshold := by exact_mod_cast hR
  exact (listChromaticNumber_le_wood_extremal G t ht hno).trans_lt
    (Recursion.small_label_numerical ha1 ht (by omega) le_rfl)

end HadwigerConstant.FiniteColouring
