import HadwigerConstant.FiniteColouring.InitialHosts
import HadwigerConstant.FiniteColouring.SmallOrders

/-!
# The complete finite colouring theorem 12.1

The actual thirteen-piece construction proves the large-order case.
The extremal bound handles the remaining orders. Taking t=had(G)+1
therefore gives the manuscript's two exact finite bounds for every graph.
-/
set_option autoImplicit false
namespace HadwigerConstant.FiniteColouring
open Graph Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

theorem finite_bounds_avoiding (G : SimpleGraph V) (t : ℕ) (ht : 2 ≤ t)
    (hno : ¬ HasCliqueMinor G t) :
    (listChromaticNumber G : ℝ) ≤ listLeadingCoefficient*t+10000*(paperReserveThreshold : ℝ)+2000 ∧
    (chromaticNumberNat G : ℝ) ≤ ordinaryLeadingCoefficient*t+10000*(paperReserveThreshold : ℝ)+2000 := by
  by_cases hLarge : Real.exp 740 ≤ (t : ℝ)
  · exact ⟨list_finite_large hLarge hno,ordinary_finite_large hLarge hno⟩
  · have hList := small_order_list_bound ht (lt_of_not_ge hLarge) hno
    have hOrd : (chromaticNumberNat G : ℝ) ≤ listChromaticNumber G := by
      exact_mod_cast chromaticNumberNat_le_listChromaticNumber G
    have hMO : 0 ≤ ordinaryLeadingCoefficient := by rw [ordinary_leading_exact];norm_num
    have hML : 0 ≤ listLeadingCoefficient := by rw [list_leading_exact];norm_num
    have ho := mul_nonneg hMO (Nat.cast_nonneg t)
    have hl := mul_nonneg hML (Nat.cast_nonneg t)
    constructor <;> linarith

/-- Theorem 12.1, including the null graph, with the exact manuscript
rational coefficients and full 10000*a0+2000 additive reserve. -/
theorem finite_bounds (G : SimpleGraph V) :
    (listChromaticNumber G : ℝ) ≤ listLeadingCoefficient*((hadwigerNumber G : ℝ)+1)+10000*(paperReserveThreshold : ℝ)+2000 ∧
    (chromaticNumberNat G : ℝ) ≤ ordinaryLeadingCoefficient*((hadwigerNumber G : ℝ)+1)+10000*(paperReserveThreshold : ℝ)+2000 := by
  cases isEmpty_or_nonempty V with
  | inl hEmpty =>
    letI : IsEmpty V := hEmpty
    have hList : listChromaticNumber G=0 := by
      have h := listChromaticNumber_le_card G
      simpa only [Nat.card_eq_fintype_card,Fintype.card_of_isEmpty,Nat.le_zero] using h
    have hOrd : chromaticNumberNat G=0 := chromaticNumberNat_zero_iff.mpr inferInstance
    have hMO : 0 ≤ ordinaryLeadingCoefficient := by rw [ordinary_leading_exact];norm_num
    have hML : 0 ≤ listLeadingCoefficient := by rw [list_leading_exact];norm_num
    simp only [hList,hOrd,Nat.cast_zero,hadwigerNumber_of_isEmpty,zero_add,mul_one]
    constructor <;> positivity
  | inr hNonempty =>
    letI : Nonempty V := hNonempty
    obtain ⟨v⟩ := hNonempty
    have hHad : 1 ≤ hadwigerNumber G := le_hadwigerNumber_of_model G (hasCliqueMinor_one G v)
    have hb := finite_bounds_avoiding G (hadwigerNumber G+1) (by omega) (noCliqueMinor_succ_hadwigerNumber G)
    simpa only [Nat.cast_add,Nat.cast_one] using hb

theorem list_finite (G : SimpleGraph V) :
    (listChromaticNumber G : ℝ) ≤ listLeadingCoefficient*((hadwigerNumber G : ℝ)+1)+10000*(paperReserveThreshold : ℝ)+2000 :=
  (finite_bounds G).1

theorem ordinary_finite (G : SimpleGraph V) :
    (chromaticNumberNat G : ℝ) ≤ ordinaryLeadingCoefficient*((hadwigerNumber G : ℝ)+1)+10000*(paperReserveThreshold : ℝ)+2000 :=
  (finite_bounds G).2

assert_no_sorry finite_bounds
assert_no_sorry list_finite
assert_no_sorry ordinary_finite
#print axioms finite_bounds
end HadwigerConstant.FiniteColouring
