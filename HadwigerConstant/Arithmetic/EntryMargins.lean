import HadwigerConstant.Arithmetic.Assembly
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The exact entry-margin tables in Appendix A.2

The nodes below are all non-root prefixes of the paper's actual leaf words.
The formulas implement `list:recursiveentries` and `list:finalentries`.
All displayed decimal bounds are exact rational numbers. Graph-theoretic
applications of separation are not asserted by these arithmetic results.
-/

namespace HadwigerConstant.Arithmetic.EntryMargins

open HadwigerConstant.Arithmetic.Assembly
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000

/-- All non-root nodes of the paper's seven-leaf separation tree. -/
def recursiveNodes : List (List Bool) :=
  [[false], [true], [false, false], [false, true], [true, false], [true, true],
   [false, false, false], [false, false, true], [false, true, false],
   [false, true, true], [true, true, false], [true, true, true]]

/-- All non-root nodes of the paper's thirteen-leaf separation tree. -/
def finalNodes : List (List Bool) :=
  [[false], [true], [false, false], [false, true], [true, false], [true, true],
   [false, false, false], [false, false, true], [false, true, false],
   [false, true, true], [true, false, false], [true, false, true],
   [true, true, false], [true, true, true],
   [false, false, false, false], [false, false, false, true],
   [false, false, true, false], [false, false, true, true],
   [false, true, true, false], [false, true, true, true],
   [true, false, true, false], [true, false, true, true],
   [true, true, true, false], [true, true, true, true]]

/-- The nonempty prefixes of a finite list of words, including each whole word. -/
def nonRootPrefixes (leaves : List (List Bool)) : Finset (List Bool) :=
  (leaves.flatMap fun word =>
    (List.range word.length).map fun n => word.take (n + 1)).toFinset

/-- The finite tables cover every child in both actual separation trees. -/
theorem node_enumerations_complete :
    recursiveNodes.toFinset = nonRootPrefixes recursiveWords ∧
      finalNodes.toFinset = nonRootPrefixes finalWords := by
  decide

/-- There are twelve recursive child entries and twenty-four final child entries. -/
theorem node_counts : recursiveNodes.length = 12 ∧ finalNodes.length = 24 := by
  norm_num [recursiveNodes, finalNodes]

def recursiveNode (i : Fin 12) : List Bool := recursiveNodes[i.val]!
def finalNode (i : Fin 24) : List Bool := finalNodes[i.val]!

/-- Paper `list:edgeparameters`: internal parameter two and leaf parameter four/five. -/
def requestedConnectivity (leaves : List (List Bool)) (word : List Bool) : ℝ :=
  if word ∈ leaves then (if word.getLast! then 5 else 4) else 2

/-- The extraction part of the charge, excluding history and right-edge charges. -/
def extractionCharge (leaves : List (List Bool)) (reservation : List Bool → ℝ)
    (listCase : Bool) (θ : ℝ) (word : List Bool) : ℝ :=
  let q := requestedConnectivity leaves word
  if listCase then
    (if word ∈ leaves then normalizedLoss q θ (reservation word) else 5 * q / 2)
  else 2 * q

/-- The coefficient of the input threshold, before its additive one. -/
def inputThresholdCoefficient (leaves : List (List Bool))
    (reservation : List Bool → ℝ) (listCase : Bool) (word : List Bool) : ℝ :=
  let ν : ℝ := if listCase then (if word ∈ leaves then reservation word + 2 else 4) else 4
  ν * requestedConnectivity leaves word

/-- The district entry margin, using the parent word for the accumulated charge. -/
def districtMargin (leaves : List (List Bool)) (reservation : List Bool → ℝ)
    (listCase : Bool) (base θ : ℝ) (word : List Bool) : ℝ :=
  base - pathCost leaves reservation listCase θ word.dropLast -
    historyCoefficient * θ - extractionCharge leaves reservation listCase θ word -
    1 - (52001 : ℝ) / 1000 * θ

/-- The extraction entry margin, before the threshold's additive one. -/
def extractionMargin (leaves : List (List Bool)) (reservation : List Bool → ℝ)
    (listCase : Bool) (base θ : ℝ) (word : List Bool) : ℝ :=
  base - pathCost leaves reservation listCase θ word.dropLast -
    historyCoefficient * θ - inputThresholdCoefficient leaves reservation listCase word

/-- Paper `list:recursiveentries`: recursive district entry margin. -/
def recursiveDistrictMargin (listCase : Bool) (θ : ℝ) (word : List Bool) : ℝ :=
  districtMargin recursiveWords recursiveReservation listCase
    (recursiveCoefficient listCase - initialHostLoss listCase) θ word

/-- Paper `list:recursiveentries`: recursive extraction entry margin. -/
def recursiveExtractionMargin (listCase : Bool) (θ : ℝ) (word : List Bool) : ℝ :=
  extractionMargin recursiveWords recursiveReservation listCase
    (recursiveCoefficient listCase - initialHostLoss listCase) θ word

/-- Paper `list:finalentries`: final district entry margin (`θ = 1`). -/
def finalDistrictMargin (listCase : Bool) (word : List Bool) : ℝ :=
  districtMargin finalWords finalReservation listCase
    (historyCoefficient + finalCoefficient listCase) 1 word

/-- Paper `list:finalentries`: final extraction entry margin (`θ = 1`). -/
def finalExtractionMargin (listCase : Bool) (word : List Bool) : ℝ :=
  extractionMargin finalWords finalReservation listCase
    (historyCoefficient + finalCoefficient listCase) 1 word

/-- Exact recursive district minima, computed from the definitions above. -/
def recursiveDistrictMinimum (listCase : Bool) : ℝ :=
  if listCase then 5654878297 / 101500000 else 24167 / 500

/-- Exact recursive extraction minima, computed from the definitions above. -/
def recursiveExtractionMinimum (listCase : Bool) : ℝ :=
  if listCase then 8077 / 1000 else 17917 / 125

/-- Exact final district minima, computed from the definitions above. -/
def finalDistrictMinimum (listCase : Bool) : ℝ :=
  if listCase then 2024124815783 / 38915448000 else 609683 / 13000

/-- Exact final extraction minima, computed from the definitions above. -/
def finalExtractionMinimum (listCase : Bool) : ℝ :=
  if listCase then 22949861824403 / 2432215500000 else 146087 / 1625

/-- The strict recursive district lower bounds displayed in Appendix A.2. -/
def recursiveDistrictLower (listCase : Bool) : ℝ :=
  if listCase then 5571 / 100 else 4833 / 100

/-- The strict recursive extraction lower bounds displayed in Appendix A.2. -/
def recursiveExtractionLower (listCase : Bool) : ℝ :=
  if listCase then 807 / 100 else 14333 / 100

/-- The strict final district lower bounds displayed in Appendix A.2. -/
def finalDistrictLower (listCase : Bool) : ℝ :=
  if listCase then 5201 / 100 else 4689 / 100

/-- The strict final extraction lower bounds displayed in Appendix A.2. -/
def finalExtractionLower (listCase : Bool) : ℝ :=
  if listCase then 943 / 100 else 8989 / 100

set_option maxRecDepth 8192 in
/-- Every recursive child clears the exact claimed minima at the endpoint `θ = 2`. -/
theorem recursive_endpoint_minima (listCase : Bool) (i : Fin 12) :
    recursiveDistrictMinimum listCase ≤ recursiveDistrictMargin listCase 2 (recursiveNode i) ∧
      recursiveExtractionMinimum listCase ≤
        recursiveExtractionMargin listCase 2 (recursiveNode i) := by
  cases listCase <;> fin_cases i <;>
    norm_num [recursiveDistrictMinimum, recursiveExtractionMinimum,
      recursiveDistrictMargin, recursiveExtractionMargin, districtMargin,
      extractionMargin, extractionCharge, inputThresholdCoefficient,
      requestedConnectivity, recursiveNode, recursiveNodes, recursiveWords,
      recursiveReservation, recursiveCoefficient, ordinaryRecursiveCoefficient,
      listRecursiveCoefficient, initialHostLoss, pathCost, normalizedLoss,
      prefixA, prefixD, historyCoefficient, List.cons_ne_nil]

set_option maxRecDepth 8192 in
/-- Every final child clears the exact claimed minima at its fixed endpoint `θ = 1`. -/
theorem final_endpoint_minima (listCase : Bool) (i : Fin 24) :
    finalDistrictMinimum listCase ≤ finalDistrictMargin listCase (finalNode i) ∧
      finalExtractionMinimum listCase ≤ finalExtractionMargin listCase (finalNode i) := by
  cases listCase <;> fin_cases i <;>
    norm_num [finalDistrictMinimum, finalExtractionMinimum, finalDistrictMargin,
      finalExtractionMargin, districtMargin, extractionMargin, extractionCharge,
      inputThresholdCoefficient, requestedConnectivity, finalNode, finalNodes,
      finalWords, finalReservation, finalCoefficient, ordinaryFinalCoefficient,
      listFinalCoefficient, pathCost, normalizedLoss, prefixA, prefixD,
      historyCoefficient, List.cons_ne_nil]

set_option maxRecDepth 8192 in
/-- The recursive minima are attained at the words stated in Appendix A.2. -/
theorem recursive_minima_attained (listCase : Bool) :
    [true, true, true] ∈ recursiveNodes ∧
      recursiveDistrictMargin listCase 2 [true, true, true] =
        recursiveDistrictMinimum listCase ∧
      (if listCase then [true, false] else [true, true, true]) ∈ recursiveNodes ∧
      recursiveExtractionMargin listCase 2
        (if listCase then [true, false] else [true, true, true]) =
          recursiveExtractionMinimum listCase := by
  cases listCase <;>
    norm_num [recursiveDistrictMinimum, recursiveExtractionMinimum,
      recursiveDistrictMargin, recursiveExtractionMargin, districtMargin,
      extractionMargin, extractionCharge, inputThresholdCoefficient,
      requestedConnectivity, recursiveNodes, recursiveWords,
      recursiveReservation, recursiveCoefficient, ordinaryRecursiveCoefficient,
      listRecursiveCoefficient, initialHostLoss, pathCost, normalizedLoss,
      prefixA, prefixD, historyCoefficient, List.cons_ne_nil]

set_option maxRecDepth 8192 in
/-- The final minima are attained at the words stated in Appendix A.2. -/
theorem final_minima_attained (listCase : Bool) :
    [true, true, true, true] ∈ finalNodes ∧
      finalDistrictMargin listCase [true, true, true, true] =
        finalDistrictMinimum listCase ∧
      (if listCase then [true, true, false] else [true, true, true, true]) ∈ finalNodes ∧
      finalExtractionMargin listCase
        (if listCase then [true, true, false] else [true, true, true, true]) =
          finalExtractionMinimum listCase := by
  cases listCase <;>
    norm_num [finalDistrictMinimum, finalExtractionMinimum, finalDistrictMargin,
      finalExtractionMargin, districtMargin, extractionMargin, extractionCharge,
      inputThresholdCoefficient, requestedConnectivity, finalNodes,
      finalWords, finalReservation, finalCoefficient, ordinaryFinalCoefficient,
      listFinalCoefficient, pathCost, normalizedLoss, prefixA, prefixD,
      historyCoefficient, List.cons_ne_nil]

/-- Appendix A.2's printed recursive strict bounds are below the exact minima. -/
theorem recursive_table_below_minima (listCase : Bool) :
    recursiveDistrictLower listCase < recursiveDistrictMinimum listCase ∧
      recursiveExtractionLower listCase < recursiveExtractionMinimum listCase := by
  cases listCase <;>
    norm_num [recursiveDistrictLower, recursiveExtractionLower,
      recursiveDistrictMinimum, recursiveExtractionMinimum]

/-- Appendix A.2's printed final strict bounds are below the exact minima. -/
theorem final_table_below_minima (listCase : Bool) :
    finalDistrictLower listCase < finalDistrictMinimum listCase ∧
      finalExtractionLower listCase < finalExtractionMinimum listCase := by
  cases listCase <;>
    norm_num [finalDistrictLower, finalExtractionLower,
      finalDistrictMinimum, finalExtractionMinimum]

/-- The complete recursive table is verified at `θ = 2`, including all child entries. -/
theorem recursive_endpoint_table (listCase : Bool) (i : Fin 12) :
    recursiveDistrictLower listCase < recursiveDistrictMargin listCase 2 (recursiveNode i) ∧
      recursiveExtractionLower listCase <
        recursiveExtractionMargin listCase 2 (recursiveNode i) := by
  exact ⟨lt_of_lt_of_le (recursive_table_below_minima listCase).1
      (recursive_endpoint_minima listCase i).1,
    lt_of_lt_of_le (recursive_table_below_minima listCase).2
      (recursive_endpoint_minima listCase i).2⟩

/-- The complete final table is verified at `θ = 1`, including all child entries. -/
theorem final_endpoint_table (listCase : Bool) (i : Fin 24) :
    finalDistrictLower listCase < finalDistrictMargin listCase (finalNode i) ∧
      finalExtractionLower listCase < finalExtractionMargin listCase (finalNode i) := by
  exact ⟨lt_of_lt_of_le (final_table_below_minima listCase).1
      (final_endpoint_minima listCase i).1,
    lt_of_lt_of_le (final_table_below_minima listCase).2
      (final_endpoint_minima listCase i).2⟩

set_option maxRecDepth 8192 in
/--
Paper `list:recursiveentries`: the actual recursive margins are nonincreasing
up to the worst endpoint two. This exact quadratic proof in particular covers
the paper's interval `[1,2]`, without assuming a numerical sample proves monotonicity.
-/
theorem recursive_entry_antitone (listCase : Bool) (i : Fin 12)
    {θ₁ θ₂ : ℝ} (horder : θ₁ ≤ θ₂) (hupper : θ₂ ≤ 2) :
    recursiveDistrictMargin listCase θ₂ (recursiveNode i) ≤
        recursiveDistrictMargin listCase θ₁ (recursiveNode i) ∧
      recursiveExtractionMargin listCase θ₂ (recursiveNode i) ≤
        recursiveExtractionMargin listCase θ₁ (recursiveNode i) := by
  have hquadratic : 0 ≤ (θ₂ - θ₁) * (4 - θ₂ - θ₁) :=
    mul_nonneg (sub_nonneg.mpr horder) (by linarith)
  cases listCase <;> fin_cases i <;> constructor <;>
    norm_num [recursiveDistrictMargin, recursiveExtractionMargin, districtMargin,
      extractionMargin, extractionCharge, inputThresholdCoefficient,
      requestedConnectivity, recursiveNode, recursiveNodes, recursiveWords,
      recursiveReservation, recursiveCoefficient, ordinaryRecursiveCoefficient,
      listRecursiveCoefficient, initialHostLoss, pathCost, normalizedLoss,
      prefixA, prefixD, historyCoefficient, List.cons_ne_nil] <;>
    nlinarith [hquadratic]

/-- The recursive strict table holds throughout the paper's parameter range. -/
theorem recursive_entry_table (listCase : Bool) (i : Fin 12)
    {θ : ℝ} (hupper : θ ≤ 2) :
    recursiveDistrictLower listCase < recursiveDistrictMargin listCase θ (recursiveNode i) ∧
      recursiveExtractionLower listCase <
        recursiveExtractionMargin listCase θ (recursiveNode i) := by
  have hmono := recursive_entry_antitone listCase i hupper (le_refl (2 : ℝ))
  exact ⟨lt_of_lt_of_le (recursive_endpoint_table listCase i).1 hmono.1,
    lt_of_lt_of_le (recursive_endpoint_table listCase i).2 hmono.2⟩

/-- Paper `list:recursiveentries`: the positive margins absorb the input threshold's one. -/
theorem recursive_entry_ready (listCase : Bool) (i : Fin 12) {θ a : ℝ}
    (hupper : θ ≤ 2) (ha : 1 ≤ a) :
    0 < recursiveDistrictMargin listCase θ (recursiveNode i) ∧
      1 < a * recursiveExtractionMargin listCase θ (recursiveNode i) := by
  have htable := recursive_entry_table listCase i hupper
  have hD : 0 < recursiveDistrictLower listCase := by
    cases listCase <;> norm_num [recursiveDistrictLower]
  have hleast : (807 : ℝ) / 100 ≤ recursiveExtractionLower listCase := by
    cases listCase <;> norm_num [recursiveExtractionLower]
  have hT := lt_of_le_of_lt hleast htable.2
  have hscaled := mul_lt_mul_of_pos_left hT (by linarith : 0 < a)
  exact ⟨lt_trans hD htable.1, by nlinarith⟩

/-- Paper `list:finalentries`: the positive final margins absorb the input threshold's one. -/
theorem final_entry_ready (listCase : Bool) (i : Fin 24) {t : ℝ} (ht : 1 ≤ t) :
    0 < finalDistrictMargin listCase (finalNode i) ∧
      1 < t * finalExtractionMargin listCase (finalNode i) := by
  have htable := final_endpoint_table listCase i
  have hD : 0 < finalDistrictLower listCase := by
    cases listCase <;> norm_num [finalDistrictLower]
  have hleast : (943 : ℝ) / 100 ≤ finalExtractionLower listCase := by
    cases listCase <;> norm_num [finalExtractionLower]
  have hT := lt_of_le_of_lt hleast htable.2
  have hscaled := mul_lt_mul_of_pos_left hT (by linarith : 0 < t)
  exact ⟨lt_trans hD htable.1, by nlinarith⟩

/-- A finite, exact Taylor lower bound used for paper `finite:uniform`. -/
theorem exp_five_gt_148 : (148 : ℝ) < Real.exp 5 := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 20
  have hcalc : (148 : ℝ) <
      ∑ i ∈ Finset.range 20, (5 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact lt_of_lt_of_le hcalc hsum

/-- The reserve estimate uses an exact lower bound for `exp 20`, not a float. -/
theorem exp_twenty_lower : (479785216 : ℝ) < Real.exp 20 := by
  have hexp := Real.exp_nat_mul (5 : ℝ) 4
  norm_num at hexp
  calc
    (479785216 : ℝ) = (148 : ℝ) ^ 4 := by norm_num
    _ < Real.exp 5 ^ 4 := pow_lt_pow_left₀ exp_five_gt_148 (by norm_num) (by norm_num)
    _ = Real.exp 20 := hexp.symm

/-- Paper `finite:uniform`: an analytic bound that discharges Assembly's rational slack. -/
theorem exponential_reserve_bound :
    (10001 : ℝ) * Real.exp (-20) < (21 : ℝ) / 1000000 := by
  have hdiv : (10001 : ℝ) / Real.exp 20 < (21 : ℝ) / 1000000 := by
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    have h := exp_twenty_lower
    nlinarith
  simpa only [Real.exp_neg, div_eq_mul_inv] using hdiv

/-- Paper `list:psi`: a fourth Taylor term already exceeds the arithmetic threshold. -/
theorem exp_740_gt_arithmetic_threshold : (10 : ℝ) ^ 10 < Real.exp 740 := by
  have h := Real.pow_div_factorial_le_exp (740 : ℝ) (by norm_num) 4
  norm_num [Nat.factorial] at h
  nlinarith

/-- The paper's natural-number additive-reserve threshold `a_0`. -/
def paperReserveThreshold : ℕ := ⌈Real.exp (740 : ℝ)⌉₊

/-- The paper's `a_0` lies above the finite certificate threshold `10^10`. -/
theorem paper_reserve_threshold_large :
    (10 : ℝ) ^ 10 < (paperReserveThreshold : ℝ) := by
  exact lt_of_lt_of_le exp_740_gt_arithmetic_threshold (Nat.le_ceil _)

/-- The upper rounding bound for `a_0` used in paper `finite:uniform`. -/
theorem paper_reserve_threshold_upper :
    (paperReserveThreshold : ℝ) ≤ Real.exp 740 + 1 := by
  exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt (Real.exp_pos _)))

/-- Paper `finite:uniform`: the explicit large-order reserve ratio. -/
theorem large_order_reserve_ratio :
    ((10000 : ℝ) * Real.exp 740 + 12300) / (Real.exp 760 - 1) <
      10001 * Real.exp (-20) := by
  have hden : 0 < Real.exp (760 : ℝ) - 1 := by
    have h := Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 760 by norm_num)
    linarith
  have hcancel :
      (10001 * Real.exp (-20)) * (Real.exp 760 - 1) =
        10001 * Real.exp 740 - 10001 * Real.exp (-20) := by
    rw [show (760 : ℝ) = 740 + 20 by norm_num, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  apply (div_lt_iff₀ hden).2
  rw [hcancel]
  have hlarge := exp_740_gt_arithmetic_threshold
  have hsmall := exponential_reserve_bound
  norm_num at hlarge
  nlinarith

/-- Paper `finite:uniform`: the entire additive numerator is negligible for `log t > 760`. -/
theorem finite_reserve_over_large_h {M h : ℝ} (hM : M ≤ 300)
    (hh : Real.exp 760 - 1 < h) :
    (M + 10000 * (paperReserveThreshold : ℝ) + 2000) / h <
      10001 * Real.exp (-20) := by
  have hden : 0 < Real.exp (760 : ℝ) - 1 := by
    have h := Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 760 by norm_num)
    linarith
  have hhpos : 0 < h := lt_trans hden hh
  have hnum : M + 10000 * (paperReserveThreshold : ℝ) + 2000 ≤
      10000 * Real.exp 740 + 12300 := by
    have hceil := paper_reserve_threshold_upper
    nlinarith
  have hratio := (div_lt_iff₀ hden).mp large_order_reserve_ratio
  have hscale : (10001 * Real.exp (-20)) * (Real.exp 760 - 1) <
      (10001 * Real.exp (-20)) * h :=
    mul_lt_mul_of_pos_left hh (by positivity)
  apply (div_lt_iff₀ hhpos).2
  exact lt_of_le_of_lt hnum (lt_trans hratio hscale)

/-- Paper `finite:uniform`: the same reserve comparison in the paper's logarithmic domain. -/
theorem finite_reserve_of_log_large {M h : ℝ} (hM : M ≤ 300)
    (hh : 1 ≤ h) (hlog : 760 < Real.log (h + 1)) :
    (M + 10000 * (paperReserveThreshold : ℝ) + 2000) / h <
      10001 * Real.exp (-20) := by
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_log (by linarith : 0 < h + 1)] at hexp
  apply finite_reserve_over_large_h hM
  linarith

/-- Paper final proof: the actual exponential reserve preserves both advertised decimal bounds. -/
theorem leading_coefficients_with_exponential_reserve :
    ordinaryLeadingCoefficient + 10001 * Real.exp (-20) < (199412 : ℝ) / 1000 ∧
      listLeadingCoefficient + 10001 * Real.exp (-20) < (218784 : ℝ) / 1000 := by
  exact ⟨ordinary_bound_with_reserve (le_of_lt exponential_reserve_bound),
    list_bound_with_reserve (le_of_lt exponential_reserve_bound)⟩

assert_no_sorry node_enumerations_complete
assert_no_sorry recursive_endpoint_minima
assert_no_sorry final_endpoint_minima
assert_no_sorry recursive_minima_attained
assert_no_sorry final_minima_attained
assert_no_sorry recursive_endpoint_table
assert_no_sorry final_endpoint_table
assert_no_sorry recursive_entry_antitone
assert_no_sorry recursive_entry_table
assert_no_sorry recursive_entry_ready
assert_no_sorry final_entry_ready
assert_no_sorry exponential_reserve_bound
assert_no_sorry finite_reserve_over_large_h
assert_no_sorry finite_reserve_of_log_large
assert_no_sorry leading_coefficients_with_exponential_reserve

#print axioms recursive_entry_table
#print axioms final_endpoint_table
#print axioms exponential_reserve_bound
#print axioms finite_reserve_of_log_large

end

end HadwigerConstant.Arithmetic.EntryMargins
