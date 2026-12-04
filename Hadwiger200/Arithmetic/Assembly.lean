import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry

/-!
# Exact arithmetic for the seven-piece and thirteen-piece assemblies

The paper references in this file are labels in `paper/main.tex`, pinned to
the source snapshot recorded by the root project. All quotients below are
exact real numbers. This file verifies arithmetic, not the graph-theoretic
lemmas that supply the corresponding hypotheses.
-/

namespace HadwigerConstant.Arithmetic.Assembly

noncomputable section

open scoped BigOperators

/-- Paper `list:recursiveconstants` and `list:psi`: `x = 18.628`. -/
def historyCoefficient : ℝ := 4657 / 250

/-- Paper `list:recursiveconstants`: the ordinary recursive coefficient. -/
def ordinaryRecursiveCoefficient : ℝ := 72151 / 250

/-- Paper `list:recursiveconstants`: the list recursive coefficient. -/
def listRecursiveCoefficient : ℝ := 306589 / 1000

/-- Paper `list:recursiveconstants`: the initial host loss `I`. -/
def initialHostLoss (listCase : Bool) : ℝ := if listCase then 10 else 7 / 2

/-- Paper `list:recursiveconstants`: select the coefficient for each case. -/
def recursiveCoefficient (listCase : Bool) : ℝ :=
  if listCase then listRecursiveCoefficient else ordinaryRecursiveCoefficient

/-- The reserved-palette parameter in paper `ext2:loss`. -/
def prefixA (σ : ℝ) : ℝ := σ / (2 * (σ - 1))

/-- The quadratic reserved-palette parameter in paper `ext2:loss`. -/
def prefixD (σ : ℝ) : ℝ := prefixA σ ^ 2 / (2 * (1 - prefixA σ))

/-- Paper `list:normalisedloss`, with all decimals expanded as rationals. -/
def normalizedLoss (q θ σ : ℝ) : ℝ :=
  (2 + prefixA σ / 2) * q + prefixA σ * θ -
    prefixD σ * θ ^ 2 / q + θ / 1000000

/-- Paper `list:leadingconstants`: the ordinary final-tree coefficient. -/
def ordinaryFinalCoefficient : ℝ := 587547 / 3250

/-- Paper `list:leadingconstants`: the list final-tree coefficient. -/
def listFinalCoefficient : ℝ := 463803514492403 / 2432215500000

/-- The `σ = 51`, `k = 4t` initial list-host charge in Section 12. -/
def listInitialHostLoss : ℝ := normalizedLoss 4 1 51

/-- Paper `list:leadingconstants`: `M_χ`. -/
def ordinaryLeadingCoefficient : ℝ := historyCoefficient + ordinaryFinalCoefficient

/-- Paper `list:leadingconstants`: `M_ℓ`. -/
def listLeadingCoefficient : ℝ :=
  listInitialHostLoss + historyCoefficient + listFinalCoefficient

/-- Paper `list:recursiveconstants`: the displayed terminating decimals are exact. -/
theorem recursive_coefficients_exact :
    ordinaryRecursiveCoefficient = (288604 : ℝ) / 1000 ∧
      listRecursiveCoefficient = (306589 : ℝ) / 1000 := by
  norm_num [ordinaryRecursiveCoefficient, listRecursiveCoefficient]

/-- Paper `list:recursiveconstants`: the coefficients and host margins are positive. -/
theorem recursive_coefficient_pos (listCase : Bool) :
    0 < recursiveCoefficient listCase := by
  cases listCase <;>
    norm_num [recursiveCoefficient, ordinaryRecursiveCoefficient, listRecursiveCoefficient]

/-- Section 12, the calculation immediately before `list:leadingconstants`. -/
theorem sigma51_parameters :
    prefixA 51 = (51 : ℝ) / 100 ∧ prefixD 51 = (2601 : ℝ) / 9800 := by
  norm_num [prefixA, prefixD]

/-- Section 12, the initial list-host charge `H_ℓ`. -/
theorem list_initial_host_loss_exact :
    listInitialHostLoss = (463718799 : ℝ) / 49000000 := by
  norm_num [listInitialHostLoss, normalizedLoss, prefixA, prefixD]

/-- Paper `list:leadingconstants`: the exact ordinary leading coefficient. -/
theorem ordinary_leading_exact :
    ordinaryLeadingCoefficient = (324044 : ℝ) / 1625 := by
  norm_num [ordinaryLeadingCoefficient, historyCoefficient, ordinaryFinalCoefficient]

/-- Paper `list:leadingconstants`: the exact list leading coefficient. -/
theorem list_leading_exact :
    listLeadingCoefficient = (52148588934125863 : ℝ) / 238357119000000 := by
  norm_num [listLeadingCoefficient, listInitialHostLoss, normalizedLoss,
    prefixA, prefixD, historyCoefficient, listFinalCoefficient]

/-- Paper final proof: the rational ordinary coefficient is below `199.412 < 200`. -/
theorem ordinary_leading_bounds :
    ordinaryLeadingCoefficient < (199412 : ℝ) / 1000 ∧
      (199412 : ℝ) / 1000 < 200 := by
  rw [ordinary_leading_exact]
  norm_num

/-- Paper final proof: the rational list coefficient is below `218.784 < 219`. -/
theorem list_leading_bounds :
    listLeadingCoefficient < (218784 : ℝ) / 1000 ∧
      (218784 : ℝ) / 1000 < 219 := by
  rw [list_leading_exact]
  norm_num

/-- Paper final proof: a sufficient rational bound for the later exponential reserve. -/
theorem ordinary_bound_with_reserve {reserve : ℝ}
    (hreserve : reserve ≤ (21 : ℝ) / 1000000) :
    ordinaryLeadingCoefficient + reserve < (199412 : ℝ) / 1000 := by
  rw [ordinary_leading_exact]
  linarith

/-- Paper final proof: a sufficient rational bound for the later exponential reserve. -/
theorem list_bound_with_reserve {reserve : ℝ}
    (hreserve : reserve ≤ (21 : ℝ) / 1000000) :
    listLeadingCoefficient + reserve < (218784 : ℝ) / 1000 := by
  rw [list_leading_exact]
  linarith

/-- Appendix `app:groupedparameters`: the final rounding costs fit in the reserve. -/
theorem final_rounding_costs :
    4 * ordinaryRecursiveCoefficient = (1154416 : ℝ) / 1000 ∧
      4 * listRecursiveCoefficient = (1226356 : ℝ) / 1000 ∧
      4 * ordinaryRecursiveCoefficient < 1400 ∧
      4 * listRecursiveCoefficient < 1400 ∧ (1400 : ℝ) < 2000 := by
  norm_num [ordinaryRecursiveCoefficient, listRecursiveCoefficient]

/-- Paper `list:F` and Appendix A.2: the inner host clears the knitting coefficient. -/
theorem inner_host_coefficient (listCase : Bool) :
    (285 : ℝ) < recursiveCoefficient listCase - initialHostLoss listCase := by
  cases listCase <;>
    norm_num [recursiveCoefficient, initialHostLoss,
      ordinaryRecursiveCoefficient, listRecursiveCoefficient]

/-- Paper `list:bound`: the list initial-host input threshold has coefficient `212`. -/
theorem list_initial_threshold : (212 : ℝ) < listLeadingCoefficient := by
  rw [list_leading_exact]
  norm_num

/-- Paper `list:bound`: contraction-criticality supplies a `4t`-connected ordinary host. -/
theorem ordinary_critical_host_coefficient :
    (4 : ℝ) < 2 * ordinaryLeadingCoefficient / 27 := by
  rw [ordinary_leading_exact]
  norm_num

/-- Paper `list:weaving`: the `j > h` junction charge is below both recursive coefficients. -/
theorem junction_large_coefficient (listCase : Bool) :
    (30 : ℝ) + (27 / 2) * (47 / 2 - historyCoefficient / 4) <
      recursiveCoefficient listCase := by
  cases listCase <;>
    norm_num [recursiveCoefficient, ordinaryRecursiveCoefficient,
      listRecursiveCoefficient, historyCoefficient]

/-- Paper `list:weaving`: the `j = h` junction case has coefficient margin above `32`. -/
theorem junction_equal_coefficient (listCase : Bool) :
    (32 : ℝ) < historyCoefficient + recursiveCoefficient listCase / 6 - 34 := by
  cases listCase <;>
    norm_num [recursiveCoefficient, ordinaryRecursiveCoefficient,
      listRecursiveCoefficient, historyCoefficient]

/-- Paper `list:finalcapacity` and `list:finalrounding`: rounding costs at most `4C`. -/
theorem final_capacity_after_rounding
    {C Z cost load t labels : ℝ} (hC : 0 ≤ C)
    (hcapacity : C * load + cost = Z) (hlabels : labels ≤ load * t + 4) :
    C * labels + cost * t ≤ Z * t + 4 * C := by
  calc
    C * labels + cost * t ≤ C * (load * t + 4) + cost * t :=
      add_le_add (mul_le_mul_of_nonneg_left hlabels hC) le_rfl
    _ = (C * load + cost) * t + 4 * C := by ring
    _ = Z * t + 4 * C := by rw [hcapacity]

/-- The final-tree reserve comparison in the proof of paper `list:bound`. -/
theorem final_threshold_after_rounding
    {C Z cost load t labels x R : ℝ} (hC : 0 ≤ C)
    (hcapacity : C * load + cost = Z) (hlabels : labels ≤ load * t + 4)
    (hreserve : 4 * C < 2000) :
    x * t + C * labels + R < (x + Z - cost) * t + R + 2000 := by
  have h := final_capacity_after_rounding hC hcapacity hlabels
  nlinarith

/-- Paper `list:childavailable`: sufficient recursive capacity after rounding. -/
theorem recursive_capacity_after_rounding
    {C I x θ cost worstCost load margin a labels : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hcapacity : C - (I + 2 * x + worstCost) - C * load = margin)
    (hmonotone : x * θ + cost ≤ 2 * x + worstCost)
    (hlabels : labels ≤ load * a + 3) (hrounding : 3 * C ≤ margin * a) :
    I * a + x * θ * a + cost * a + C * labels ≤ C * a := by
  have hlabels' := mul_le_mul_of_nonneg_left hlabels hC
  have hmonotone' := mul_le_mul_of_nonneg_right hmonotone ha
  have hcapacity' := congrArg (fun v : ℝ => v * a) hcapacity
  nlinarith

/-- Paper `list:recursiveleaves`, in the displayed order (`false = 0`). -/
def recursiveWords : List (List Bool) :=
  [[false, false, false], [false, false, true], [false, true, false],
   [false, true, true], [true, false], [true, true, false], [true, true, true]]

/-- Paper `list:finalleaves`, in the displayed order (`false = 0`). -/
def finalWords : List (List Bool) :=
  [[false, false, false, false], [false, false, false, true],
   [false, false, true, false], [false, false, true, true],
   [false, true, false], [false, true, true, false], [false, true, true, true],
   [true, false, false], [true, false, true, false], [true, false, true, true],
   [true, true, false], [true, true, true, false], [true, true, true, true]]

/-- The recursive reservation table in paper `app:groupedparameters`. -/
def recursiveReservation : List Bool → ℝ
  | [true, false] => 50
  | [false, false, false] | [false, true, false] => 39
  | [true, true, false] => 38
  | [false, false, true] | [false, true, true] | [true, true, true] => 30
  | _ => 0

/-- The final reservation table in paper `app:groupedparameters`. -/
def finalReservation : List Bool → ℝ
  | [false, true, false] | [true, false, false] | [true, true, false] => 31
  | [false, false, false, false] | [false, false, true, false] => 25
  | [false, true, true, false] | [true, false, true, false] |
      [true, true, true, false] => 24
  | [false, false, false, true] | [false, false, true, true] => 19
  | [false, true, true, true] | [true, false, true, true] |
      [true, true, true, true] => 18
  | _ => 0

/--
Fold the actual edge-charge recurrence, retaining the current prefix as state.
Paper `list:edgeparameters`, `list:recursiveloss` and `list:finalloss`.
The zero branch of a reservation function is never used at a leaf in the
displayed trees. Ordinary extractions have loss `2q`, internal list
extractions have loss `5q/2`, and list leaves use the exact reserved loss.
-/
def pathCost (leaves : List (List Bool)) (reservation : List Bool → ℝ)
    (listCase : Bool) (θ : ℝ) (word : List Bool) : ℝ :=
  (word.foldl (fun (state : List Bool × ℝ) bit =>
    let currentWord := state.1 ++ [bit]
    let q : ℝ := if currentWord ∈ leaves then (if bit then 5 else 4) else 2
    let extraction : ℝ := if listCase then
      (if currentWord ∈ leaves then normalizedLoss q θ (reservation currentWord) else 5 * q / 2)
      else 2 * q
    (currentWord, state.2 + historyCoefficient * θ + extraction + (if bit then 1 else 0)))
    ([], 0)).2

/-- Finite indexing of paper `list:recursiveleaves`. -/
def recursiveWord (i : Fin 7) : List Bool := recursiveWords[i.val]!

/-- Finite indexing of paper `list:finalleaves`. -/
def finalWord (i : Fin 13) : List Bool := finalWords[i.val]!

/-- The recursive path charge at the worst excluded order `θ = 2`. -/
def recursiveCost (listCase : Bool) (i : Fin 7) : ℝ :=
  pathCost recursiveWords recursiveReservation listCase 2 (recursiveWord i)

/-- The final path charge, with excluded order equal to the parent scale. -/
def finalCost (listCase : Bool) (i : Fin 13) : ℝ :=
  pathCost finalWords finalReservation listCase 1 (finalWord i)

/-- Paper `list:capacityidentity`: the fixed charge before allocating a leaf. -/
def recursiveOmega (listCase : Bool) (i : Fin 7) : ℝ :=
  initialHostLoss listCase + 2 * historyCoefficient + recursiveCost listCase i

/-- Paper `list:recurrenceslack`: total slack across the seven leaves. -/
def recursiveSurplus (listCase : Bool) : ℝ :=
  4 * recursiveCoefficient listCase - ∑ i : Fin 7, recursiveOmega listCase i

/-- Paper `list:capacityidentity`: equal sharing of total recursive slack. -/
def recursiveLoad (listCase : Bool) (i : Fin 7) : ℝ :=
  (recursiveCoefficient listCase - recursiveOmega listCase i -
    recursiveSurplus listCase / 7) / recursiveCoefficient listCase

/-- The selected final-tree coefficient from paper `list:finalweights`. -/
def finalCoefficient (listCase : Bool) : ℝ :=
  if listCase then listFinalCoefficient else ordinaryFinalCoefficient

/-- The actual thirteen final loads from paper `list:finalweights`. -/
def finalLoad (listCase : Bool) (i : Fin 13) : ℝ :=
  (finalCoefficient listCase - finalCost listCase i) / recursiveCoefficient listCase

/-- Paper `list:recursiveloss`: the worked ordinary charges in Section 11. -/
theorem ordinary_worked_path (θ : ℝ) :
    pathCost recursiveWords recursiveReservation false θ [true] =
      historyCoefficient * θ + 5 ∧
    pathCost recursiveWords recursiveReservation false θ [true, false] =
      2 * historyCoefficient * θ + 13 := by
  constructor <;> norm_num [pathCost, recursiveWords, List.cons_ne_nil] <;> ring

set_option maxRecDepth 8192 in
/-- Appendix `app:groupedparameters`: the exact ordinary recursive total. -/
theorem ordinary_recursive_omega_sum :
    (∑ i : Fin 7, recursiveOmega false i) = 54 * historyCoefficient + (297 : ℝ) / 2 := by
  norm_num [Fin.sum_univ_succ, recursiveOmega, initialHostLoss, recursiveCost,
    pathCost, List.cons_ne_nil, recursiveWords, recursiveWord, historyCoefficient]

set_option maxRecDepth 8192 in
/-- Appendix `app:groupedparameters`: the exact ordinary recursive surplus. -/
theorem ordinary_recursive_surplus : recursiveSurplus false = (1 : ℝ) / 250 := by
  rw [recursiveSurplus, ordinary_recursive_omega_sum]
  norm_num [recursiveCoefficient, ordinaryRecursiveCoefficient, historyCoefficient]

set_option maxRecDepth 8192 in
/-- Appendix `app:groupedparameters`: the exact list recursive surplus. -/
theorem list_recursive_surplus :
    recursiveSurplus true = (16933670581 : ℝ) / 4495333500000 := by
  norm_num [recursiveSurplus, Fin.sum_univ_succ, recursiveCoefficient,
    listRecursiveCoefficient, recursiveOmega, initialHostLoss, recursiveCost,
    pathCost, List.cons_ne_nil, recursiveWords, recursiveWord, recursiveReservation,
    normalizedLoss, prefixA, prefixD, historyCoefficient]

set_option maxRecDepth 8192 in
/-- Paper `list:finalloss`: the ordinary final total equals `49x + 283`. -/
theorem ordinary_final_cost_sum :
    (∑ i : Fin 13, finalCost false i) = 49 * historyCoefficient + 283 := by
  norm_num [Fin.sum_univ_succ, finalCost, pathCost, List.cons_ne_nil, finalWords, finalWord,
    historyCoefficient]

set_option maxRecDepth 8192 in
/-- Paper `list:finalweights`: the constants equal the actual tree averages. -/
theorem final_coefficient_average (listCase : Bool) :
    finalCoefficient listCase =
      (4 * recursiveCoefficient listCase + ∑ i : Fin 13, finalCost listCase i) / 13 := by
  cases listCase <;>
    norm_num [finalCoefficient, ordinaryFinalCoefficient, listFinalCoefficient,
      recursiveCoefficient, ordinaryRecursiveCoefficient, listRecursiveCoefficient,
      Fin.sum_univ_succ, finalCost, pathCost, List.cons_ne_nil, finalWords, finalWord, finalReservation,
      normalizedLoss, prefixA, prefixD, historyCoefficient]

/-- Paper `list:finalcapacity`: each final load has exactly zero unrounded slack. -/
theorem final_capacity_identity (listCase : Bool) (i : Fin 13) :
    recursiveCoefficient listCase * finalLoad listCase i + finalCost listCase i =
      finalCoefficient listCase := by
  unfold finalLoad
  field_simp [ne_of_gt (recursive_coefficient_pos listCase)]
  ring

/-- Paper `list:recursiveleaves` and `list:finalleaves`: seven and thirteen leaves. -/
theorem leaf_counts : recursiveWords.length = 7 ∧ finalWords.length = 13 := by
  norm_num [recursiveWords, finalWords]

/-- Paper `list:capacityidentity`: every recursive capacity margin is `Δ/7`. -/
theorem recursive_capacity_identity (listCase : Bool) (i : Fin 7) :
    recursiveCoefficient listCase - recursiveOmega listCase i -
      recursiveCoefficient listCase * recursiveLoad listCase i =
        recursiveSurplus listCase / 7 := by
  unfold recursiveLoad
  field_simp [ne_of_gt (recursive_coefficient_pos listCase)]
  ring

/-- Paper `list:recurrenceslack`: both exact surpluses have the displayed margin. -/
theorem recursive_margin_lower (listCase : Bool) :
    (538 : ℝ) / 1000000 < recursiveSurplus listCase / 7 := by
  cases listCase
  · rw [ordinary_recursive_surplus]
    norm_num
  · rw [list_recursive_surplus]
    norm_num

/-- Paper `list:childavailable`: the `3C` rounding error is absorbed for `a ≥ 10^10`. -/
theorem recursive_rounding_margin (listCase : Bool) {a : ℝ}
    (ha : (10 : ℝ) ^ 10 ≤ a) :
    3 * recursiveCoefficient listCase ≤ recursiveSurplus listCase / 7 * a := by
  cases listCase
  · rw [ordinary_recursive_surplus]
    norm_num [recursiveCoefficient, ordinaryRecursiveCoefficient] at *
    linarith
  · rw [list_recursive_surplus]
    norm_num [recursiveCoefficient, listRecursiveCoefficient] at *
    linarith

set_option maxRecDepth 8192 in
/-- Paper `list:recurrenceslack`: the actual seven loads sum to three. -/
theorem recursive_load_total (listCase : Bool) :
    (∑ i : Fin 7, recursiveLoad listCase i) = 3 := by
  cases listCase <;>
    norm_num [Fin.sum_univ_succ, recursiveLoad, recursiveSurplus, recursiveOmega,
      recursiveCoefficient, ordinaryRecursiveCoefficient, listRecursiveCoefficient,
      initialHostLoss, recursiveCost, pathCost, List.cons_ne_nil, recursiveWords,
      recursiveWord, recursiveReservation, normalizedLoss, prefixA, prefixD,
      historyCoefficient]

set_option maxRecDepth 8192 in
/-- Paper `list:finalweights`: the actual thirteen loads sum to four. -/
theorem final_load_total (listCase : Bool) :
    (∑ i : Fin 13, finalLoad listCase i) = 4 := by
  cases listCase <;>
    norm_num [Fin.sum_univ_succ, finalLoad, finalCoefficient,
      ordinaryFinalCoefficient, listFinalCoefficient, recursiveCoefficient,
      ordinaryRecursiveCoefficient, listRecursiveCoefficient, finalCost, pathCost,
      List.cons_ne_nil, finalWords, finalWord, finalReservation, normalizedLoss,
      prefixA, prefixD, historyCoefficient]

set_option maxRecDepth 8192 in
/-- Paper `list:recursivecounts`: rounding by three preserves the coarse child range. -/
theorem recursive_rounded_load_bounds (listCase : Bool) (i : Fin 7) :
    (39 : ℝ) / 100 < recursiveLoad listCase i - 3 / (10 : ℝ) ^ 10 ∧
      recursiveLoad listCase i + 3 / (10 : ℝ) ^ 10 < (56 : ℝ) / 100 := by
  cases listCase <;> fin_cases i <;>
    norm_num [Fin.sum_univ_succ, recursiveLoad, recursiveSurplus, recursiveOmega,
      recursiveCoefficient, ordinaryRecursiveCoefficient, listRecursiveCoefficient,
      initialHostLoss, recursiveCost, pathCost, List.cons_ne_nil, recursiveWords,
      recursiveWord, recursiveReservation, normalizedLoss, prefixA, prefixD,
      historyCoefficient]

set_option maxRecDepth 8192 in
/-- Paper `list:finalrounding`: rounding by four preserves the displayed child range. -/
theorem final_rounded_load_bounds (listCase : Bool) (i : Fin 13) :
    (2781 : ℝ) / 10000 < finalLoad listCase i - 4 / (10 : ℝ) ^ 10 ∧
      finalLoad listCase i + 4 / (10 : ℝ) ^ 10 < (3739 : ℝ) / 10000 := by
  cases listCase <;> fin_cases i <;>
    norm_num [finalLoad, finalCoefficient, ordinaryFinalCoefficient,
      listFinalCoefficient, recursiveCoefficient, ordinaryRecursiveCoefficient,
      listRecursiveCoefficient, finalCost, pathCost, List.cons_ne_nil, finalWords,
      finalWord, finalReservation, normalizedLoss, prefixA, prefixD, historyCoefficient]

set_option maxRecDepth 8192 in
/-- Appendix `app:groupedparameters`: the final rounded terminal ratio is below `13.382`. -/
theorem final_rounded_terminal_ratio (listCase : Bool) (i : Fin 13) :
    4 / (finalLoad listCase i - 4 / (10 : ℝ) ^ 10) - 1 < (13382 : ℝ) / 1000 := by
  cases listCase <;> fin_cases i <;>
    norm_num [finalLoad, finalCoefficient, ordinaryFinalCoefficient,
      listFinalCoefficient, recursiveCoefficient, ordinaryRecursiveCoefficient,
      listRecursiveCoefficient, finalCost, pathCost, List.cons_ne_nil, finalWords,
      finalWord, finalReservation, normalizedLoss, prefixA, prefixD, historyCoefficient]

assert_no_sorry ordinary_leading_exact
assert_no_sorry list_leading_exact
assert_no_sorry recursive_capacity_after_rounding
assert_no_sorry final_threshold_after_rounding
assert_no_sorry list_recursive_surplus
assert_no_sorry final_coefficient_average
assert_no_sorry recursive_load_total
assert_no_sorry final_load_total
assert_no_sorry recursive_rounded_load_bounds
assert_no_sorry final_rounded_load_bounds
assert_no_sorry final_rounded_terminal_ratio

#print axioms ordinary_bound_with_reserve
#print axioms recursive_capacity_after_rounding
#print axioms final_coefficient_average
#print axioms final_rounded_terminal_ratio

end

end HadwigerConstant.Arithmetic.Assembly
