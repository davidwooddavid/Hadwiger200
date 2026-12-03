import HadwigerConstant.Arithmetic.EntryMargins
import HadwigerConstant.Separation.Parameter

/-! # Exact scale, child connectivity and colouring charges for recursive weaving -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Arithmetic.Assembly Arithmetic.EntryMargins Separation
open scoped Classical
noncomputable section

def colourKind (listCase : Bool) : ColouringKind := if listCase then .list else .ordinary

def psi (listCase : Bool) (a h : ℕ) : ℝ :=
  historyCoefficient*h + recursiveCoefficient listCase*a +
    10000*(min a paperReserveThreshold : ℕ)

def requested (word : List Bool) : ℕ :=
  if word ∈ recursiveWords then (if word.getLast! then 5 else 4) else 2

def charge (listCase : Bool) (θ : ℝ) (word : List Bool) : ℝ :=
  extractionCharge recursiveWords recursiveReservation listCase θ word

def threshold (listCase : Bool) (word : List Bool) : ℝ :=
  inputThresholdCoefficient recursiveWords recursiveReservation listCase word

def cost (listCase : Bool) (θ : ℝ) (word : List Bool) : ℝ :=
  pathCost recursiveWords recursiveReservation listCase θ word

lemma requested_cast (word : List Bool) :
    (requested word : ℝ) = requestedConnectivity recursiveWords word := by
  unfold requested requestedConnectivity
  split_ifs <;> norm_num

lemma normalized_loss_scaling {q θ a σ : ℝ} (ha : a ≠ 0) :
    normalizedLoss (q*a) (θ*a) σ = a*normalizedLoss q θ σ := by
  unfold normalizedLoss
  by_cases hq : q = 0
  · subst q; simp; ring
  · field_simp
    <;> ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The exact child edge recurrence, including the extra a loss on a
right child. All twelve child words are covered. -/
lemma cost_edge (listCase : Bool) (θ : ℝ) (i : Fin 12) :
    cost listCase θ (recursiveNode i) = cost listCase θ (recursiveNode i).dropLast +
      historyCoefficient*θ + charge listCase θ (recursiveNode i) +
        (if (recursiveNode i).getLast! then 1 else 0) := by
  cases listCase <;> fin_cases i <;>
    norm_num [cost, charge, recursiveNode, recursiveNodes, pathCost, extractionCharge,
      requestedConnectivity, recursiveWords, recursiveReservation, normalizedLoss,
      prefixA, prefixD, List.cons_ne_nil] <;> ring

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma requested_node_bounds (i : Fin 12) : 2 ≤ requested (recursiveNode i) ∧ requested (recursiveNode i) ≤ 5 := by
  fin_cases i <;> norm_num [requested, recursiveNode, recursiveNodes, recursiveWords, List.cons_ne_nil]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma requested_leaf_bounds (i : Fin 7) :
    4 ≤ requested (recursiveWord i) ∧ requested (recursiveWord i) ≤ 5 ∧
      9 ≤ recursiveReservation (recursiveWord i) := by
  fin_cases i <;> norm_num [requested, recursiveWord, recursiveWords, recursiveReservation, List.cons_ne_nil]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- All seven accumulated charges are monotone up to the worst endpoint.
The quadratic comparison is exact on the full interval, not sampled. -/
lemma leaf_cost_mono (listCase : Bool) (i : Fin 7) {θ₁ θ₂ : ℝ}
    (hOrder : θ₁ ≤ θ₂) (hUpper : θ₂ ≤ 2) :
    cost listCase θ₁ (recursiveWord i) ≤ cost listCase θ₂ (recursiveWord i) := by
  have hQuadratic : 0 ≤ (θ₂-θ₁)*(4-θ₂-θ₁) :=
    mul_nonneg (sub_nonneg.mpr hOrder) (by linarith)
  cases listCase <;> fin_cases i <;>
    norm_num [cost, recursiveWord, pathCost, recursiveWords, recursiveReservation,
      normalizedLoss, prefixA, prefixD, historyCoefficient, List.cons_ne_nil] <;>
    nlinarith [hQuadratic]

/-- The integer child domain in11.1. The doubled last inequality is
exactly m_child<=13.5*a_child. -/
lemma child_domain {a child h : ℕ} (ha : 1 ≤ a) (hah : a ≤ h) (hha : h ≤ 2*a)
    (hLow : (39 : ℝ)/100*a < child) (hHigh : (child : ℝ) < (56 : ℝ)/100*a) :
    1 ≤ child ∧ child < a ∧ child ≤ h ∧ h ≤ 6*child ∧
      child ≤ 4*a-child ∧ 4*a-child ≤ 4*h ∧ 2*(4*a-child) ≤ 27*child := by
  have hLowNat : 39*a < 100*child := by exact_mod_cast (show (39 : ℝ)*a < 100*child by nlinarith)
  have hHighNat : 100*child < 56*a := by exact_mod_cast (show (100 : ℝ)*child < 56*a by nlinarith)
  omega

assert_no_sorry requested_cast
assert_no_sorry normalized_loss_scaling
assert_no_sorry cost_edge
assert_no_sorry requested_node_bounds
assert_no_sorry requested_leaf_bounds
assert_no_sorry leaf_cost_mono
assert_no_sorry child_domain
#print axioms leaf_cost_mono
end
end HadwigerConstant.Recursion
