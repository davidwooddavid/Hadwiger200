import HadwigerConstant.FiniteColouring.Parameters
import HadwigerConstant.Separation.OrdinaryExtraction

/-! # Supplying the exact extraction bound at every recursive child -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HadwigerConstant.FiniteColouring
open Graph Separation Arithmetic.Assembly Arithmetic.EntryMargins Recursion
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The ordinary, internal-list and reserved-list cases all give the
paper's actual child loss and threshold, at the fixed parent scale t. -/
theorem child_extraction (G : SimpleGraph V) (listCase : Bool) (i : Fin 24) {t : ℕ}
    (ha : 1 ≤ t)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    ExtractionBound G (colourKind listCase) (requested (finalNode i)*t)
      (t*charge listCase (finalNode i)) (t*threshold listCase (finalNode i)+1) := by
  let w := finalNode i
  let q := requested w
  have hq : 2 ≤ q := (requested_node_bounds i).1
  have hk : 1 ≤ q*t := Nat.mul_pos (by omega) (by omega)
  have hqCast : (q : ℝ) = requestedConnectivity finalWords w := requested_cast w
  cases listCase with
  | false =>
    have h := ordinary_bound G (q*t) hk
    have hCharge : charge false w = 2*(q : ℝ) := by
      simp only [charge, extractionCharge, Bool.false_eq_true, if_false]
      rw [← hqCast]
    have hThreshold : threshold false w = 4*(q : ℝ) := by
      simp only [threshold, inputThresholdCoefficient, Bool.false_eq_true, if_false]
      rw [← hqCast]
    have hE : 2*(q*t : ℕ) = (t : ℝ)*charge false w := by rw [Nat.cast_mul, hCharge]; ring
    have hT : 4*(q*t : ℕ)+1 = (t : ℝ)*threshold false w+1 := by rw [Nat.cast_mul, hThreshold]; ring
    rw [hE, hT] at h
    exact h
  | true =>
    by_cases hLeaf : w ∈ finalWords
    · have hσ : 9 ≤ finalReservation w := by
        dsimp [w] at hLeaf ⊢
        fin_cases i <;> simp_all [finalNode, finalNodes, finalWords, finalReservation, List.cons_ne_nil] <;> norm_num
      have hq4 : 4 ≤ q := by
        dsimp [q, requested]
        rw [if_pos hLeaf]
        split_ifs <;> omega
      have hq5 : q ≤ 5 := (requested_node_bounds i).2
      have haR : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
      have hq4R : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      have hq5R : (q : ℝ) ≤ 5 := by exact_mod_cast hq5

      have hkLow : 3*(t : ℝ)/2 ≤ q*t := by nlinarith
      have hkHigh : (q*t : ℕ) ≤ (8 : ℝ)*t := by push_cast; nlinarith
      have h := improved_list_bound G (finalReservation w) t (q*t) hσ ht
        (by simpa only [Nat.cast_mul] using hkLow) hkHigh hno
      have hCharge : charge true w = normalizedLoss q 1 (finalReservation w) := by
        simp only [charge, extractionCharge, if_true, hLeaf]
        rw [← hqCast]
      have hThreshold : threshold true w = (finalReservation w+2)*(q : ℝ) := by
        simp only [threshold, inputThresholdCoefficient, if_true, hLeaf]
        rw [← hqCast]
      have hE : normalizedLoss (q*t : ℕ) t (finalReservation w) = (t : ℝ)*charge true w := by
        rw [Nat.cast_mul, hCharge]
        simpa only [one_mul] using (normalized_loss_scaling (q:=(q : ℝ)) (θ:=1)
          (a:=(t : ℝ)) (σ:=finalReservation w) (ne_of_gt haR))
      have hT : (finalReservation w+2)*(q*t : ℕ)+1 = (t : ℝ)*threshold true w+1 := by
        rw [Nat.cast_mul, hThreshold]; ring
      rw [hE, hT] at h
      exact h
    · have h := basic_list_bound G (q*t) hk
      have hCharge : charge true w = 5*(q : ℝ)/2 := by
        simp only [charge, extractionCharge, if_true, if_neg hLeaf]
        rw [← hqCast]
      have hThreshold : threshold true w = 4*(q : ℝ) := by
        simp only [threshold, inputThresholdCoefficient, if_true, if_neg hLeaf]
        rw [← hqCast]
      have hE : 5*(q*t : ℕ)/2 = (t : ℝ)*charge true w := by rw [Nat.cast_mul, hCharge]; ring
      have hT : 4*(q*t : ℕ)+1 = (t : ℝ)*threshold true w+1 := by rw [Nat.cast_mul, hThreshold]; ring
      rw [hE, hT] at h
      exact h

assert_no_sorry child_extraction
#print axioms child_extraction
end HadwigerConstant.FiniteColouring
