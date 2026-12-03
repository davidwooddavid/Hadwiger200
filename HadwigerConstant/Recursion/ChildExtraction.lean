import HadwigerConstant.Recursion.Parameters
import HadwigerConstant.Separation.OrdinaryExtraction

/-! # Supplying the exact extraction bound at every recursive child -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace HadwigerConstant.Recursion
open Graph Separation Arithmetic.Assembly Arithmetic.EntryMargins
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The ordinary, internal-list and reserved-list cases all give the
paper's actual child loss and threshold, at the fixed parent scale a. -/
theorem child_extraction (G : SimpleGraph V) (listCase : Bool) (i : Fin 12) {a t : ℕ} {θ : ℝ}
    (ha : 1 ≤ a) (hat : a ≤ t) (hta : t ≤ 2*a) (hScale : θ*a = t)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    ExtractionBound G (colourKind listCase) (requested (recursiveNode i)*a)
      (a*charge listCase θ (recursiveNode i)) (a*threshold listCase (recursiveNode i)+1) := by
  let w := recursiveNode i
  let q := requested w
  have hq : 2 ≤ q := (requested_node_bounds i).1
  have hk : 1 ≤ q*a := Nat.mul_pos (by omega) (by omega)
  have hqCast : (q : ℝ) = requestedConnectivity recursiveWords w := requested_cast w
  cases listCase with
  | false =>
    have h := ordinary_bound G (q*a) hk
    have hCharge : charge false θ w = 2*(q : ℝ) := by
      simp only [charge, extractionCharge, Bool.false_eq_true, if_false]
      rw [← hqCast]
    have hThreshold : threshold false w = 4*(q : ℝ) := by
      simp only [threshold, inputThresholdCoefficient, Bool.false_eq_true, if_false]
      rw [← hqCast]
    have hE : 2*(q*a : ℕ) = (a : ℝ)*charge false θ w := by rw [Nat.cast_mul, hCharge]; ring
    have hT : 4*(q*a : ℕ)+1 = (a : ℝ)*threshold false w+1 := by rw [Nat.cast_mul, hThreshold]; ring
    rw [hE, hT] at h
    exact h
  | true =>
    by_cases hLeaf : w ∈ recursiveWords
    · have hσ : 9 ≤ recursiveReservation w := by
        dsimp [w] at hLeaf ⊢
        fin_cases i <;> simp_all [recursiveNode, recursiveNodes, recursiveWords, recursiveReservation, List.cons_ne_nil] <;> norm_num
      have hq4 : 4 ≤ q := by
        dsimp [q, requested]
        rw [if_pos hLeaf]
        split_ifs <;> omega
      have hq5 : q ≤ 5 := (requested_node_bounds i).2
      have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hq4R : (4 : ℝ) ≤ q := by exact_mod_cast hq4
      have hq5R : (q : ℝ) ≤ 5 := by exact_mod_cast hq5
      have hatR : (a : ℝ) ≤ t := by exact_mod_cast hat
      have htaR : (t : ℝ) ≤ 2*a := by exact_mod_cast hta
      have hkLow : 3*(t : ℝ)/2 ≤ q*a := by nlinarith
      have hkHigh : (q*a : ℕ) ≤ (8 : ℝ)*t := by push_cast; nlinarith
      have h := improved_list_bound G (recursiveReservation w) t (q*a) hσ ht
        (by simpa only [Nat.cast_mul] using hkLow) hkHigh hno
      have hCharge : charge true θ w = normalizedLoss q θ (recursiveReservation w) := by
        simp only [charge, extractionCharge, if_true, hLeaf]
        rw [← hqCast]
      have hThreshold : threshold true w = (recursiveReservation w+2)*(q : ℝ) := by
        simp only [threshold, inputThresholdCoefficient, if_true, hLeaf]
        rw [← hqCast]
      have hE : normalizedLoss (q*a : ℕ) t (recursiveReservation w) = (a : ℝ)*charge true θ w := by
        rw [Nat.cast_mul, hCharge, ← hScale]
        exact normalized_loss_scaling (ne_of_gt haR)
      have hT : (recursiveReservation w+2)*(q*a : ℕ)+1 = (a : ℝ)*threshold true w+1 := by
        rw [Nat.cast_mul, hThreshold]; ring
      rw [hE, hT] at h
      exact h
    · have h := basic_list_bound G (q*a) hk
      have hCharge : charge true θ w = 5*(q : ℝ)/2 := by
        simp only [charge, extractionCharge, if_true, if_neg hLeaf]
        rw [← hqCast]
      have hThreshold : threshold true w = 4*(q : ℝ) := by
        simp only [threshold, inputThresholdCoefficient, if_true, if_neg hLeaf]
        rw [← hqCast]
      have hE : 5*(q*a : ℕ)/2 = (a : ℝ)*charge true θ w := by rw [Nat.cast_mul, hCharge]; ring
      have hT : 4*(q*a : ℕ)+1 = (a : ℝ)*threshold true w+1 := by rw [Nat.cast_mul, hThreshold]; ring
      rw [hE, hT] at h
      exact h

assert_no_sorry child_extraction
#print axioms child_extraction
end HadwigerConstant.Recursion
