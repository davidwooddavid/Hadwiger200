import HadwigerConstant.FiniteColouring.Parameters
import HadwigerConstant.Recursion.LabelAllocation
import HadwigerConstant.Combinatorics.ProjectiveAllocation

/-! # The actual thirteen label sets in the final plane-of-order-three allocation -/

set_option autoImplicit false
namespace HadwigerConstant.FiniteColouring
open Arithmetic.Assembly Recursion
open scoped Classical BigOperators
noncomputable section

/-- Every label has exactly four actual occurrences, every pair occurs
together, and all thirteen integer child orders satisfy the rounded bounds. -/
theorem exists_final_labels (listCase : Bool) (t : ℕ) (ha : (10 : ℝ)^10 ≤ t) :
    ∃ A : Fin 13 → Finset (Fin t),
      (∀ i, |((A i).card : ℝ)-finalLoad listCase i*t| ≤ 4) ∧
      (∑ i, (A i).card) = 4*t ∧
      (∀ x, (Finset.univ.filter fun i => x ∈ A i).card = 4) ∧
      (∀ x y, ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      ∀ i, (2781 : ℝ)/10000*t < (A i).card ∧ ((A i).card : ℝ) < (3739 : ℝ)/10000*t := by
  let e : Fin 13 ≃ PrimeFieldPlane.Point 3 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, PrimeFieldPlane.card_points]
    norm_num)
  let u (p : PrimeFieldPlane.Point 3) := finalLoad listCase (e.symm p)
  have hPositive : ∀ p, 1/((3 : ℝ)+1) < u p := by
    intro p
    have h := (final_rounded_load_bounds listCase (e.symm p)).1
    dsimp [u]
    norm_num at h ⊢
    linarith
  have hTotal : (∑ p, u p) = (3 : ℝ)+1 := by
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at ⊢
    have h := (Equiv.sum_comp e u).symm
    simpa only [u, e.symm_apply_apply, final_load_total] using h
  obtain ⟨B, hRound, hSum, hCount, hPair⟩ := PrimeFieldPlane.exists_weighted_label_sets 3 u hPositive hTotal t
  let A (i : Fin 13) := B (e i)
  have hR (i : Fin 13) : |((A i).card : ℝ)-finalLoad listCase i*t| ≤ 4 := by
    have h := hRound (e i)
    norm_num only [Nat.cast_ofNat] at h
    simpa only [A, u, e.symm_apply_apply] using h
  refine ⟨A, hR, ?_, ?_, ?_, ?_⟩
  · exact (Equiv.sum_comp e (fun p => (B p).card)).trans hSum
  · intro x
    have h := hCount x
    norm_num at h
    calc
      _ = (Finset.univ.filter fun p => x ∈ B p).card := by
        convert card_filter_equiv e (fun p => x ∈ B p) using 1 <;> congr 1 <;> ext i <;> simp only [A, Finset.mem_filter]
      _ = 4 := by
        convert h using 1 <;> congr 1 <;> ext p <;> simp only [A, Finset.mem_filter]
  · intro x y
    obtain ⟨p, hx, hy⟩ := hPair x y
    exact ⟨e.symm p, by simpa only [A, e.apply_symm_apply] using hx,
      by simpa only [A, e.apply_symm_apply] using hy⟩
  · intro i
    have hLoad := final_rounded_load_bounds listCase i
    have haPos : (0 : ℝ) < t := (by positivity : (0 : ℝ) < 10^10).trans_le ha
    have hLow := mul_lt_mul_of_pos_right hLoad.1 haPos
    have hHigh := mul_lt_mul_of_pos_right hLoad.2 haPos
    obtain ⟨hRL, hRU⟩ := abs_le.mp (hR i)
    constructor <;> nlinarith

assert_no_sorry card_filter_equiv
assert_no_sorry exists_final_labels
#print axioms exists_final_labels
end
end HadwigerConstant.FiniteColouring
