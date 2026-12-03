import HadwigerConstant.Recursion.Parameters
import HadwigerConstant.Combinatorics.ProjectiveAllocation

/-! # The actual seven label sets in the Fano-plane recursive allocation -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Arithmetic.Assembly
open scoped Classical BigOperators
noncomputable section

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  apply Finset.card_bij (fun a _ha => e a)
  · intro a ha
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ha
  · intro a _ha b _hb he
    exact e.injective he
  · intro b hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] using hb

/-- Every label has exactly three actual occurrences, every pair occurs
together, and all seven integer child orders satisfy the rounded bounds. -/
theorem exists_recursive_labels (listCase : Bool) (a : ℕ) (ha : (10 : ℝ)^10 ≤ a) :
    ∃ A : Fin 7 → Finset (Fin a),
      (∀ i, |((A i).card : ℝ)-recursiveLoad listCase i*a| ≤ 3) ∧
      (∑ i, (A i).card) = 3*a ∧
      (∀ x, (Finset.univ.filter fun i => x ∈ A i).card = 3) ∧
      (∀ x y, ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      ∀ i, (39 : ℝ)/100*a < (A i).card ∧ ((A i).card : ℝ) < (56 : ℝ)/100*a := by
  let e : Fin 7 ≃ PrimeFieldPlane.Point 2 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, PrimeFieldPlane.card_points]
    norm_num)
  let u (p : PrimeFieldPlane.Point 2) := recursiveLoad listCase (e.symm p)
  have hPositive : ∀ p, 1/((2 : ℝ)+1) < u p := by
    intro p
    have h := (recursive_rounded_load_bounds listCase (e.symm p)).1
    dsimp [u]
    norm_num at h ⊢
    linarith
  have hTotal : (∑ p, u p) = (2 : ℝ)+1 := by
    norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at ⊢
    have h := (Equiv.sum_comp e u).symm
    simpa only [u, e.symm_apply_apply, recursive_load_total] using h
  obtain ⟨B, hRound, hSum, hCount, hPair⟩ := PrimeFieldPlane.exists_weighted_label_sets 2 u hPositive hTotal a
  let A (i : Fin 7) := B (e i)
  have hR (i : Fin 7) : |((A i).card : ℝ)-recursiveLoad listCase i*a| ≤ 3 := by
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
      _ = 3 := by
        convert h using 1 <;> congr 1 <;> ext p <;> simp only [A, Finset.mem_filter]
  · intro x y
    obtain ⟨p, hx, hy⟩ := hPair x y
    exact ⟨e.symm p, by simpa only [A, e.apply_symm_apply] using hx,
      by simpa only [A, e.apply_symm_apply] using hy⟩
  · intro i
    have hLoad := recursive_rounded_load_bounds listCase i
    have haPos : (0 : ℝ) < a := (by positivity : (0 : ℝ) < 10^10).trans_le ha
    have hLow := mul_lt_mul_of_pos_right hLoad.1 haPos
    have hHigh := mul_lt_mul_of_pos_right hLoad.2 haPos
    obtain ⟨hRL, hRU⟩ := abs_le.mp (hR i)
    constructor <;> nlinarith

assert_no_sorry card_filter_equiv
assert_no_sorry exists_recursive_labels
#print axioms exists_recursive_labels
end
end HadwigerConstant.Recursion
