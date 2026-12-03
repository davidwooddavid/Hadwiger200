import HadwigerConstant.Probability.ProductRecursion
import HadwigerConstant.Probability.FiniteHoeffding

/-!
# Finite-product bounded differences

This proves the finite sampling form of paper `pre:azuma`. Expose one actual
independent coordinate at a time and average over the remaining coordinates.
Mathlib's Hoeffding lemma controls the centred first-coordinate average, and
induction controls the remaining exponential moment. This is the paper's
bounded-differences argument with its denominator `2 sum b_i²`.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

set_option maxHeartbeats 800000

universe u v

/-- The coordinate sensitivity hypothesis of paper `pre:azuma`, including
every value of every independent coordinate. -/
def BoundedDifferences {ι : Type v} {A : ι → Type u}
    (F : (∀ i, A i) → ℝ) (b : ι → ℝ) : Prop :=
  ∀ i (a a' : ∀ i, A i), (∀ j, j ≠ i → a j = a' j) → |F a - F a'| ≤ b i

/-- The actual centred MGF bound underlying paper `pre:azuma` for independent
finite variables, with the same variance proxy as the manuscript. -/
theorem expect_exp_centered_product_le {n : ℕ} {A : Fin n → Type u}
    [∀ i, Fintype (A i)] (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ)
    (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (hF : BoundedDifferences F b) (t : ℝ) :
    expect (productPMF p) (fun a => Real.exp (t * (F a - expect (productPMF p) F))) ≤
      Real.exp ((∑ i, (b i) ^ 2) * t ^ 2 / 2) := by
  induction n with
  | zero =>
      simp only [expect_productPMF_zero]
      simp
  | succ n ih =>
      let tailp := fun i : Fin n => p i.succ
      let g (a : A 0) := expect (productPMF tailp) (fun tail => F (Fin.cons a tail))
      have htail (a : A 0) :
          BoundedDifferences (fun tail => F (Fin.cons a tail)) (fun i : Fin n => b i.succ) := by
        intro i tail tail' hagree
        apply hF i.succ
        intro j hj
        induction j using Fin.cases with
        | zero => simp only [Fin.cons_zero]
        | succ j =>
            simp only [Fin.cons_succ]
            exact hagree j (fun h => hj (congrArg Fin.succ h))
      have hhead : ∀ a a' : A 0, |g a - g a'| ≤ b 0 := by
        intro a a'
        apply abs_expect_sub_le
        intro tail
        apply hF 0
        intro j hj
        induction j using Fin.cases with
        | zero => exact (hj rfl).elim
        | succ j => simp only [Fin.cons_succ]
      have hmean : expect (productPMF p) F = expect (p 0) g := expect_productPMF_succ p F
      have hinner (a : A 0) :
          expect (productPMF tailp)
            (fun tail => Real.exp (t * (F (Fin.cons a tail) - expect (productPMF p) F))) ≤
          Real.exp ((∑ i : Fin n, (b i.succ) ^ 2) * t ^ 2 / 2) *
            Real.exp (t * (g a - expect (productPMF p) F)) := by
        calc
          _ = expect (productPMF tailp)
              (fun tail => Real.exp (t * (F (Fin.cons a tail) - g a))) *
              Real.exp (t * (g a - expect (productPMF p) F)) := by
            rw [← expect_mul_const]
            apply Finset.sum_congr rfl
            intro tail _
            congr 1
            dsimp only
            rw [← Real.exp_add]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (ih tailp (fun tail => F (Fin.cons a tail)) (fun i : Fin n => b i.succ)
              (fun i => hb i.succ) (htail a)) (Real.exp_pos _).le
      calc
        _ = expect (p 0) (fun a => expect (productPMF tailp)
            (fun tail => Real.exp (t * (F (Fin.cons a tail) - expect (productPMF p) F)))) :=
          expect_productPMF_succ p _
        _ ≤ expect (p 0) (fun a =>
            Real.exp ((∑ i : Fin n, (b i.succ) ^ 2) * t ^ 2 / 2) *
              Real.exp (t * (g a - expect (productPMF p) F))) := expect_mono _ _ _ hinner
        _ = Real.exp ((∑ i : Fin n, (b i.succ) ^ 2) * t ^ 2 / 2) *
            expect (p 0) (fun a => Real.exp (t * (g a - expect (productPMF p) F))) := by
          exact expect_const_mul (p 0)
            (Real.exp ((∑ i : Fin n, (b i.succ) ^ 2) * t ^ 2 / 2))
            (fun a => Real.exp (t * (g a - expect (productPMF p) F)))
        _ ≤ Real.exp ((∑ i : Fin n, (b i.succ) ^ 2) * t ^ 2 / 2) *
            Real.exp ((b 0) ^ 2 * t ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          rw [hmean]
          exact expect_exp_centered_le_of_oscillation (p 0) g (b 0) (hb 0) hhead t
        _ = _ := by
          rw [← Real.exp_add, Fin.sum_univ_succ]
          congr 1
          ring

end

end HadwigerConstant.Probability
