import HadwigerConstant.Probability.PermutationExposure

/-! # Exact hypergeometric exponential moments by successive exposure -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace HadwigerConstant.Probability.Hypergeometric
open scoped BigOperators Classical
noncomputable section
universe u

lemma centered_exp_add_const {α : Type u} [Fintype α] (p : PMF α) (F : α → ℝ)
    (c t : ℝ) :
    expect p (fun x => Real.exp (t*((c+F x)-expect p (fun y => c+F y)))) =
      expect p (fun x => Real.exp (t*(F x-expect p F))) := by
  rw [expect_add, expect_const]
  apply congrArg (fun f : α → ℝ => expect p f)
  funext x
  congr 1
  ring

/-- Exposing exactly m sampled positions gives the sharp MGF proxy m/4.
The underlying law is the actual uniform permutation, and centring uses
its actual finite expectation. No tail estimate is a premise. -/
theorem prefix_mgf (N m : ℕ) (hm : m ≤ N) (A : Finset (Fin N)) (t : ℝ) :
    expect (uniformPermutation N) (fun σ => Real.exp
      (t*((count A m σ : ℝ)-expect (uniformPermutation N) (fun τ => (count A m τ : ℝ))))) ≤
      Real.exp ((m : ℝ)*t^2/8) := by
  induction N generalizing m with
  | zero =>
      have hm0 : m = 0 := by omega
      subst m
      simp only [count_zero, Nat.cast_zero, expect_const, sub_self, mul_zero, Real.exp_zero,
        zero_mul, zero_div, le_refl]
  | succ N ih =>
      cases m with
      | zero =>
          simp only [count_zero, Nat.cast_zero, expect_const, sub_self, mul_zero, Real.exp_zero,
            zero_mul, zero_div, le_refl]
      | succ m =>
          have hm' : m ≤ N := by omega
          let H (σ : Equiv.Perm (Fin (N+1))) : ℝ := count A (m+1) σ
          let F (p : Fin (N+1)) (σ : Equiv.Perm (Fin N)) : ℝ :=
            H (Equiv.Perm.decomposeFin.symm (p, σ))
          let g (p : Fin (N+1)) : ℝ := expect (uniformPermutation N) (F p)
          have hmean : expect (uniformPermutation (N+1)) H =
              expect (finiteUniform (Fin (N+1)) (by simp)) g := expect_uniformPermutation_succ N H
          have hhead : ∀ p q, |g p-g q| ≤ 1 := fun p q => head_expectation_oscillation N m A p q
          have htail (p : Fin (N+1)) :
              expect (uniformPermutation N) (fun σ => Real.exp (t*(F p σ-g p))) ≤
                Real.exp ((m : ℝ)*t^2/8) := by
            have hF : F p = fun σ => (if p ∈ A then (1 : ℝ) else 0) +
                (count (remainingMarked A p) m σ : ℝ) := by
              funext σ
              dsimp [F, H]
              rw [count_succ]
              by_cases hp : p ∈ A <;> simp [hp]
            change expect (uniformPermutation N) (fun σ => Real.exp
              (t*(F p σ-expect (uniformPermutation N) (F p)))) ≤ _
            rw [hF, centered_exp_add_const]
            exact ih m hm' (remainingMarked A p)
          have hinner (p : Fin (N+1)) :
              expect (uniformPermutation N) (fun σ => Real.exp
                (t*(F p σ-expect (uniformPermutation (N+1)) H))) ≤
              Real.exp ((m : ℝ)*t^2/8) *
                Real.exp (t*(g p-expect (uniformPermutation (N+1)) H)) := by
            calc
              _ = expect (uniformPermutation N) (fun σ => Real.exp (t*(F p σ-g p))) *
                  Real.exp (t*(g p-expect (uniformPermutation (N+1)) H)) := by
                rw [← expect_mul_const]
                apply Finset.sum_congr rfl
                intro σ _
                congr 1
                dsimp only
                rw [← Real.exp_add]
                congr 1
                ring
              _ ≤ _ := mul_le_mul_of_nonneg_right (htail p) (Real.exp_pos _).le
          change expect (uniformPermutation (N+1)) (fun σ => Real.exp
            (t*(H σ-expect (uniformPermutation (N+1)) H))) ≤ _
          calc
            _ = expect (finiteUniform (Fin (N+1)) (by simp)) (fun p =>
                expect (uniformPermutation N) (fun σ => Real.exp
                  (t*(F p σ-expect (uniformPermutation (N+1)) H)))) :=
              expect_uniformPermutation_succ N (fun σ => Real.exp
                (t*(H σ-expect (uniformPermutation (N+1)) H)))
            _ ≤ expect (finiteUniform (Fin (N+1)) (by simp)) (fun p =>
                Real.exp ((m : ℝ)*t^2/8) * Real.exp (t*(g p-expect (uniformPermutation (N+1)) H))) :=
              expect_mono _ _ _ hinner
            _ = Real.exp ((m : ℝ)*t^2/8) *
                expect (finiteUniform (Fin (N+1)) (by simp))
                  (fun p => Real.exp (t*(g p-expect (uniformPermutation (N+1)) H))) :=
              expect_const_mul _ _ _
            _ ≤ Real.exp ((m : ℝ)*t^2/8) * Real.exp (t^2/8) := by
              apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
              rw [hmean]
              simpa only [one_pow, one_mul] using
                expect_exp_centered_sharp_oscillation (finiteUniform (Fin (N+1)) (by simp))
                  g 1 (by norm_num) hhead t
            _ = _ := by
              rw [← Real.exp_add]
              congr 1
              push_cast
              ring

end
end HadwigerConstant.Probability.Hypergeometric
