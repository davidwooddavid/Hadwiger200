import HadwigerConstant.Probability.Finite

/-!
# Exposing one independent finite coordinate

The bounded-differences proof in paper `pre:azuma` successively exposes the
independent variables. This file proves the exact head/tail expectation identity
for the actual product PMF, including the product with no coordinates.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u

/-- Expose the first independent variable in the product used in `pre:azuma`. -/
def piConsEquiv {n : ℕ} (A : Fin (n + 1) → Type u) :
    (∀ i, A i) ≃ (A 0 × ∀ i : Fin n, A i.succ) where
  toFun a := (a 0, fun i => a i.succ)
  invFun a := Fin.cons a.1 a.2
  left_inv a := Fin.cons_self_tail a
  right_inv a := by rcases a with ⟨a, tail⟩; rfl

/-- Exact successive averaging under the actual independent product law
in paper `pre:azuma`. -/
theorem expect_productPMF_succ {n : ℕ} {A : Fin (n + 1) → Type u}
    [∀ i, Fintype (A i)] (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ) :
    expect (productPMF p) F =
      expect (p 0) (fun a => expect (productPMF (fun i : Fin n => p i.succ))
        (fun tail => F (Fin.cons a tail))) := by
  simp only [expect, realMass_productPMF]
  calc
    (∑ a : ∀ i, A i, (∏ i, realMass (p i) (a i)) * F a) =
        ∑ a : A 0 × ∀ i : Fin n, A i.succ,
          realMass (p 0) a.1 * (∏ i : Fin n, realMass (p i.succ) (a.2 i)) *
            F (Fin.cons a.1 a.2) := by
      apply Fintype.sum_equiv (piConsEquiv A)
      intro a
      change _ = realMass (p 0) (a 0) *
        (∏ i : Fin n, realMass (p i.succ) (a i.succ)) * F (Fin.cons (a 0) (Fin.tail a))
      rw [Fin.cons_self_tail, Fin.prod_univ_succ]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro tail _
      ring

/-- With no random variables, the actual product expectation is deterministic
in the base case of paper `pre:azuma`. -/
theorem expect_productPMF_zero {A : Fin 0 → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ) :
    expect (productPMF p) F = F (fun i => Fin.elim0 i) := by
  letI : Unique (∀ i, A i) :=
    { default := fun i => Fin.elim0 i
      uniq := fun a => funext (fun i => Fin.elim0 i) }
  simp [expect, realMass_productPMF]
  congr 1

end

end HadwigerConstant.Probability
