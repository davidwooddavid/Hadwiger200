import HadwigerConstant.Probability.BoundedDifferences

/-!
# Finite indexing of independent coordinates

Paper `sg:concentration` indexes samples by copies and sample numbers and
allocation variables by vertices. This file transports the checked finite
bounded-differences proof to any finite dependent coordinate family. Reindexing
preserves the full product expectation and the exact sum of squared sensitivities.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u v w

variable {ι : Type v} {J : Type w} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J]

/-- Reindexing independent samples preserves the actual finite expectation
in paper `sg:concentration`. -/
theorem expect_productPMF_reindex {A : ι → Type u} [∀ i, Fintype (A i)]
    (e : J ≃ ι) (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ) :
    expect (productPMF (fun j => p (e j))) (fun a => F (Equiv.piCongrLeft A e a)) =
      expect (productPMF p) F := by
  simp only [expect, realMass_productPMF]
  apply Fintype.sum_equiv (Equiv.piCongrLeft A e)
  intro a
  have hprod : (∏ j, realMass (p (e j)) (a j)) =
      ∏ i, realMass (p i) ((Equiv.piCongrLeft A e a) i) := by
    apply Fintype.prod_equiv e
    intro j
    rw [Equiv.piCongrLeft_apply_apply]
  rw [hprod]

omit [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] in
/-- The sensitivity condition is invariant under exact coordinate reindexing
in paper `sg:concentration`. -/
theorem BoundedDifferences.reindex {A : ι → Type u}
    (e : J ≃ ι) (F : (∀ i, A i) → ℝ) (b : ι → ℝ) (hF : BoundedDifferences F b) :
    BoundedDifferences (fun a => F (Equiv.piCongrLeft A e a)) (fun j => b (e j)) := by
  intro j a a' hagree
  apply hF (e j)
  intro i hij
  obtain ⟨i', rfl⟩ := e.surjective i
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  exact hagree i' (fun h => hij (congrArg e h))

/-- The exact MGF bound of `pre:azuma` for every finite coordinate family
used by paper `sg:concentration`. -/
theorem expect_exp_centered_product_le_fintype {A : ι → Type u} [∀ i, Fintype (A i)]
    (p : ∀ i, PMF (A i)) (F : (∀ i, A i) → ℝ)
    (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hF : BoundedDifferences F b) (t : ℝ) :
    expect (productPMF p) (fun a => Real.exp (t * (F a - expect (productPMF p) F))) ≤
      Real.exp ((∑ i, (b i) ^ 2) * t ^ 2 / 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E := Equiv.piCongrLeft A e
  have hmean := expect_productPMF_reindex e p F
  have h := expect_exp_centered_product_le (fun j => p (e j)) (fun a => F (E a))
    (fun j => b (e j)) (fun j => hb (e j)) (hF.reindex e F b) t
  have hexp := expect_productPMF_reindex e p
    (fun a => Real.exp (t * (F a - expect (productPMF p) F)))
  dsimp only [E] at h
  erw [hmean, hexp] at h
  have hsum := e.sum_comp (fun i => (b i) ^ 2)
  simpa only [hsum] using h

end

end HadwigerConstant.Probability
