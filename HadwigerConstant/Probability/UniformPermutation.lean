import HadwigerConstant.Probability.UniformChoice
import HadwigerConstant.Probability.FiniteMapExpectations
import Mathlib.GroupTheory.Perm.Fin

/-! # Actual uniform permutation exposure by one Fisher--Yates step -/
set_option autoImplicit false
namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v

lemma pair_finiteUniform {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β) :
    pairPMF (finiteUniform α hα) (finiteUniform β hβ) =
      finiteUniform (α × β) (by simpa only [Fintype.card_prod] using Nat.mul_pos hα hβ) := by
  apply PMF.ext
  intro a
  simp only [pairPMF_apply, finiteUniform_apply, Fintype.card_prod, Nat.cast_mul ]
  exact (ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))).symm

def uniformPermutation (n : ℕ) : PMF (Equiv.Perm (Fin n)) :=
  finiteUniform _ Fintype.card_pos

/-- The full finite law, not merely a marginal, decomposes into one
uniform selected vertex and an independent uniform remaining permutation. -/
lemma uniformPermutation_succ (n : ℕ) :
    (pairPMF (finiteUniform (Fin (n+1)) (by simp)) (uniformPermutation n)).map
      Equiv.Perm.decomposeFin.symm = uniformPermutation (n+1) := by
  rw [uniformPermutation, pair_finiteUniform]
  exact finiteUniform_map_equiv _ _ _

/-- Exact successive averaging for sampling a fixed-size prefix. -/
lemma expect_uniformPermutation_succ (n : ℕ) (F : Equiv.Perm (Fin (n+1)) → ℝ) :
    expect (uniformPermutation (n+1)) F =
      expect (finiteUniform (Fin (n+1)) (by simp)) (fun p =>
        expect (uniformPermutation n) (fun σ => F (Equiv.Perm.decomposeFin.symm (p, σ)))) := by
  rw [← uniformPermutation_succ, expect_map, expect_pairPMF]

end
end HadwigerConstant.Probability
