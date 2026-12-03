import HadwigerConstant.Probability.ProductMaps
import HadwigerConstant.Probability.BernoulliProduct
import HadwigerConstant.Probability.FiniteMapExpectations

/-! # Exact exchangeability of finite independent identical coordinates -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v

/-- Reindexing actual identical independent variables is a bijection of
their whole product space, with exactly the same full point masses. -/
def reindexIID {I : Type u} {A : Type v} (e : I ≃ I) : (I → A) ≃ (I → A) where
  toFun a := a ∘ e
  invFun a := a ∘ e.symm
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

theorem iid_map_reindex {I : Type u} [Fintype I] [DecidableEq I]
    {A : Type v} [Fintype A] (p : PMF A) (e : I ≃ I) :
    (productPMF (fun _ : I => p)).map (reindexIID (A := A) e) =
      productPMF (fun _ : I => p) := by
  apply PMF.ext
  intro a
  rw [map_equiv_apply, productPMF_apply, productPMF_apply]
  exact Equiv.prod_comp e.symm (fun i => p (a i))

/-- Every real observable has the same expectation after the exact
coordinate relabelling, including observables that depend on all copies. -/
theorem expect_iid_reindex {I : Type u} [Fintype I] [DecidableEq I]
    {A : Type v} [Fintype A] (p : PMF A) (e : I ≃ I) (F : (I → A) → ℝ) :
    expect (productPMF (fun _ : I => p)) (fun a => F (a ∘ e)) =
      expect (productPMF (fun _ : I => p)) F := by
  have h := congrArg (fun P => expect P F) (iid_map_reindex p e)
  rw [expect_map] at h
  exact h

end
end HadwigerConstant.Probability
