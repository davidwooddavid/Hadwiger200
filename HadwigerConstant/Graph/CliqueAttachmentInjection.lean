import HadwigerConstant.Graph.CliqueMatchingGlue

/-! Distinct ends for the s clique-attachment pairs and ell matching
pairs, exactly as chosen in the final paragraph of8.8. -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
universe u
variable {V : Type u}

/-- The new y-vertices are distinct and avoid all original roots, so the
full attachment/matching pair family has distinct ends. -/
theorem cliqueAttachmentEnds_injective {s ell : ℕ}
    (r : CliqueMatchingLabels s ell → V) (hr : Function.Injective r)
    (y : Fin s → V) (hy : Function.Injective y)
    (havoid : ∀ i v, y i ≠ r v) :
    Function.Injective (Function.uncurry (cliqueAttachmentEnds r y)) := by
  rintro ⟨i, b⟩ ⟨j, d⟩ heq
  have havoid' : ∀ v i, r v ≠ y i := fun v i => (havoid i v).symm
  cases i <;> cases j <;> cases b <;> cases d <;>
    simp only [Function.uncurry_apply_pair, cliqueAttachmentEnds, hr.eq_iff, hy.eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, and_false, and_true] at heq ⊢ <;>
    aesop

end HadwigerConstant.Graph
