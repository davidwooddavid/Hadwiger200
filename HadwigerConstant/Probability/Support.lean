import HadwigerConstant.Probability.Finite

/-!
# Sampling only actual support values

Paper `sg:concentration` uses the support-size bound of `sg:sampling` to bound
the change caused by every possible independent-set sample. Restricting the
sample type to the actual PMF support makes that quantifier literal. Mapping
back to the original values preserves the entire law and every expectation.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical

noncomputable section

universe u

variable {α : Type u} [Fintype α]

/-- The same law on its actual support, used for the sensitivity hypotheses
in paper `sg:concentration`. -/
def onSupport (p : PMF α) : PMF p.support :=
  PMF.ofFintype (fun a => p a.val) (by
    have h : (∑' a : p.support, p a.val) = ∑' a, p a :=
      tsum_subtype_eq_of_support_subset (by intro a ha; exact ha)
    rw [p.tsum_coe] at h
    simpa only [tsum_fintype] using h)

/-- Support restriction preserves every actual point mass in `sg:concentration`. -/
theorem onSupport_apply (p : PMF α) (a : p.support) : onSupport p a = p a.val := rfl

omit [Fintype α] in
/-- Every possible supported sample has positive original mass in `sg:concentration`. -/
theorem onSupport_value_nonzero (p : PMF α) (a : p.support) : p a.val ≠ 0 :=
  (p.mem_support_iff a.val).mp a.property

/-- Support restriction preserves the whole original PMF after forgetting the
proof of support membership, as required in paper `sg:concentration`. -/
theorem onSupport_map_val (p : PMF α) : (onSupport p).map Subtype.val = p := by
  apply PMF.ext
  intro a
  rw [PMF.map_apply]
  by_cases ha : a ∈ p.support
  · let a' : p.support := ⟨a, ha⟩
    have heq (b : p.support) : a = b.val ↔ b = a' := by
      constructor
      · intro h
        exact Subtype.ext h.symm
      · intro h
        exact congrArg Subtype.val h.symm
    simp only [heq]
    simp [a', onSupport_apply]
  · have hzero : p a = 0 := (p.apply_eq_zero_iff a).mpr ha
    have heq (b : p.support) : a ≠ b.val := by
      intro h
      exact ha (h ▸ b.property)
    simp [heq, hzero]

/-- The actual expectation is unchanged when sensitivities are proved on the
support sample type in paper `sg:concentration`. -/
theorem expect_onSupport (p : PMF α) (F : α → ℝ) :
    expect (onSupport p) (fun a => F a.val) = expect p F := by
  have h : (∑' a : p.support, realMass p a.val * F a.val) =
      ∑' a, realMass p a * F a := by
    apply tsum_subtype_eq_of_support_subset (f := fun a : α => realMass p a * F a) (s := p.support)
    intro a ha
    by_contra hnot
    have hpzero : p a = 0 := (p.apply_eq_zero_iff a).mpr hnot
    exact ha (by simp [realMass, hpzero])
  simpa only [expect, realMass, onSupport_apply, tsum_fintype] using h

end

end HadwigerConstant.Probability
