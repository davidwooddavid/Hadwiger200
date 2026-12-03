import HadwigerConstant.Probability.BernoulliShares

/-! # Exact conditional retention of one present copy -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]

/-- After one copy is fixed present, M counts the independently present
other copies. This is the exact conditional allocation observable. -/
def reciprocalOtherCount (i : I) (a : {j : I // j ≠ i} → Bool) : ℝ :=
  1 / (1 + (successCount a : ℝ))

theorem successCount_split (i : I) (b : Bool) (a : {j : I // j ≠ i} → Bool) :
    (successCount ((splitCoordinateEquiv Bool i).symm (b, a)) : ℝ) =
      trial b + (successCount a : ℝ) := by
  rw [successCount_eq_sum, Fintype.sum_eq_add_sum_subtype_ne _ i, successCount_eq_sum]
  simp [splitCoordinateEquiv]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.property]

/-- Multiplying the conditional reciprocal mean by the actual probability
that the specified copy is present gives its unconditional share. -/
theorem expect_bernoulliShare_eq_mul_reciprocal
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : I) :
    expect (reservationPMF (ι := I) p hp0 hp1) (fun a => bernoulliShare a i) =
      p * expect (reservationPMF (ι := {j : I // j ≠ i}) p hp0 hp1) (reciprocalOtherCount i) := by
  let split := splitCoordinateEquiv Bool i
  let F : Bool × ({j : I // j ≠ i} → Bool) → ℝ := fun a => bernoulliShare (split.symm a) i
  have hmap := productPMF_splitCoordinate (fun _ : I => bernoulliPMF p hp0 hp1) i
  have hfun : (fun a : I → Bool => F (split a)) = (fun a => bernoulliShare a i) := by
    funext a
    exact congrArg (fun x => bernoulliShare x i) (split.symm_apply_apply a)
  have h := congrArg (fun P => expect P F) hmap
  rw [expect_map] at h
  change expect (reservationPMF (ι := I) p hp0 hp1) (fun a => F (split a)) = _ at h
  rw [hfun] at h
  rw [h, expect_pairPMF]
  have hinner (b : Bool) :
      expect (productPMF (fun _ : {j : I // j ≠ i} => bernoulliPMF p hp0 hp1))
        (fun a => F (b, a)) =
      if b = true then expect (reservationPMF (ι := {j : I // j ≠ i}) p hp0 hp1)
        (reciprocalOtherCount i) else 0 := by
    cases b
    · have hzero : (fun a : {j : I // j ≠ i} → Bool => F (false, a)) = fun _ => 0 := by
        funext a
        simp [F, split, bernoulliShare, trial, splitCoordinateEquiv]
      rw [hzero, expect_const]
      simp
    · have hone : (fun a : {j : I // j ≠ i} → Bool => F (true, a)) = reciprocalOtherCount i := by
        funext a
        change trial (((splitCoordinateEquiv Bool i).symm (true, a)) i) /
          (successCount ((splitCoordinateEquiv Bool i).symm (true, a)) : ℝ) = _
        rw [successCount_split]
        simp [splitCoordinateEquiv, trial, reciprocalOtherCount]
      rw [hone]
      simp only [if_true]
      rfl
  simp_rw [hinner]
  simp [expect, realMass_bernoulliPMF]

/-- The exact binomial reciprocal identity used in paper sg:private.
No Jensen or exponential approximation replaces this equality. -/
theorem expect_reciprocalOtherCount (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (i : I) :
    expect (reservationPMF (ι := {j : I // j ≠ i}) p hp0.le hp1) (reciprocalOtherCount i) =
      (1 - (1 - p) ^ Fintype.card I) / ((Fintype.card I : ℝ) * p) := by
  have h := card_mul_expect_bernoulliShare p hp0.le hp1 i
  rw [expect_bernoulliShare_eq_mul_reciprocal] at h
  have hcard : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
  apply (eq_div_iff (mul_pos hcard hp0).ne').mpr
  nlinarith only [h]

end
end HadwigerConstant.Probability
