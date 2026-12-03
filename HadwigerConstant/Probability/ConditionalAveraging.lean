import HadwigerConstant.Probability.ProductSplit
import HadwigerConstant.Probability.FiniteMapExpectations

/-! # Averaging whole-copy conditional event bounds -/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I]
  {A : Type v} [Fintype A] {B : Type w} [Fintype B]

/-- Separate one whole copy from the original product, retain all other
copies and the fresh independent block, and average in that exact order. -/
theorem expect_iid_with_extra_split (p : PMF A) (r : PMF B) (i : I)
    (F : (I → A) × B → ℝ) :
    expect (pairPMF (productPMF (fun _ : I => p)) r) F =
    expect p (fun fixed => expect (pairPMF (productPMF (fun _ : {j : I // j ≠ i} => p)) r)
      (fun rest => F ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2))) := by
  let observe := observeCoordinateWithExtra (α := A) (γ := B) i (id : A → A)
  let G : A × (({j : I // j ≠ i} → A) × B) → ℝ :=
    fun x => F ((splitCoordinateEquiv A i).symm (x.1, x.2.1), x.2.2)
  have hfun : (fun a : (I → A) × B => G (observe a)) = F := by
    funext a
    change F ((splitCoordinateEquiv A i).symm ((splitCoordinateEquiv A i) a.1), a.2) = F a
    rw [Equiv.symm_apply_apply]
  have h := pairPMF_observeCoordinateWithExtra (fun _ : I => p) r i (id : A → A)
  rw [PMF.map_id] at h
  calc
    _ = expect (pairPMF (productPMF (fun _ : I => p)) r) (fun a => G (observe a)) := by rw [hfun]
    _ = expect ((pairPMF (productPMF (fun _ : I => p)) r).map observe) G := (expect_map _ _ _).symm
    _ = _ := by rw [h, expect_pairPMF]

/-- The finite law of total probability for the typical-copy-plus-bad
event. Conditional bounds are required only at positive-mass fixed
values, exactly as in paper sg:private. -/
theorem probability_typical_bad_le (p : PMF A) (r : PMF B) (i : I)
    (Typical : A → Prop) (Bad : (I → A) × B → Prop) (eps : ℝ) (heps : 0 ≤ eps)
    (hconditional : ∀ fixed, p fixed ≠ 0 → Typical fixed →
      ((pairPMF (productPMF (fun _ : {j : I // j ≠ i} => p)) r).toOuterMeasure
        {rest | Bad ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2)}).toReal ≤ eps) :
    ((pairPMF (productPMF (fun _ : I => p)) r).toOuterMeasure
      {a | Typical (a.1 i) ∧ Bad a}).toReal ≤ eps := by
  rw [← expect_indicator, expect_iid_with_extra_split p r i]
  calc
    _ ≤ expect p (fun _ => eps) := by
      apply Finset.sum_le_sum
      intro fixed _
      suffices hresult : realMass p fixed * expect (pairPMF (productPMF (fun _ : {j : I // j ≠ i} => p)) r)
        (fun rest => if ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2) ∈
          {a | Typical (a.1 i) ∧ Bad a} then (1 : ℝ) else 0) ≤ realMass p fixed * eps by
        convert hresult using 1 <;> first
          | rfl
          | congr!
      by_cases hzero : p fixed = 0
      · simp only [realMass, hzero, ENNReal.toReal_zero, zero_mul, le_refl]
      have hfirst (rest : ({j : I // j ≠ i} → A) × B) :
          ((splitCoordinateEquiv A i).symm (fixed, rest.1)) i = fixed := by
        simp [splitCoordinateEquiv]
      by_cases ht : Typical fixed
      · have hfun : (fun rest : ({j : I // j ≠ i} → A) × B =>
            if ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2) ∈
              {a | Typical (a.1 i) ∧ Bad a} then (1 : ℝ) else 0) =
            (fun rest => if rest ∈ {rest | Bad ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2)} then 1 else 0) := by
          funext rest
          have htypical : Typical (((splitCoordinateEquiv A i).symm (fixed, rest.1)) i) := by
            rw [hfirst]
            exact ht
          by_cases hb : Bad ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2)
          · rw [if_pos (show ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2) ∈
                {a | Typical (a.1 i) ∧ Bad a} from ⟨htypical, hb⟩),
              if_pos (show rest ∈ {rest | Bad ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2)} from hb)]
          · rw [if_neg (show ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2) ∉
                {a | Typical (a.1 i) ∧ Bad a} from fun h => hb h.2),
              if_neg (show rest ∉ {rest | Bad ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2)} from hb)]
        rw [hfun]
        have hbound := (expect_indicator (pairPMF (productPMF (fun _ : {j : I // j ≠ i} => p)) r)
          {rest | Bad ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2)}).le.trans
          (hconditional fixed hzero ht)
        convert mul_le_mul_of_nonneg_left hbound (realMass_nonneg p fixed) using 1 <;> rfl
      · have hfun : (fun rest : ({j : I // j ≠ i} → A) × B =>
            if ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2) ∈
              {a | Typical (a.1 i) ∧ Bad a} then (1 : ℝ) else 0) = (fun _ => 0) := by
          funext rest
          have hnot : ((splitCoordinateEquiv A i).symm (fixed, rest.1), rest.2) ∉
              {a | Typical (a.1 i) ∧ Bad a} := by
            intro h
            apply ht
            have hh : Typical (((splitCoordinateEquiv A i).symm (fixed, rest.1)) i) := h.1
            rw [hfirst] at hh
            exact hh
          rw [if_neg hnot]
        rw [hfun, expect_const, mul_zero]
        exact mul_nonneg (realMass_nonneg p fixed) heps
    _ = eps := expect_const p eps

theorem pair_first_event_probability (p : PMF A) (r : PMF B) (S : Set A) :
    ((pairPMF p r).toOuterMeasure {a | a.1 ∈ S}).toReal = (p.toOuterMeasure S).toReal := by
  rw [← expect_indicator, ← expect_indicator, expect_pairPMF]
  have hfun : (fun a : A => expect r (fun b : B => if (a, b) ∈ {a | a.1 ∈ S} then (1 : ℝ) else 0)) =
      (fun a => if a ∈ S then 1 else 0) := by
    funext a
    by_cases ha : a ∈ S
    · have hi : (fun b : B => if (a, b) ∈ {a | a.1 ∈ S} then (1 : ℝ) else 0) = fun _ => 1 := by
        funext b
        exact if_pos (show (a, b) ∈ {a | a.1 ∈ S} from ha)
      rw [hi, expect_const, if_pos ha]
    · have hi : (fun b : B => if (a, b) ∈ {a | a.1 ∈ S} then (1 : ℝ) else 0) = fun _ => 0 := by
        funext b
        exact if_neg (show (a, b) ∉ {a | a.1 ∈ S} from ha)
      rw [hi, expect_const, if_neg ha]
  convert congrArg (expect p) hfun using 1
  rfl

end
end HadwigerConstant.Probability
