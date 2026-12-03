import HadwigerConstant.Arithmetic.RootedTargetGamma

/-!
# Rounded linear margins in the two cases of Lemma8.8

All inequalities here use the actual s and p0 ceilings and k floor.
The margins absorb the units lost at these integer boundaries.
-/

set_option autoImplicit false
namespace HadwigerConstant.Arithmetic.RootedTargetParameters

/-- The integer thresholds needed by both neighbourhood cases. -/
theorem target_case_margins (t : ℕ) (hlarge : Real.exp 740 ≤ (t : ℝ)) :
    let s := smallCliqueSize t
    let h := s + 2 * t
    let m := s + t
    let k := ⌊(201 / 100 : ℝ) * t⌋₊
    let p := targetP0 t
    let mass := (52 / 5 : ℝ) * t
    1 ≤ t ∧ 2 ≤ m ∧
      (h : ℝ) < (20001 / 10000 : ℝ) * t ∧
      (h : ℝ) ≤ mass ∧
      (h : ℝ) + 3 * t < (Nat.floor mass : ℝ) + 2 ∧
      2 * (h : ℝ) + k < (Nat.floor mass : ℝ) + 3 ∧
      2 * m + p ≤ k + 1 ∧
      (5 * m + p : ℕ) < (5007 / 1000 : ℝ) * t ∧
      2 * (k : ℝ) + 2 * m + p < (638 / 100 : ℝ) * t ∧
      4 * (m : ℝ) + p < (638 / 100 : ℝ) * t ∧
      (p : ℝ) + h + s < 3 * t := by
  dsimp only
  have htbig : (10 : ℝ) ^ 10 < t :=
    EntryMargins.exp_740_gt_arithmetic_threshold.trans_le hlarge
  have htpos : 0 < (t : ℝ) := by linarith
  obtain ⟨hs4, hs⟩ := small_clique_bounds t hlarge
  obtain ⟨hp2, hp⟩ := target_p0_bounds t hlarge
  have hk0 : 0 ≤ (201 / 100 : ℝ) * t := by positivity
  have hk := Nat.floor_le hk0
  have hklo := Nat.lt_floor_add_one ((201 / 100 : ℝ) * t)
  have hmasslo := Nat.lt_floor_add_one ((52 / 5 : ℝ) * t)
  have ht1 : 1 ≤ t := by exact_mod_cast (show (1 : ℝ) ≤ t by linarith)
  have hm2 : 2 ≤ smallCliqueSize t + t := by omega
  have hcap : (2 * (smallCliqueSize t + t) + targetP0 t : ℕ) ≤
      ⌊(201 / 100 : ℝ) * t⌋₊ + 1 := by
    have hcapR : (2 : ℝ) * ((smallCliqueSize t : ℝ) + t) + targetP0 t ≤
        (⌊(201 / 100 : ℝ) * t⌋₊ : ℝ) + 1 := by linarith
    exact_mod_cast hcapR
  refine ⟨ht1, hm2, ?_, ?_, ?_, ?_, hcap, ?_, ?_, ?_, ?_⟩ <;>
    push_cast <;> linarith

/-- The density margin5.007 in Case1 follows from the exact square loss
and the displayed bound s/t<4e-8. -/
theorem neighbourhood_density_margin {t h n e : ℝ} (ht : 0 < t) (hh0 : 0 ≤ h)
    (hh : h < (2 + 4 / (10 : ℝ) ^ 8) * t)
    (hn : (52 / 5 : ℝ) * t < n)
    (hedge : n * ((52 / 5 : ℝ) * t) ≤ 2 * e + h ^ 2) :
    (5007 / 1000 : ℝ) * t * n < e := by
  have hupper0 : 0 ≤ (2 + 4 / (10 : ℝ) ^ 8) * t := by positivity
  have hsquare : h ^ 2 < ((2 + 4 / (10 : ℝ) ^ 8) * t) ^ 2 :=
    (sq_lt_sq₀ hh0 hupper0).mpr hh
  have hprod := mul_lt_mul_of_pos_right hn (show 0 < (193 / 500 : ℝ) * t by positivity)
  nlinarith only [hsquare, hprod, hedge]

end HadwigerConstant.Arithmetic.RootedTargetParameters
