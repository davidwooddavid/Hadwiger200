import HadwigerConstant.Arithmetic.SmallGraphStageParameters

/-! # The finite schedule of thinning stages and its colour-bin budget -/

namespace HadwigerConstant.Arithmetic.SmallGraphBins

open SmallGraphStageParameters SmallGraphCoefficient SmallGraphConcentration
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma index_add_one_le_nine_pow (m : ℕ) : (m : ℝ) + 1 ≤ 9 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith

/-- The prescribed fractional bounds decrease at every stage. -/
theorem stageR_antitone {t : ℝ} (ht : 0 < t) : Antitone (fun j => stageR j t) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases j with _ | _ | j
  · norm_num [stageR, rhoOne]
    linarith
  · norm_num [stageR, rhoOne, rhoTwo]
    linarith
  · have he : j + 1 + 1 + 1 - 2 = j + 1 := by omega
    have he' : j + 1 + 1 - 2 = j := by omega
    simp only [stageR, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false,
      show j + 1 + 1 + 1 ≠ 1 by omega, show j + 1 + 1 ≠ 1 by omega, he, he']
    have hp : (0 : ℝ) < 9 ^ j := by positivity
    rw [pow_succ]
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 9 ^ j * 9) hp).mpr
    have hr : 0 < rhoTwo * t := by norm_num [rhoTwo]; positivity
    nlinarith

/-- The first two exceptional stages and stage two all exceed the cutoff. -/
theorem cutoff_lt_stageR_two {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) :
    t / (10000 * Real.log t) < stageR 2 t := by
  have hu0 : 0 < 10000 * Real.log t := by linarith
  norm_num [stageR, rhoTwo]
  apply (div_lt_iff₀ hu0).mpr
  have hc : (1 : ℝ) < (21983 / 500000) * (10000 * Real.log t) := by nlinarith
  nlinarith

/-- There are finitely many retained stages. The final retained index is M-1,
and the graph after all M stages has fractional bound below the cutoff. -/
theorem exists_stage_schedule {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) :
    ∃ M : ℕ, 3 ≤ M ∧ (M : ℝ) ≤ t ∧
      (∀ j < M, t / (10000 * Real.log t) ≤ stageR j t) ∧
      stageR M t < t / (10000 * Real.log t) := by
  let cutoff := t / (10000 * Real.log t)
  let B : ℕ := Nat.ceil (10000 * rhoTwo * Real.log t) + 3
  have hu0 : 0 < Real.log t := by linarith
  have hBge : 3 ≤ B := by dsimp [B]; omega
  have hbelow : stageR B t < cutoff := by
    have hpow : 10000 * rhoTwo * Real.log t < (9 : ℝ) ^ (B - 2) := by
      have hi := index_add_one_le_nine_pow (B - 2)
      have hc := Nat.le_ceil (10000 * rhoTwo * Real.log t)
      have he : B - 2 = Nat.ceil (10000 * rhoTwo * Real.log t) + 1 := by dsimp [B]; omega
      rw [he, Nat.cast_add, Nat.cast_one] at hi
      rw [he]
      linarith
    rw [stageR, if_neg (by omega : B ≠ 0), if_neg (by omega : B ≠ 1)]
    dsimp [cutoff]
    apply (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 9 ^ (B - 2)) (by positivity)).mpr
    nlinarith [mul_pos ht (sub_pos.mpr hpow)]
  have hex : ∃ m, stageR m t < cutoff := ⟨B, hbelow⟩
  let M := Nat.find hex
  have hMbelow : stageR M t < cutoff := Nat.find_spec hex
  have hMmin : ∀ j < M, cutoff ≤ stageR j t := by
    intro j hj
    exact le_of_not_gt (Nat.find_min hex hj)
  have hM3 : 3 ≤ M := by
    by_contra h
    have hle : M ≤ 2 := by omega
    have hr2 := cutoff_lt_stageR_two ht hu
    have hanti := stageR_antitone ht hle
    dsimp [cutoff] at hMbelow
    linarith
  have hMB : M ≤ B := Nat.find_min' hex hbelow
  have hBbound : (B : ℝ) ≤ 10000 * rhoTwo * Real.log t + 4 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 10000 * rhoTwo * Real.log t by
      norm_num [rhoTwo]; positivity)
    dsimp [B]
    push_cast
    linarith
  have he := twenty_thousand_mul_le_exp hu
  rw [Real.exp_log ht] at he
  have hBt : (B : ℝ) ≤ t := by
    norm_num [rhoTwo] at hBbound
    linarith
  exact ⟨M, hM3, (Nat.cast_le.mpr hMB).trans hBt, hMmin, hMbelow⟩

/-- The two geometric-series identities in the paper, combined into the
exact finite partial-sum formula with its nonnegative remaining tail. -/
lemma weighted_geometric_partial_sum (A b : ℝ) (N : ℕ) :
    (∑ m ∈ Finset.range N, (A + b * m) / (9 : ℝ)^m) =
      (9/8 : ℝ)*A + (9/64 : ℝ)*b -
        ((9/8 : ℝ)*(A+b*N) + (9/64 : ℝ)*b) / (9 : ℝ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ, Nat.cast_add, Nat.cast_one]
      field_simp
      ring

lemma weighted_geometric_sum_le (A b : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b) (N : ℕ) :
    (∑ m ∈ Finset.range N, (A + b * m) / (9 : ℝ)^m) ≤
      (9/8 : ℝ)*A + (9/64 : ℝ)*b := by
  rw [weighted_geometric_partial_sum]
  have htail : 0 ≤ ((9/8 : ℝ)*(A+b*N) + (9/64 : ℝ)*b) / (9 : ℝ)^N := by positivity
  linarith

/-- For the later stages the max in y_j takes its ratio branch. -/
lemma later_stageY {t : ℝ} (ht : 0 < t) (m : ℕ) :
    stageY (m+2) t = (9 : ℝ)^m / rhoTwo := by
  have hp : (1 : ℝ) ≤ 9 ^ m := one_le_pow₀ (by norm_num)
  have hρ : 0 < rhoTwo := by norm_num [rhoTwo]
  have hρ1 : rhoTwo ≤ 1 := by norm_num [rhoTwo]
  have hr : stageR (m+2) t = rhoTwo*t / 9^m := by
    simp only [stageR, show m+2 ≠ 0 by omega, show m+2 ≠ 1 by omega, if_false,
      Nat.add_sub_cancel]
  rw [stageY, hr]
  have hratio : t / (rhoTwo*t/9^m) = (9 : ℝ)^m / rhoTwo := by
    field_simp
  rw [hratio, max_eq_right]
  exact (le_div_iff₀ hρ).mpr (by linarith)

/-- The exact later-stage summand after expanding log(y_j). -/
lemma later_stage_summand {t : ℝ} (ht : 0 < t) (m : ℕ) :
    stageR (m+2) t * sampleCoefficient (m+2) (stageY (m+2) t) =
      rhoTwo*t * ((laterStageCoefficient + 2*Real.log (1/rhoTwo)) +
        (2*Real.log 9)*m) / (9 : ℝ)^m := by
  rw [later_stageY ht]
  have hlog : Real.log ((9 : ℝ)^m / rhoTwo) =
      Real.log (1/rhoTwo) + m*Real.log 9 := by
    rw [show (9 : ℝ)^m / rhoTwo = (1/rhoTwo) * (9 : ℝ)^m by ring,
      Real.log_mul (by norm_num [rhoTwo] : (1/rhoTwo) ≠ 0) (by positivity), Real.log_pow]
  simp only [stageR, sampleCoefficient, show m+2 ≠ 0 by omega,
    show m+2 ≠ 1 by omega, if_false, Nat.add_sub_cancel, hlog]
  ring

/-- Every finite retained schedule has at most the infinite coefficient S
before ceilings are introduced. -/
theorem stage_summand_sum_le {t : ℝ} (ht : 0 < t) {M : ℕ} (hM : 2 ≤ M) :
    (∑ j ∈ Finset.range M, stageR j t * sampleCoefficient j (stageY j t)) ≤
      smallGraphSeries * t := by
  let A := laterStageCoefficient + 2*Real.log (1/rhoTwo)
  let b := 2*Real.log (9 : ℝ)
  have hA : 0 ≤ A := by
    have hlog : 0 ≤ Real.log (1/rhoTwo) := Real.log_nonneg (by norm_num [rhoTwo])
    have hC : 0 ≤ laterStageCoefficient := by norm_num [laterStageCoefficient]
    dsimp [A]
    linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have htail := weighted_geometric_sum_le A b hA hb (M-2)
  have hρt : 0 ≤ rhoTwo*t := by norm_num [rhoTwo]; positivity
  have htail' := mul_le_mul_of_nonneg_left htail hρt
  have hsplit : M = 2 + (M-2) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hfirst : (∑ j ∈ Finset.range 2,
      stageR j t * sampleCoefficient j (stageY j t)) =
      2*t*stageZeroCoefficient + rhoOne*t*stageOneCoefficient := by
    norm_num [Finset.sum_range_succ, stageR, sampleCoefficient]
  rw [hfirst]
  have hrest : (∑ m ∈ Finset.range (M-2),
      stageR (2+m) t * sampleCoefficient (2+m) (stageY (2+m) t)) =
      rhoTwo*t * ∑ m ∈ Finset.range (M-2), (A+b*m)/(9 : ℝ)^m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Nat.add_comm 2 m, later_stage_summand ht]
    dsimp [A, b]
    ring
  rw [hrest]
  dsimp [A, b, smallGraphSeries] at *
  nlinarith

/-- The number of thinning bins plus the actual 200t cleanup bins. -/
def totalBins (M t : ℕ) : ℕ := (∑ j ∈ Finset.range M, stageN j t) + 200*t

/-- Ceilings cost at most one bin per thinning stage. -/
theorem totalBins_le {t M : ℕ} (ht : 0 < (t : ℝ)) (hM : 2 ≤ M)
    (hMt : (M : ℝ) ≤ t) : (totalBins M t : ℝ) ≤ binDenominator*t := by
  have hround (j : ℕ) : (stageN j (t : ℝ) : ℝ) ≤
      1000001 * (stageR j t * sampleCoefficient j (stageY j t)) + 1 := by
    have hr := stageR_pos ht j
    have hc := one_le_sampleCoefficient j (one_le_stageY j t)
    have h := (Nat.ceil_lt_add_one (show 0 ≤ 1000001 * stageR j (t : ℝ) *
      sampleCoefficient j (stageY j t) by positivity)).le
    change (stageN j (t : ℝ) : ℝ) ≤ _ at h
    nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.range M) (fun j _ => hround j)
  have hs := stage_summand_sum_le ht hM
  have hs' := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1000001)
  have hbin := bin_count_bound.1.trans bin_count_bound.2
  have hbin' : 1000001*smallGraphSeries + 201 < binDenominator := by
    norm_num at hbin
    convert hbin using 1
  have hbudget := mul_le_mul_of_nonneg_right hbin'.le ht.le
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Finset.mul_sum] at hsum
  simp only [totalBins, Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

/-- Every retained thinning batch meets the common lower bound used for
the simultaneous bin-eligibility concentration estimate. -/
theorem stageN_lower_for_bins {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (j : ℕ) (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    1000001*laterStageCoefficient*t/(10000*Real.log t) ≤ (stageN j t : ℝ) := by
  have hceil := Nat.le_ceil (1000001 * stageR j t * sampleCoefficient j (stageY j t))
  change _ ≤ (stageN j t : ℝ) at hceil
  apply le_trans _ hceil
  have hcut := (cutoff_lt_stageR_two ht hu).le
  norm_num [stageR] at hcut
  have hcoef : 0 < laterStageCoefficient := by norm_num [laterStageCoefficient]
  rcases j with _ | _ | j
  · calc
      _ = 1000001*laterStageCoefficient*(t/(10000*Real.log t)) := by ring
      _ ≤ 1000001*laterStageCoefficient*(rhoTwo*t) :=
        mul_le_mul_of_nonneg_left hcut (by positivity)
      _ ≤ _ := by
        norm_num [stageR, sampleCoefficient, stageZeroCoefficient, laterStageCoefficient, rhoTwo]
        linarith
  · calc
      _ = 1000001*laterStageCoefficient*(t/(10000*Real.log t)) := by ring
      _ ≤ 1000001*laterStageCoefficient*(rhoTwo*t) :=
        mul_le_mul_of_nonneg_left hcut (by positivity)
      _ ≤ _ := by
        norm_num [stageR, sampleCoefficient, stageOneCoefficient, laterStageCoefficient, rhoOne, rhoTwo]
        linarith
  · have hlog := Real.log_nonneg (one_le_stageY (j+2) t)
    have hc : laterStageCoefficient ≤ sampleCoefficient (j+2) (stageY (j+2) t) := by
      simp only [sampleCoefficient, show j+2 ≠ 0 by omega, show j+2 ≠ 1 by omega, if_false]
      linarith
    have hR := stageR_pos ht (j+2)
    have h₁ := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 1000001*laterStageCoefficient)
    have h₂ := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 1000001*stageR (j+2) t)
    calc
      _ = 1000001*laterStageCoefficient*(t/(10000*Real.log t)) := by ring
      _ ≤ 1000001*laterStageCoefficient*stageR (j+2) t := h₁
      _ ≤ _ := by nlinarith [h₂]

/-- The cleanup batch satisfies the same common lower bound. -/
theorem cleanup_lower_for_bins {t : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t) :
    1000001*laterStageCoefficient*t/(10000*Real.log t) ≤ 200*t := by
  apply (div_le_iff₀ (by linarith : 0 < 10000*Real.log t)).mpr
  have hcoef : 1000001*laterStageCoefficient ≤ 200*(10000*Real.log t) := by
    norm_num [laterStageCoefficient]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef ht.le]

end
end HadwigerConstant.Arithmetic.SmallGraphBins
