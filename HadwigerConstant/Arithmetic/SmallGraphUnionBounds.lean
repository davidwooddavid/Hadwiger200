import HadwigerConstant.SmallGraphs.DominatingSampling
import HadwigerConstant.Arithmetic.SmallGraphPrivateOrder

/-!
# The exact small-graph union bound

This is sg:union-bounds. It bounds the literal cut-test family before
combining localisation, private-set and complement failure probabilities.
All exponential comparisons are proved throughout log(t)>=740.
-/

namespace HadwigerConstant.Arithmetic.SmallGraphUnionBounds
open SmallGraphStageParameters SmallGraphLocalRates SmallGraphPrivateRates
open SmallGraphConcentration SmallGraphs
noncomputable section
set_option maxHeartbeats 4000000

lemma square_lt_exp_tenth {u : ℝ} (hu : 740 ≤ u) : u ^ 2 < Real.exp (u / 10) := by
  have hu0 : 0 < u := by linarith
  have hc : (1 : ℝ) < (1 / 10 : ℝ)^8 * 740^6 / (Nat.factorial 8 : ℝ) := by norm_num
  calc
    _ = 1 * u^2 := by ring
    _ < ((1 / 10 : ℝ)^8 * 740^6 / (Nat.factorial 8 : ℝ)) * u^2 :=
      mul_lt_mul_of_pos_right hc (sq_pos_of_pos hu0)
    _ ≤ ((1 / 10 : ℝ)^8 * u^6 / (Nat.factorial 8 : ℝ)) * u^2 := by gcongr
    _ = (u / 10)^8 / (Nat.factorial 8 : ℝ) := by ring
    _ ≤ Real.exp (u / 10) := Real.pow_div_factorial_le_exp _ (by positivity) 8

lemma stageK_lower {t : ℝ} (ht : 0 < t) (j : ℕ) : 85 * t ≤ (stageK j t : ℝ) := by
  rcases j with _ | _ | j
  · have h : degreeZero * t ≤ (stageK 0 t : ℝ) := Nat.le_ceil _
    norm_num [degreeZero] at h
    linarith
  · have h : degreeOne * t ≤ (stageK 1 t : ℝ) := Nat.le_ceil _
    norm_num [degreeOne] at h
    linarith
  · have h : degreeLater * t * stageY (j + 2) t ≤ (stageK (j + 2) t : ℝ) := by
      simp only [stageK, show j + 2 ≠ 0 by omega, if_false, show j + 2 ≠ 1 by omega]
      exact Nat.le_ceil _
    have hy := one_le_stageY (j + 2) t
    norm_num [degreeLater] at h
    nlinarith

lemma cut_family_log_bound {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) {k : ℕ} (hk : 85 * t ≤ (k : ℝ)) :
    (cutSampleCount n k : ℝ) ≤ Real.log t / 7 * t ^ (1 / 5 : ℝ) + 1 ∧
    Real.log (2 * (n + 1) ^ (cutSampleCount n k + 2)) ≤
      (Real.log t)^2 * t ^ (1 / 5 : ℝ) := by
  let u := Real.log t
  let a := t ^ (1 / 5 : ℝ)
  have hu0 : 0 < u := by dsimp [u]; linarith
  have ha : 1 ≤ a := Real.one_le_rpow (one_le_t ht hu) (by norm_num)
  have hn0 : 0 < n := by linarith
  have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hnExp : n ≤ Real.exp (6 * u / 5) := by
    convert hn using 1
    rw [Real.rpow_def_of_pos ht]
    congr 1
    dsimp [u]
    ring
  have hlogn : Real.log n ≤ 6 * u / 5 := (Real.log_le_iff_le_exp hn0).mpr hnExp
  have hlog2n : Real.log (2 * n) ≤ 17 * u / 14 := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn0.ne']
    have h2 := Real.log_two_lt_d9
    dsimp [u] at *
    linarith
  have hlog0 : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  have hpow : t ^ (6 / 5 : ℝ) = t * a := by
    dsimp [a]
    calc
      _ = t ^ ((1 : ℝ) + 1 / 5) := by norm_num
      _ = t ^ (1 : ℝ) * t ^ (1 / 5 : ℝ) := Real.rpow_add ht _ _
      _ = _ := by rw [Real.rpow_one]
  have hratio : n / (k : ℝ) ≤ a / 85 := by
    apply (div_le_iff₀ hk0).mpr
    calc
      n ≤ t * a := hn.trans_eq hpow
      _ = (a / 85) * (85 * t) := by ring
      _ ≤ (a / 85) * k := mul_le_mul_of_nonneg_left hk (by positivity)
  have hs : (cutSampleCount n k : ℝ) ≤ u / 7 * a + 1 := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 10 * (n / (k : ℝ)) * Real.log (2 * n)
      by positivity)).le
    change (cutSampleCount n k : ℝ) ≤ _ at hceil
    have hprod : 10 * (n / (k : ℝ)) * Real.log (2 * n) ≤ u / 7 * a := by
      calc
        _ ≤ 10 * (a / 85) * (17 * u / 14) := by gcongr
        _ = _ := by ring
    linarith
  refine ⟨hs, ?_⟩
  have hlogPlus : Real.log (n + 1) ≤ 17 * u / 14 :=
    (Real.log_le_log (by linarith : 0 < n + 1) (by linarith : n + 1 ≤ 2 * n)).trans hlog2n
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (n + 1) ^ (cutSampleCount n k + 2) ≠ 0),
    Real.log_pow]
  have hmain : ((cutSampleCount n k : ℝ) + 2) * Real.log (n + 1) ≤
      (u / 7 * a + 3) * (17 * u / 14) := by
    apply mul_le_mul (by linarith) hlogPlus (Real.log_nonneg (by linarith)) (by positivity)
  have hpoly : u^2 ≤ u^2 * a := by nlinarith [sq_nonneg u]
  have hlarge : 740 * u ≤ u^2 := by nlinarith
  push_cast
  have h2 := Real.log_two_lt_d9
  dsimp [u, a] at *
  nlinarith

/-- The exact sum of all three source failure bounds is below1/10. -/
theorem union_bounds_of_q_bound {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) {k q : ℕ}
    (hk : 85 * t ≤ (k : ℝ))
    (hq : (q : ℝ) ≤ 1029 * (10000 * Real.log t)^2) :
    (4 * (q : ℝ) + 2 * (n + 1) ^ (cutSampleCount n k + 2) + 2 * (2*n^2 + 1)) *
      Real.exp (-t ^ (1 / 3 : ℝ)) < 1 / 10 := by
  let u := Real.log t
  let a := t ^ (1 / 5 : ℝ)
  let b := t ^ (3 / 10 : ℝ)
  let c := t ^ (1 / 3 : ℝ)
  have hu0 : 0 < u := by dsimp [u]; linarith
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht _
  have hb0 : 0 < b := Real.rpow_pos_of_pos ht _
  have haExp : a = Real.exp (u / 5) := by dsimp [a]; rw [Real.rpow_def_of_pos ht]; congr 1; dsimp [u]; ring
  have hbExp : b = Real.exp (3*u/10) := by dsimp [b]; rw [Real.rpow_def_of_pos ht]; congr 1; dsimp [u]; ring
  have hcExp : c = Real.exp (u/3) := by dsimp [c]; rw [Real.rpow_def_of_pos ht]; congr 1; dsimp [u]; ring
  have hSquare : u^2*a < b := by
    calc
      _ < Real.exp (u/10) * a := mul_lt_mul_of_pos_right (square_lt_exp_tenth hu) ha0
      _ = b := by rw [haExp, hbExp, ← Real.exp_add]; congr 1; ring
  have hLinear : 4*u ≤ b := by
    have he := Real.pow_div_factorial_le_exp (3*u/10) (by positivity) 2
    rw [← hbExp] at he
    norm_num [Nat.factorial] at he
    have hpow : 740*u ≤ u^2 := by dsimp [u] at *; nlinarith
    nlinarith
  have h4q : 4*(q : ℝ) ≤ Real.exp u := by
    have hp := private_rounding_polynomial hu
    norm_num [deviation] at hp
    dsimp [u] at *
    nlinarith [sq_nonneg (Real.log t)]
  have hQ : 4*(q : ℝ) ≤ Real.exp b := h4q.trans (Real.exp_le_exp.mpr (by linarith))
  have hMatch : 2*(n+1)^(cutSampleCount n k + 2) ≤ Real.exp b := by
    apply (Real.log_le_iff_le_exp (by positivity : 0 < 2*(n+1)^(cutSampleCount n k + 2))).mp
    exact (cut_family_log_bound ht hu hn1 hn hk).2.trans hSquare.le
  have hnExp : n ≤ Real.exp (6*u/5) := by
    convert hn using 1
    rw [Real.rpow_def_of_pos ht]
    congr 1
    dsimp [u]
    ring
  have hn2 : n^2 ≤ Real.exp (12*u/5) := by
    calc
      _ ≤ Real.exp (6*u/5) * Real.exp (6*u/5) := by nlinarith
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hSix : (6 : ℝ) ≤ Real.exp u := by
    have he := twenty_thousand_mul_le_exp hu
    dsimp [u] at *
    linarith
  have hNodes : 2*(2*n^2+1) ≤ Real.exp b := by
    calc
      _ ≤ 6*Real.exp (12*u/5) := by nlinarith [sq_nonneg (n-1)]
      _ ≤ Real.exp u * Real.exp (12*u/5) := mul_le_mul_of_nonneg_right hSix (Real.exp_pos _).le
      _ = Real.exp (17*u/5) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp b := Real.exp_le_exp.mpr (by linarith)
  have hThree : (3 : ℝ) ≤ Real.exp b := by
    have he := Real.add_one_le_exp b
    linarith
  have hTotal : 4*(q : ℝ) + 2*(n+1)^(cutSampleCount n k+2) + 2*(2*n^2+1) ≤ Real.exp (2*b) := by
    calc
      _ ≤ 3 * Real.exp b := by linarith
      _ ≤ Real.exp b * Real.exp b := mul_le_mul_of_nonneg_right hThree (Real.exp_pos _).le
      _ = Real.exp (2*b) := by rw [← Real.exp_add]; congr 1; ring
  have hSplit : c = b * Real.exp (u/30) := by
    rw [hbExp, hcExp, ← Real.exp_add]
    congr 1
    ring
  have hExp30 : 4 < Real.exp (u/30) := by
    have he := Real.add_one_le_exp (u/30)
    dsimp [u] at *
    linarith
  have hGap : 4*b < c := by rw [hSplit]; nlinarith
  have hc20 : 20 < c := by
    rw [hcExp]
    have he := Real.add_one_le_exp (u/3)
    dsimp [u] at *
    linarith
  have hExp10 : (11 : ℝ) ≤ Real.exp 10 := by have he := Real.add_one_le_exp (10 : ℝ); linarith
  have hTail : Real.exp (-10) ≤ (1/11 : ℝ) := by
    rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 11) hExp10
  calc
    _ ≤ Real.exp (2*b) * Real.exp (-c) :=
      mul_le_mul_of_nonneg_right hTotal (Real.exp_pos _).le
    _ = Real.exp (2*b-c) := by rw [← Real.exp_add]; congr 1
    _ < Real.exp (-10) := Real.exp_lt_exp.mpr (by linarith)
    _ ≤ (1/11 : ℝ) := hTail
    _ < 1/10 := by norm_num

/-- sg:union-bounds for the actual rounded stage parameters. -/
theorem stage_union_bounds {t n : ℝ} (ht : 0 < t) (hu : 740 ≤ Real.log t)
    (hn1 : 1 ≤ n) (hn : n ≤ t ^ (6 / 5 : ℝ)) (j : ℕ)
    (hr : t / (10000 * Real.log t) ≤ stageR j t) :
    (4 * (stageQ j : ℝ) + 2 * (n + 1) ^ (cutSampleCount n (stageK j t) + 2) +
      2 * (2*n^2 + 1)) * Real.exp (-t ^ (1 / 3 : ℝ)) < 1 / 10 := by
  apply union_bounds_of_q_bound ht hu hn1 hn (stageK_lower ht j)
  apply (stageQ_le ht j).trans
  have hy := stageY_le_log ht hu j hr
  have hy0 := one_le_stageY j t
  gcongr

end
end HadwigerConstant.Arithmetic.SmallGraphUnionBounds
