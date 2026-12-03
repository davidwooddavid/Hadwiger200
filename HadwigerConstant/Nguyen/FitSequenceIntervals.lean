import HadwigerConstant.Nguyen.FitSequenceLandmarks

/-!
# Inclusive blocks between consecutive critical landmarks

These are the exact block-length and weight inequalities used for the
palette overlap step in Nguyen's Claim4.7. The inclusive block contains
one more part than the landmark-index difference and hence at least
three parts. The last landmark's carry/tail count is also restated
without natural subtraction on the sequence length.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen.CriticalFitSequence
open scoped BigOperators Classical
universe u
variable {V : Type u} [DecidableEq V] {P : Finset V} {weight : V → ℕ} {k : ℕ}
variable (Q : CriticalFitSequence P weight k)

/-- The sum of the original weights on the inclusive index interval. -/
def intervalWeight (a b : ℕ) : ℕ :=
  ∑ i : Fin Q.n, if a ≤ i.val ∧ i.val ≤ b then partWeight weight (Q.part i) else 0

/-- Exact prefix decomposition, with no subtraction of weights. -/
theorem prefixWeight_interval (a b : ℕ) (hab : a ≤ b + 1) :
    Q.prefixWeight (b + 1) = Q.prefixWeight a + Q.intervalWeight a b := by
  have hterm (i : Fin Q.n) :
      (if i.val < b + 1 then partWeight weight (Q.part i) else 0) =
        (if i.val < a then partWeight weight (Q.part i) else 0) +
          (if a ≤ i.val ∧ i.val ≤ b then partWeight weight (Q.part i) else 0) := by
    split_ifs <;> omega
  unfold prefixWeight intervalWeight
  simp_rw [hterm]
  exact Finset.sum_add_distrib

/-- Consecutive landmarks are separated by at least two positions. -/
theorem adjacent_landmark_gap (hk : 1 ≤ k) (r t : Fin Q.landmarkCount)
    (hrt : t.val = r.val + 1) :
    (Q.landmark t).val - (Q.landmark r).val = Q.landmarkQ t - Q.landmarkQ r + 1 ∧
      2 ≤ (Q.landmark t).val - (Q.landmark r).val := by
  have hrt' : r < t := by change r.val < t.val; omega
  have hq := Q.landmarkQ_strictMono hk hrt'
  have hr := Q.landmark_index_eq hk r
  have ht := Q.landmark_index_eq hk t
  omega

/-- The inclusive block has weight less than k times one fewer than its
number of parts, exactly the palette-overlap inequality of Claim4.7. -/
theorem adjacent_landmark_weight (hk : 1 ≤ k) (r t : Fin Q.landmarkCount)
    (hrt : t.val = r.val + 1) :
    Q.intervalWeight (Q.landmark r).val (Q.landmark t).val <
      ((Q.landmark t).val - (Q.landmark r).val) * k := by
  have hrt' : r < t := by change r.val < t.val; omega
  have hpos := Q.landmark_strictMono hrt'
  have hq := Q.landmarkQ_strictMono hk hrt'
  have hgap := (Q.adjacent_landmark_gap hk r t hrt).1
  have hlow := Q.landmark_floor_lower r
  have hupp := Q.landmark_floor_upper hk t
  have hsplit := Q.prefixWeight_interval (Q.landmark r).val (Q.landmark t).val
    (by have h := hpos; change (Q.landmark r).val < (Q.landmark t).val at h; omega)
  have hcoeff : Q.landmarkQ t + 1 =
      ((Q.landmark t).val - (Q.landmark r).val) + Q.landmarkQ r := by omega
  rw [hcoeff, Nat.add_mul] at hupp
  omega

/-- The exact residual carry-plus-tail count used by Lemma4.5. -/
theorem last_residual_count (hk : 1 ≤ k) :
    let last : Fin Q.landmarkCount :=
      ⟨Q.landmarkCount - 1, Nat.sub_lt Q.landmarkCount_pos (by omega)⟩
    Q.n = (partWeight weight P / k - Q.landmarkQ last) + (Q.landmark last).val + 1 := by
  intro last
  have h := Q.landmark_tail_count hk
  have ha := (Q.landmark last).isLt
  change Q.n - ((Q.landmark last).val + 1) = partWeight weight P / k - Q.landmarkQ last at h
  omega

end HadwigerConstant.Nguyen.CriticalFitSequence
