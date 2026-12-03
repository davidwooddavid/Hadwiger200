import HadwigerConstant.Nguyen.FitSequence

/-!
# Prefix floors and non-jump counts

Nguyen's critical landmarks are precisely the positions where the
prefix-weight quotient does not increase. Each part weighs less than k,
so the quotient increases by zero or one. Exact counting, rather than
an asymptotic estimate, gives the later residual-part identity.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen.CriticalFitSequence
open scoped BigOperators Classical
universe u
variable {V : Type u} [DecidableEq V] {P : Finset V} {weight : V → ℕ} {k : ℕ}
variable (Q : CriticalFitSequence P weight k)

theorem prefixWeight_succ (i : Fin Q.n) :
    Q.prefixWeight (i.val + 1) = Q.prefixWeight i.val + partWeight weight (Q.part i) := by
  have hterm (j : Fin Q.n) :
      (if j.val < i.val + 1 then partWeight weight (Q.part j) else 0) =
        (if j.val < i.val then partWeight weight (Q.part j) else 0) +
          (if j = i then partWeight weight (Q.part j) else 0) := by
    by_cases hji : j = i
    · subst j
      simp
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      by_cases hlt : j.val < i.val
      · simp [hji, hlt, show j.val < i.val + 1 by omega]
      · simp [hji, hlt, show ¬ j.val < i.val + 1 by omega]
  unfold prefixWeight
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

theorem prefixWeight_mono : Monotone Q.prefixWeight := by
  intro a b hab
  unfold prefixWeight
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < a
  · simp [hi, lt_of_lt_of_le hi hab]
  · simp [hi]

/-- A single original part changes the prefix floor by zero or one. -/
theorem floor_step (hk : 1 ≤ k) (i : Fin Q.n) :
    Q.prefixWeight (i.val + 1) / k = Q.prefixWeight i.val / k ∨
    Q.prefixWeight (i.val + 1) / k = Q.prefixWeight i.val / k + 1 := by
  have hkpos : 0 < k := hk
  have hle : Q.prefixWeight i.val / k ≤ Q.prefixWeight (i.val + 1) / k :=
    Nat.div_le_div_right (Q.prefixWeight_mono (Nat.le_succ i.val))
  have hupper := Nat.lt_mul_div_succ (Q.prefixWeight i.val) hkpos
  have hfit := Q.fit i
  have hsum := Q.prefixWeight_succ i
  have hlt : Q.prefixWeight (i.val + 1) < (Q.prefixWeight i.val / k + 2) * k := by
    nlinarith
  have hdiv := (Nat.div_lt_iff_lt_mul hkpos).mpr hlt
  omega

/-- A non-jump position, in the paper's zero-based convention. -/
def IsNonJump (m : ℕ) : Prop := Q.prefixWeight (m + 1) / k = Q.prefixWeight m / k

/-- The exact number of non-jumps strictly before m. -/
noncomputable def nonJumpCount (m : ℕ) : ℕ :=
  ((Finset.range m).filter Q.IsNonJump).card

@[simp] theorem nonJumpCount_zero : Q.nonJumpCount 0 = 0 := by simp [nonJumpCount]

theorem nonJumpCount_succ (m : ℕ) :
    Q.nonJumpCount (m + 1) = Q.nonJumpCount m + if Q.IsNonJump m then 1 else 0 := by
  classical
  by_cases h : Q.IsNonJump m
  · simp [nonJumpCount, Finset.range_add_one, Finset.filter_insert, h]
  · simp [nonJumpCount, Finset.range_add_one, Finset.filter_insert, h]

/-- The sequence begins with a non-jump because its first part weighs less than k. -/
theorem first_nonJump : Q.IsNonJump 0 := by
  let i : Fin Q.n := ⟨0, Q.positive⟩
  have hsucc := Q.prefixWeight_succ i
  have hfit := Q.fit i
  change Q.prefixWeight 1 / k = Q.prefixWeight 0 / k
  simpa only [i, Q.prefixWeight_zero, Nat.zero_add, Nat.zero_div, Nat.div_eq_of_lt hfit] using
    congrArg (fun n => n / k) hsucc

/-- Exact jump/non-jump accounting before every original position. -/
theorem floor_add_nonJumpCount (hk : 1 ≤ k) (m : ℕ) (hm : m ≤ Q.n) :
    Q.prefixWeight m / k + Q.nonJumpCount m = m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hmn : m < Q.n := by omega
      have hi := ih (by omega)
      have hs := Q.nonJumpCount_succ m
      rcases Q.floor_step hk ⟨m, hmn⟩ with h | h
      · change Q.prefixWeight (m + 1) / k = Q.prefixWeight m / k at h
        have hn : Q.IsNonJump m := h
        rw [if_pos hn] at hs
        change Q.prefixWeight (m + 1) / k + Q.nonJumpCount (m + 1) = m + 1
        omega
      · change Q.prefixWeight (m + 1) / k = Q.prefixWeight m / k + 1 at h
        have hn : ¬ Q.IsNonJump m := by unfold IsNonJump; omega
        rw [if_neg hn] at hs
        change Q.prefixWeight (m + 1) / k + Q.nonJumpCount (m + 1) = m + 1
        omega

/-- Distinct non-jumps have strictly increasing prefix floors. This
also rules out consecutive non-jumps, as in Nguyen's criticality condition. -/
theorem nonJump_floor_strict (hk : 1 ≤ k) (i j : Fin Q.n) (hij : i < j)
    (hj : Q.IsNonJump j.val) :
    Q.prefixWeight i.val / k < Q.prefixWeight j.val / k := by
  have hprefix := Q.prefixWeight_mono (show i.val + 1 ≤ j.val by exact hij)
  have his := Q.prefixWeight_succ i
  have hjs := Q.prefixWeight_succ j
  have hpair := Q.pair_weight i j (ne_of_lt hij)
  have hlower := Nat.div_mul_le_self (Q.prefixWeight i.val) k
  have hupper := Nat.lt_mul_div_succ (Q.prefixWeight (j.val + 1)) (show 0 < k from hk)
  change Q.prefixWeight (j.val + 1) / k = Q.prefixWeight j.val / k at hj
  rw [hj] at hupper
  have hprod : (Q.prefixWeight i.val / k + 1) * k <
      (Q.prefixWeight j.val / k + 1) * k := by nlinarith
  nlinarith

end HadwigerConstant.Nguyen.CriticalFitSequence
