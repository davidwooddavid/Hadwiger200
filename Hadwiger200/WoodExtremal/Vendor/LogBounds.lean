import Mathlib

/-!
# Rational bounds for logarithms

The paper's script evaluates logarithms in interval arithmetic.  Here we use exact rational
bounds instead: for `z ≥ 1` and `u = (z-1)/(z+1)`,
`2 ∑_{i<n} u^{2i+1}/(2i+1) ≤ log z ≤ 2 (∑_{i<n} u^{2i+1}/(2i+1) + u^{2n+1}/(1-u²))`
(Mathlib's `Real.sum_range_le_log_div` and `Real.log_div_le_sum_range_add`), after writing
`y = 2^e z` with `e = ⌊log₂ ⌊y⌋⌋`, and with rational bounds for `log 2`.
-/

namespace KtMinor45

open Finset

/-- `∑_{i<n} u^{2i+1}/(2i+1)`. -/
def atanhSum (u : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanhSum u n + u ^ (2 * n + 1) / (2 * n + 1)

lemma atanhSum_eq (u : ℚ) (n : ℕ) :
    ((atanhSum u n : ℚ) : ℝ) = ∑ i ∈ range n, (u : ℝ) ^ (2 * i + 1) / (2 * i + 1) := by
  induction n with
  | zero => simp [atanhSum]
  | succ n ih => rw [atanhSum, sum_range_succ, ← ih]; push_cast; ring

/-- Bounds for `log z`, `z ≥ 1`. -/
lemma log_bounds_of_one_le (z : ℝ) (hz : 1 ≤ z) (n : ℕ) :
    2 * ∑ i ∈ range n, ((z - 1) / (z + 1)) ^ (2 * i + 1) / (2 * i + 1) ≤ Real.log z ∧
    Real.log z ≤ 2 * (∑ i ∈ range n, ((z - 1) / (z + 1)) ^ (2 * i + 1) / (2 * i + 1) +
      ((z - 1) / (z + 1)) ^ (2 * n + 1) / (1 - ((z - 1) / (z + 1)) ^ 2)) := by
  set u := (z - 1) / (z + 1) with hu
  have hz1 : 0 < z + 1 := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hz1.le
  have hu1 : u < 1 := by rw [hu, div_lt_one hz1]; linarith
  have hzu : (1 + u) / (1 - u) = z := by
    rw [hu]; field_simp; ring
  have h1 := Real.sum_range_le_log_div hu0 hu1 n
  have h2 := Real.log_div_le_sum_range_add hu0 hu1 n
  rw [hzu] at h1 h2
  constructor <;> linarith

/-- Lower bound `2 ∑` for `log z` (`z ≥ 1`). -/
def logZLo (n : ℕ) (z : ℚ) : ℚ := 2 * atanhSum ((z - 1) / (z + 1)) n

/-- Upper bound for `log z` (`z ≥ 1`). -/
def logZHi (n : ℕ) (z : ℚ) : ℚ :=
  2 * (atanhSum ((z - 1) / (z + 1)) n +
    ((z - 1) / (z + 1)) ^ (2 * n + 1) / (1 - ((z - 1) / (z + 1)) ^ 2))

lemma logZ_sound (n : ℕ) (z : ℚ) (hz : 1 ≤ z) :
    ((logZLo n z : ℚ) : ℝ) ≤ Real.log z ∧ Real.log z ≤ ((logZHi n z : ℚ) : ℝ) := by
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  obtain ⟨h1, h2⟩ := log_bounds_of_one_le (z : ℝ) hz' n
  unfold logZLo logZHi
  push_cast
  rw [atanhSum_eq]
  push_cast
  exact ⟨h1, h2⟩

/-- The number of series terms used. -/
def nTerms : ℕ := 40

/-- Rational bounds for `log 2`. -/
def L2lo : ℚ := logZLo nTerms 2
def L2hi : ℚ := logZHi nTerms 2

lemma L2_sound : ((L2lo : ℚ) : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ ((L2hi : ℚ) : ℝ) := by
  have := logZ_sound nTerms 2 (by norm_num)
  simpa [L2lo, L2hi] using this

/-- The exponent `e` with `2^e ≤ y < 2^{e+1}` (for `1 ≤ y < 2^{300}`), by a bounded search. -/
def expoAux : ℕ → ℕ → ℚ → ℕ
  | 0, e, _ => e
  | fuel + 1, e, y => if (2 : ℚ) ^ (e + 1) ≤ y then expoAux fuel (e + 1) y else e

def expo (y : ℚ) : ℕ := expoAux 300 0 y

lemma expoAux_le : ∀ (fuel e : ℕ) (y : ℚ), (2 : ℚ) ^ e ≤ y → (2 : ℚ) ^ expoAux fuel e y ≤ y
  | 0, e, y, h => h
  | fuel + 1, e, y, h => by
    unfold expoAux
    split_ifs with h'
    · exact expoAux_le fuel (e + 1) y h'
    · exact h

lemma two_pow_expo_le (y : ℚ) (hy : 1 ≤ y) : ((2 : ℚ) ^ expo y) ≤ y :=
  expoAux_le 300 0 y (by simpa using hy)

/-- Lower bound for `log y`, `y ≥ 1`. -/
def logLo (y : ℚ) : ℚ := expo y * L2lo + logZLo nTerms (y / 2 ^ expo y)

/-- Upper bound for `log y`, `y ≥ 1`. -/
def logHi (y : ℚ) : ℚ := expo y * L2hi + logZHi nTerms (y / 2 ^ expo y)

theorem log_sound (y : ℚ) (hy : 1 ≤ y) :
    ((logLo y : ℚ) : ℝ) ≤ Real.log y ∧ Real.log y ≤ ((logHi y : ℚ) : ℝ) := by
  have he := two_pow_expo_le y hy
  have hpos : (0 : ℚ) < 2 ^ expo y := by positivity
  have hz : 1 ≤ y / 2 ^ expo y := by rw [le_div_iff₀ hpos, one_mul]; exact he
  obtain ⟨hz1, hz2⟩ := logZ_sound nTerms _ hz
  obtain ⟨hl1, hl2⟩ := L2_sound
  have hsplit : Real.log (y : ℝ) = expo y * Real.log 2 + Real.log (((y / 2 ^ expo y : ℚ) : ℝ)) := by
    push_cast
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    ring
  have he0 : (0 : ℝ) ≤ expo y := by positivity
  unfold logLo logHi
  push_cast
  rw [hsplit]
  constructor
  · have := mul_le_mul_of_nonneg_left hl1 he0
    push_cast at hz1 ⊢
    linarith
  · have := mul_le_mul_of_nonneg_left hl2 he0
    push_cast at hz2 ⊢
    linarith

end KtMinor45
