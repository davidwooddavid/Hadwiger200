import HadwigerConstant.WoodExtremal.Vendor.Sample

/-!
# The numbers `S_j`, `π_i`, `w_a`, `ψ(k)` and condition (2)

Section 3 of the paper.  The sequence `k₁, …, k_{m-1}` and the charged costs `L₁, …, L_{m-1}` are
functions `k L : ℕ → ℕ` (only the values at `1, …, m-1` matter).  `R` and `V` are integers.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace KtMinor45

open Finset

/-- `S_j = ∑_{a=1}^{j} L_a`. -/
def S (L : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => S L j + L (j + 1)

lemma S_eq_sum (L : ℕ → ℕ) (j : ℕ) : S L j = ∑ a ∈ Icc 1 j, L a := by
  induction j with
  | zero => simp [S]
  | succ j ih =>
    rw [S, ih, sum_Icc_succ_top (by omega)]

lemma S_mono (L : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : S L i ≤ S L j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · have := ih (by omega); rw [S]; omega
    · rw [show i = j + 1 by omega]

/-- `π_i = (V - R - 1) / (2 (V - S_{i-1}))`. -/
noncomputable def pi (V R : ℤ) (L : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((V : ℝ) - R - 1) / (2 * ((V : ℝ) - S L (i - 1)))

/-- `w_a = (1 + 1/k_a) π_a^{k_a - 1}` (with `0^0 = 1`). -/
noncomputable def w (V R : ℤ) (k L : ℕ → ℕ) (a : ℕ) : ℝ :=
  (1 + 1 / (k a : ℝ)) * pi V R L a ^ (k a - 1)

/-- `ψ(k) = (1 + 1/k) 2^{-k}`. -/
noncomputable def psi (k : ℕ) : ℝ := (1 + 1 / (k : ℝ)) * (2 : ℝ) ^ (-(k : ℤ))

lemma psi_le_one (k : ℕ) (hk : 1 ≤ k) : psi k ≤ 1 := by
  unfold psi
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 1 + 1 / (k : ℝ) ≤ 2 := by
    have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk'
    linarith
  have h2 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by norm_num) (by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk)
  have h3 : 0 ≤ (2 : ℝ) ^ (-(k : ℤ)) := by positivity
  nlinarith

/-- **Condition (2)**: `∑_{a=1}^{i-1} (w_a π_i)^{k_i} < 1/(k_i + 1)` for `1 ≤ i ≤ m - 1`. -/
def Cond2 (V R : ℤ) (k L : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ m - 1 →
    ∑ a ∈ Ico 1 i, (w V R k L a * pi V R L i) ^ (k i) < 1 / ((k i : ℝ) + 1)

/-- `0 ≤ π_1 ≤ π_2 ≤ ⋯ ≤ π_m < 1/2` (for `S_{m-1} ≤ R < V`). -/
lemma pi_bounds (V R : ℤ) (L : ℕ → ℕ) (m : ℕ) (hRV : R < V) (hS : (S L (m - 1) : ℤ) ≤ R)
    (i : ℕ) (hi : i ≤ m) : 0 ≤ pi V R L i ∧ pi V R L i < 1 / 2 := by
  have hSi : (S L (i - 1) : ℤ) ≤ R := le_trans (by exact_mod_cast S_mono L (by omega)) hS
  have hSi' : (S L (i - 1) : ℝ) ≤ R := by exact_mod_cast hSi
  have hRV' : (R : ℝ) + 1 ≤ V := by exact_mod_cast hRV
  have hpos : 0 < 2 * ((V : ℝ) - S L (i - 1)) := by linarith
  unfold pi
  refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
  rw [div_lt_iff₀ hpos]; linarith

lemma pi_mono (V R : ℤ) (L : ℕ → ℕ) (m : ℕ) (hRV : R < V) (hS : (S L (m - 1) : ℤ) ≤ R)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) : pi V R L i ≤ pi V R L j := by
  have hSj : (S L (j - 1) : ℤ) ≤ R := le_trans (by exact_mod_cast S_mono L (by omega)) hS
  have hSj' : (S L (j - 1) : ℝ) ≤ R := by exact_mod_cast hSj
  have hSij : (S L (i - 1) : ℝ) ≤ S L (j - 1) := by exact_mod_cast S_mono L (by omega)
  have hRV' : (R : ℝ) + 1 ≤ V := by exact_mod_cast hRV
  unfold pi
  apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

end KtMinor45
