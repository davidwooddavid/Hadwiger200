import HadwigerConstant.WoodExtremal.Vendor.Small
import HadwigerConstant.WoodExtremal.Vendor.Lemma9
import HadwigerConstant.WoodExtremal.Vendor.Lemma12
import HadwigerConstant.WoodExtremal.Vendor.Large13

/-!
# Theorem 1

For every integer `t ≥ 2`, every graph `G` with `d(G) ≥ 4.5 t √(log t)` has a `K_t` minor.

Section 4 of the paper: `t ∈ {2, 3}` directly (a cycle), `4 ≤ t ≤ 400` by Lemma 9,
`401 ≤ t ≤ 10^35` by Lemma 12, and `t > 10^35` by Lemma 13, since `e^80 < 10^35`.
-/

namespace KtMinor45

open Real

universe u

/-- `log t ≥ 80` for `t > 10^35`, since `e^80 < 5.6 ⋅ 10^34`. -/
lemma log_ge_80 {t : ℕ} (ht : 10 ^ 35 < t) : 80 ≤ Real.log t := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h80 : Real.exp 80 < 10 ^ 35 := by
    have : Real.exp 80 = Real.exp 1 ^ 80 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc Real.exp 1 ^ 80 < (2.7182818286 : ℝ) ^ 80 := pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < 10 ^ 35 := by norm_num
  have ht' : (10 : ℝ) ^ 35 < t := by exact_mod_cast ht
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- **Theorem 1.** For every integer `t ≥ 2`, every graph `G` with `d(G) ≥ 4.5 t √(log t)` has a
`K_t` minor. -/
theorem theorem_Kt (t : ℕ) (ht : 2 ≤ t) {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hd : 4.5 * t * √(Real.log t) ≤ density G) : HasKMinor G t := by
  have hl2 := Real.log_two_gt_d9
  rcases (show t = 2 ∨ t = 3 ∨ (4 ≤ t ∧ t ≤ 400) ∨ (401 ≤ t ∧ t ≤ 10 ^ 35) ∨ 10 ^ 35 < t by omega)
    with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · -- `d(G) > 0`
    apply theorem_t2
    have : 0 < 4.5 * ((2 : ℕ) : ℝ) * √(Real.log ((2 : ℕ) : ℝ)) := by
      push_cast
      have : 0 < √(Real.log 2) := Real.sqrt_pos.mpr (by linarith)
      positivity
    linarith
  · -- `d(G) > 1`
    apply theorem_t3
    have hl3 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hs : (1 / 4 : ℝ) ≤ √(Real.log 3) := by
      apply Real.le_sqrt_of_sq_le; nlinarith
    have : (1 : ℝ) < 4.5 * ((3 : ℕ) : ℝ) * √(Real.log ((3 : ℕ) : ℝ)) := by
      push_cast; nlinarith
    linarith
  · exact lemma_small t h1 h2 G hd
  · exact lemma_middle t h1 h2 G hd
  · exact lemma_large t (log_ge_80 h1) G hd

/-- **Theorem 1**, with the density hypothesis written as `v(G) ≥ 1` and
`e(G) ≥ 4.5 t √(log t) v(G)`. -/
theorem kt_minor_45 : ∀ (t : ℕ), 2 ≤ t → ∀ (V : Type u) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 1 ≤ Fintype.card V →
    (4.5 : ℝ) * t * √(Real.log t) * Fintype.card V ≤ G.edgeFinset.card → HasKMinor G t := by
  classical
  intro t ht V _ G _ hV he
  apply theorem_Kt t ht G
  unfold density densOf
  rw [if_neg (by omega), eC_eq_card, le_div_iff₀ (by exact_mod_cast hV)]
  exact he

end KtMinor45
