import HadwigerConstant.SmallGraphs.Cleanup
import HadwigerConstant.Arithmetic.SmallGraphConcentration

/-! # The exact final cleanup round under the manuscript's numerical ranges -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphConcentration
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

/-- The literal 200t cleanup bins remove every remaining vertex in some
outcome. Each original independent-set sample has exact marginal 1/r*. -/
theorem cleanup_actual (G : SimpleGraph V) {t : ℕ} (ht : 0 < (t : ℝ))
    (hu : 740 ≤ Real.log (t : ℝ))
    (hcard : (Fintype.card V : ℝ) ≤ (t : ℝ)^(6/5 : ℝ))
    (hχ : fractionalChromaticNumber G ≤ (t : ℝ)/(10000*Real.log t))
    (E : Fin (200*t) → Finset V)
    (hcover : ∀ v, ((200*t : ℕ) : ℝ)/1000000 ≤ eligibleCount E v) :
    ∃ I : Fin (200*t) → Finset V, (∀ k, G.IsIndepSet (I k : Set V)) ∧
      ∀ v, ∃ k, v ∈ I k ∩ E k := by
  have hu0 : 0 < Real.log (t : ℝ) := by linarith
  have he := twenty_thousand_mul_le_exp hu
  rw [Real.exp_log ht] at he
  have hr : 1 ≤ (t : ℝ)/(10000*Real.log t) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  apply exists_cleanup_cover G ((t : ℝ)/(10000*Real.log t)) 1000000 hr (by norm_num) hχ E hcover
  have hexponent : -(1/((t : ℝ)/(10000*Real.log t))*((200*t : ℕ) : ℝ)/1000000) =
      -2*Real.log (t : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hexponent]
  calc
    _ ≤ (t : ℝ)^(6/5 : ℝ)*Real.exp (-2*Real.log t) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp ((6/5-2 : ℝ)*Real.log t) := by
      rw [Real.rpow_def_of_pos ht, ← Real.exp_add]
      congr 1
      ring
    _ < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by nlinarith)

end
end HadwigerConstant.SmallGraphs
