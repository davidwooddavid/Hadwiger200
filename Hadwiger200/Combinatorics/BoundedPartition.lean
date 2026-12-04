import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Partitions into bounded parts

This is the finite partition step of paper Lemma `sg:sampling`, whose splitting
argument is attributed there to Liu and Luo. The parts are nonempty and form an
actual mathlib `Finpartition`. Their sizes and number have the exact bounds used
by the sampling proof.
-/

namespace HadwigerConstant.Combinatorics

open scoped Classical

universe u

variable {V : Type u}

/-- The bounded-part partition used in paper `sg:sampling`. -/
theorem exists_bounded_finpartition (I : Finset V) (hI : I.Nonempty)
    (σ : ℕ) (hσ : 0 < σ) :
    ∃ P : Finpartition I,
      (∀ J ∈ P.parts, J.card ≤ σ) ∧
      (P.parts.card : ℝ) ≤ 1 + (I.card : ℝ) / (σ : ℝ) := by
  classical
  by_cases hσone : σ = 1
  · subst σ
    refine ⟨⊥, ?_, ?_⟩
    · intro J hJ
      obtain ⟨x, _, rfl⟩ := Finpartition.mem_bot_iff.mp hJ
      simp
    · rw [Finpartition.card_bot]
      simp only [Nat.cast_one, div_one]
      linarith
  · have hσtwo : 1 < σ := by omega
    have hN : 0 < I.card := Finset.card_pos.mpr hI
    let q : ℕ := I.card / σ + 1
    have hq : 0 < q := Nat.succ_pos _
    have hqle : q ≤ I.card := Nat.succ_le_of_lt (Nat.div_lt_self hN hσtwo)
    obtain ⟨P, hP, hcard⟩ := Finpartition.exists_equipartition_card_eq I hq.ne' hqle
    have hNlt : I.card < q * σ :=
      (Nat.div_lt_iff_lt_mul hσ).mp (Nat.lt_succ_self (I.card / σ))
    have havg : I.card / q < σ :=
      (Nat.div_lt_iff_lt_mul hq).mpr (by simpa only [Nat.mul_comm] using hNlt)
    refine ⟨P, ?_, ?_⟩
    · intro J hJ
      have hbound := hP.card_part_le_average_add_one hJ
      rw [hcard] at hbound
      exact hbound.trans (Nat.succ_le_of_lt havg)
    · have hσreal : (0 : ℝ) < σ := Nat.cast_pos.mpr hσ
      have hdiv : ((I.card / σ : ℕ) : ℝ) ≤ (I.card : ℝ) / (σ : ℝ) := by
        apply (le_div_iff₀ hσreal).mpr
        exact_mod_cast Nat.div_mul_le_self I.card σ
      calc
        (P.parts.card : ℝ) = ((I.card / σ : ℕ) : ℝ) + 1 := by
          rw [hcard]
          simp only [q, Nat.cast_add, Nat.cast_one]
        _ ≤ (I.card : ℝ) / (σ : ℝ) + 1 := add_le_add hdiv le_rfl
        _ = 1 + (I.card : ℝ) / (σ : ℝ) := by ring

end HadwigerConstant.Combinatorics
