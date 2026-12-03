import HadwigerConstant.Colouring.Uniformisation
import HadwigerConstant.Targets

/-!
# Conditional final assembly of the two main theorems

The declarations called `Input` record the four precise interfaces in the
paper's final proof. This module proves their implication to the targets
through Lemma `finite:uniform` and the exact leading coefficients.
VerifiedInputs and IntermediateDensity.Result discharge all four interfaces.
Main.lean states the resulting unconditional main theorems.
-/

set_option autoImplicit false

namespace HadwigerConstant.Colouring

open Graph
open Arithmetic.Assembly Arithmetic.EntryMargins Arithmetic.Uniformisation
open scoped Classical
universe u

/-- The density consequence of the external extremal theorem `pre:kostochka`.
The proposition is discharged in VerifiedInputs.lean. -/
def ExtremalDensityInput : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (t : ℕ), 2 ≤ t → Nonempty V →
    ¬ HasCliqueMinor G t → density G < (9 : ℝ) / 2 * t * Real.sqrt (Real.log t)

/-- The contrapositive of paper `final:intermediate-density`, with its exact upper
logarithmic range 1000. Proved in IntermediateDensity.Result. -/
def IntermediateDensityInput : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    11 ≤ Real.log t → Real.log t ≤ 1000 → Nonempty V →
    ¬ HasCliqueMinor G t → density G < 90 * (t : ℝ)

/-- The ordinary part of Theorem `list:finitebound`, proved in FiniteColouring.Result. -/
def OrdinaryFiniteInput : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (chromaticNumberNat G : ℝ) ≤ ordinaryLeadingCoefficient * ((hadwigerNumber G : ℝ) + 1) +
      10000 * (paperReserveThreshold : ℝ) + 2000

/-- The list part of Theorem `list:finitebound`, proved in FiniteColouring.Result. -/
def ListFiniteInput : Prop :=
  ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    (listChromaticNumber G : ℝ) ≤ listLeadingCoefficient * ((hadwigerNumber G : ℝ) + 1) +
      10000 * (paperReserveThreshold : ℝ) + 2000

/-- The generic final implication from the four exact input propositions.
Main.lean applies this theorem to their unconditional verified proofs. -/
theorem main_theorems_of_paper_inputs (hext : ExtremalDensityInput.{u})
    (hmedium : IntermediateDensityInput.{u})
    (hordinary : OrdinaryFiniteInput.{u}) (hlist : ListFiniteInput.{u}) :
    OrdinaryMainStatement.{u} ∧ ListMainStatement.{u} := by
  have assemble (V : Type u) [Fintype V] (G : SimpleGraph V) (listCase : Bool)
      (M : ℝ) (hM : 0 ≤ M ∧ M ≤ 300)
      (hfinite : (colourNumber G listCase : ℝ) ≤
        M * ((hadwigerNumber G : ℝ) + 1) + 10000 * (paperReserveThreshold : ℝ) + 2000) :
      (colourNumber G listCase : ℝ) ≤ uniformCoefficient M * hadwigerNumber G := by
    apply uniform_of_density_and_finite_inputs G listCase M hM hfinite
    · intro t ht S hS hno
      exact hext S (G.induce S) t ht hS.to_subtype hno
    · intro t _ht hlo hhi S hS hno
      exact hmedium S (G.induce S) t hlo (by linarith) hS.to_subtype hno
  constructor
  · intro V _ G
    have hM : 0 ≤ ordinaryLeadingCoefficient ∧ ordinaryLeadingCoefficient ≤ 300 := by
      rw [ordinary_leading_exact]
      norm_num
    have h := assemble V G false ordinaryLeadingCoefficient hM (hordinary V G)
    change (chromaticNumberNat G : ℝ) ≤ _ at h
    have hcoef : uniformCoefficient ordinaryLeadingCoefficient ≤ 200 :=
      ordinary_uniform_coefficient.le.trans (by norm_num)
    have hr : (chromaticNumberNat G : ℝ) ≤ 200 * (hadwigerNumber G : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))
    have hn : chromaticNumberNat G ≤ 200 * hadwigerNumber G := by exact_mod_cast hr
    rw [← coe_chromaticNumberNat G]
    exact_mod_cast hn
  · intro V _ G
    have hM : 0 ≤ listLeadingCoefficient ∧ listLeadingCoefficient ≤ 300 := by
      rw [list_leading_exact]
      norm_num
    have h := assemble V G true listLeadingCoefficient hM (hlist V G)
    change (listChromaticNumber G : ℝ) ≤ _ at h
    have hcoef : uniformCoefficient listLeadingCoefficient ≤ 219 :=
      list_uniform_coefficient.le.trans (by norm_num)
    have hr : (listChromaticNumber G : ℝ) ≤ 219 * (hadwigerNumber G : ℝ) :=
      h.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))
    exact_mod_cast hr

end HadwigerConstant.Colouring
