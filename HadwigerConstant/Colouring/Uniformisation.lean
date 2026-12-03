import HadwigerConstant.Graph.Density
import HadwigerConstant.Graph.RealParameters
import HadwigerConstant.Graph.MinorTransport
import HadwigerConstant.Arithmetic.Uniformisation

/-!
# The graph interfaces for the three-range argument

This file connects the graph definitions to the arithmetic proof of paper
Lemma `finite:uniform`. The extremal density theorem, intermediate density
lemma and finite colouring bound remain explicit inputs in this generic
interface. UniformVerified.lean discharges both density inputs and proves
Lemma 12.3. Main.lean then applies the actual finite colouring bounds.
No graph statement is declared as an axiom.
-/

set_option autoImplicit false

namespace HadwigerConstant.Colouring

open Graph
open Arithmetic.EntryMargins Arithmetic.Uniformisation
open scoped Classical

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- The two choices of `ζ` in paper Lemma `finite:uniform`. -/
noncomputable def colourNumber (listCase : Bool) : ℕ :=
  if listCase then listChromaticNumber G else chromaticNumberNat G

lemma colourNumber_le_list (listCase : Bool) :
    colourNumber G listCase ≤ listChromaticNumber G := by
  cases listCase
  · exact chromaticNumberNat_le_listChromaticNumber G
  · exact le_rfl

@[simp] lemma colourNumber_of_isEmpty [IsEmpty V] (listCase : Bool) :
    colourNumber G listCase = 0 := by
  cases listCase
  · exact chromaticNumberNat_zero_iff.mpr inferInstance
  · exact listChromaticNumber_zero_iff.mpr inferInstance

/-- Conditional graph-level assembly following all three ranges in `finite:uniform`.
The density assumptions explicitly require absence of the relevant complete
minor. Induced-subgraph minor transport and the greedy consequences are proved
in this project. UniformVerified.lean supplies both proved density theorems. -/
theorem uniform_of_density_and_finite_inputs (listCase : Bool) (M : ℝ)
    (hM : 0 ≤ M ∧ M ≤ 300)
    (hfinite : (colourNumber G listCase : ℝ) ≤
      M * ((hadwigerNumber G : ℝ) + 1) + 10000 * (paperReserveThreshold : ℝ) + 2000)
    (hsmall : ∀ (t : ℕ), 2 ≤ t → ∀ S : Set V, S.Nonempty →
      ¬ HasCliqueMinor (G.induce S) t →
      density (G.induce S) < (9 : ℝ) / 2 * t * Real.sqrt (Real.log t))
    (hmedium : ∀ (t : ℕ), 2 ≤ t → 11 ≤ Real.log t → Real.log t ≤ 760 →
      ∀ S : Set V, S.Nonempty → ¬ HasCliqueMinor (G.induce S) t →
      density (G.induce S) < 90 * (t : ℝ)) :
    (colourNumber G listCase : ℝ) ≤ uniformCoefficient M * hadwigerNumber G := by
  cases isEmpty_or_nonempty V with
  | inl h =>
      letI := h
      simp
  | inr h =>
      letI := h
      have hh : (1 : ℝ) ≤ hadwigerNumber G := by
        exact_mod_cast one_le_hadwigerNumber G
      let t : ℕ := hadwigerNumber G + 1
      have ht : 2 ≤ t := by
        have h := one_le_hadwigerNumber G
        omega
      have hno : ¬ HasCliqueMinor G t := noCliqueMinor_succ_hadwigerNumber G
      have hcast : (t : ℝ) = (hadwigerNumber G : ℝ) + 1 := by simp [t]
      apply uniform_of_three_range_inputs hh hM hfinite
      · intro _hlog
        have hsub : ∀ S : Set V, S.Nonempty →
            density (G.induce S) < (9 : ℝ) / 2 * t * Real.sqrt (Real.log t) := by
          intro S hS
          exact hsmall t ht S hS (noCliqueMinor_induce G S hno)
        have hr : 0 ≤ (9 : ℝ) / 2 * t * Real.sqrt (Real.log t) := by positivity
        have hbound := listChromaticNumber_le_of_induced_density_bound G hr hsub
        have hcolour : (colourNumber G listCase : ℝ) ≤ listChromaticNumber G :=
          Nat.cast_le.mpr (colourNumber_le_list G listCase)
        rw [hcast] at hbound
        linarith
      · intro hloglo hloghi
        have hsub : ∀ S : Set V, S.Nonempty →
            density (G.induce S) < ((180 * t : ℕ) : ℝ) / 2 := by
          intro S hS
          have hd := hmedium t ht (by simpa [hcast] using hloglo)
            (by simpa [hcast] using hloghi) S hS (noCliqueMinor_induce G S hno)
          push_cast
          linarith
        have hk : 0 < 180 * t := by omega
        have hbound := listChromaticNumber_le_of_induced_density_lt_half G (180 * t) hk hsub
        have hcolour := (colourNumber_le_list G listCase).trans hbound
        have hreal : (colourNumber G listCase : ℝ) ≤ ((180 * t : ℕ) : ℝ) :=
          Nat.cast_le.mpr hcolour
        simpa [hcast] using hreal

end HadwigerConstant.Colouring
