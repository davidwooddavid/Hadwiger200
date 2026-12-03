import HadwigerConstant.Separation.Result

/-! # Exact manuscript form of the two entry maxima -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {kind : ColouringKind}
variable {t a : ℕ} {E τ : Bool → ℝ}

/-- Taking the maximum over both types is exactly the pointwise entry
condition. No extra reserve is required by the staged implementation. -/
theorem entryCondition_iff_max : EntryCondition G kind t a E τ ↔
    Arithmetic.Assembly.historyCoefficient * t +
      max (max (E false + a + (52001 / 1000 : ℝ) * t) (τ false))
        (max (E true + a + (52001 / 1000 : ℝ) * t) (τ true)) ≤ (kind.value G : ℝ) := by
  rw [add_max, add_max, add_max, max_le_iff, max_le_iff, max_le_iff]
  constructor
  · intro h
    constructor
    · exact ⟨by have hi := (h false).1; linarith, (h false).2⟩
    · exact ⟨by have hi := (h true).1; linarith, (h true).2⟩
  · rintro ⟨⟨h₀, hτ₀⟩, ⟨h₁, hτ₁⟩⟩ i
    cases i with
    | false => exact ⟨by linarith, hτ₀⟩
    | true => exact ⟨by linarith, hτ₁⟩

/-- With a=t, the district-and-tip reserve is exactly53.001t. -/
theorem asymmetric_entryCondition_iff_max : EntryCondition G kind t t E τ ↔
    Arithmetic.Assembly.historyCoefficient * t +
      max (max (E false + (53001 / 1000 : ℝ) * t) (τ false))
        (max (E true + (53001 / 1000 : ℝ) * t) (τ true)) ≤ (kind.value G : ℝ) := by
  rw [entryCondition_iff_max]
  have h₀ : E false + (t : ℝ) + (52001 / 1000 : ℝ) * t = E false + (53001 / 1000 : ℝ) * t := by ring
  have h₁ : E true + (t : ℝ) + (52001 / 1000 : ℝ) * t = E true + (53001 / 1000 : ℝ) * t := by ring
  rw [h₀, h₁]

assert_no_sorry entryCondition_iff_max
assert_no_sorry asymmetric_entryCondition_iff_max
#print axioms entryCondition_iff_max
end HadwigerConstant.Separation
