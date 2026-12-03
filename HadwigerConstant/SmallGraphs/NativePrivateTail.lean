import HadwigerConstant.SmallGraphs.NativeAllocationLaw
import HadwigerConstant.SmallGraphs.PrivateConditionalTail

/-! # Private-set fractional failure under the native conditional law -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def nativePrivateSet {q : ℕ} (H : Finset V) (i : Fin q) (fixed : Finset V)
    (a : ({j : Fin q // j ≠ i} → Finset V) × Seeds V q) : Finset V :=
  privateSet H (reconstructedCopies i fixed a.1) a.2 i

def nativePrivateFractional (G : SimpleGraph V) {q : ℕ} (H : Finset V) (i : Fin q) (fixed : Finset V)
    (a : ({j : Fin q // j ≠ i} → Finset V) × Seeds V q) : ℝ :=
  fractionalChromaticNumber (G.induce ((nativePrivateSet H i fixed a : Finset V) : Set V))

/-- The retained optimum is feasible on every native private set,
pointwise on the full conditional sample space. -/
theorem nativeAllocationWeight_le_privateFractional (G : SimpleGraph V) {q : ℕ}
    (H : Finset V) (i : Fin q) (fixed : Finset V)
    (a : ({j : Fin q // j ≠ i} → Finset V) × Seeds V q) :
    nativeAllocationWeight i fixed (privateCopyWeight G H fixed) a ≤ nativePrivateFractional G H i fixed a := by
  have hfixed : reconstructedCopies i fixed a.1 i = fixed := by
    simp [reconstructedCopies, splitCoordinateEquiv]
  have h := allocationWeight_le_private_fractionalChromaticNumber G H (reconstructedCopies i fixed a.1) a.2 i
  rw [hfixed] at h
  unfold nativeAllocationWeight nativePrivateFractional nativePrivateSet
  convert h using 1

/-- A failed private fractional target is a failed retained-weight target
under the same actual native conditional probability law. -/
theorem native_private_failure_le_weight_failure (G : SimpleGraph V) (P : PMF (Finset V)) {q : ℕ}
    (H : Finset V) (i : Fin q) (fixed : Finset V) (b : ℝ) :
    ((nativeConditionalLaw P i).toOuterMeasure {a | nativePrivateFractional G H i fixed a ≤ b}).toReal ≤
      ((nativeConditionalLaw P i).toOuterMeasure
        {a | nativeAllocationWeight i fixed (privateCopyWeight G H fixed) a ≤ b}).toReal := by
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono
  intro a
  by_cases ha : nativePrivateFractional G H i fixed a ≤ b
  · have hweight := (nativeAllocationWeight_le_privateFractional G H i fixed a).trans ha
    simp only [Set.mem_setOf_eq, ha, hweight, if_true]
    exact le_rfl
  · simp only [Set.mem_setOf_eq, ha, if_false]
    positivity

end
end HadwigerConstant.SmallGraphs
