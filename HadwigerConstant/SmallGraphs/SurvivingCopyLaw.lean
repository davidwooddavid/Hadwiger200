import HadwigerConstant.SmallGraphs.AllocationConditioning

/-!
# The native joint law of the independent surviving copies

The original independent-set samples produce exactly the product law of
independent copies of `W`, as asserted in paper `sg:concentration`.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The actual distribution of one surviving set in `sg:concentration`. -/
def survivingCopyLaw (p : PMF (Finset V)) {N : ℕ} (E : Fin N → Finset V) : PMF (Finset V) :=
  (copyLaw p N).map (copySurviving E)

/-- All surviving copies as actual vertex sets in `sg:concentration`. -/
def survivingCopies {p : PMF (Finset V)} {m N : ℕ} (E : Fin N → Finset V)
    (a : Samples p m N) : Fin m → Finset V := copiedSurvivors E (sampledSets a)

/-- The full joint distribution of the surviving sets is precisely that of
independent copies of the single surviving set, including zero copies. -/
theorem sampleLaw_map_survivingCopies (p : PMF (Finset V)) (m : ℕ) {N : ℕ}
    (E : Fin N → Finset V) :
    (sampleLaw p m N).map (survivingCopies E) =
      productPMF (fun _ : Fin m => survivingCopyLaw p E) := by
  have hf : survivingCopies (p := p) (m := m) E =
      (fun a i => copySurviving E (a i)) ∘ Equiv.curry (Fin m) (Fin N) p.support := by
    rfl
  rw [hf, ← PMF.map_comp, sampleLaw_grouped]
  exact productPMF_map_coordinates (fun _ : Fin m => copyLaw p N)
    (fun _ => copySurviving E)

end

end HadwigerConstant.SmallGraphs
