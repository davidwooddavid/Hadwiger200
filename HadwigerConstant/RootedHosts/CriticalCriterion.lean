import HadwigerConstant.RootedHosts.CriticalMinor
import HadwigerConstant.Graph.MinorSize

/-! # Order/edge minimality implies the exact contraction-critical hypothesis -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {R : ℕ}

lemma MinorMinimalChromatic.contractionCritical (h : MinorMinimalChromatic G R) :
    ContractionCritical G R := by
  refine ⟨h.1, ?_⟩
  intro H hNoIso
  have hSmall := h.2 H (H.model.proper_size_decrease hNoIso)
  exact chromaticNumberNat_le_iff_colorable.mp (show H.chromatic ≤ R-1 by omega)

assert_no_sorry MinorMinimalChromatic.contractionCritical
#print axioms MinorMinimalChromatic.contractionCritical
end HadwigerConstant.RootedHosts
