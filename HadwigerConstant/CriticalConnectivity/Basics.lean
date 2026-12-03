import HadwigerConstant.RootedHosts.CriticalDegree
import HadwigerConstant.Graph.MinorSize

/-! # Actual proper-minor consequences of contraction-criticality

These are the initial reductions in Kawarabayashi's2007 connectivity
proof. All minors below are represented by their actual branch models.
-/
set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {R : ℕ}

lemma FiniteMinor.not_iso_of_order_lt (H : FiniteMinor G)
    (horder : H.order < Fintype.card V) : ¬ Nonempty (H.graph ≃g G) := by
  rintro ⟨e⟩
  have hc := Fintype.card_congr e.toEquiv
  change Fintype.card H.Vertex < Fintype.card V at horder
  omega

lemma ContractionCritical.colourable_of_order_lt (h : ContractionCritical G R)
    (H : FiniteMinor G) (horder : H.order < Fintype.card V) : H.graph.Colorable (R-1) :=
  h.2 H (H.not_iso_of_order_lt horder)

lemma ContractionCritical.minimal (h : ContractionCritical G R) (hR : 1 ≤ R) :
    MinorMinimalChromatic G R := by
  refine ⟨h.1, fun H hSmall => ?_⟩
  have hNoIso : ¬ Nonempty (H.graph ≃g G) := by
    rintro ⟨e⟩
    have hc := Fintype.card_congr e.toEquiv
    have he := edgeCount_iso e
    rcases hSmall with ho | ⟨_, hs⟩
    · change Fintype.card H.Vertex < Fintype.card V at ho
      omega
    · change edgeCount H.graph < edgeCount G at hs
      omega
  have hh := chromaticNumberNat_le_iff_colorable.mpr (h.2 H hNoIso)
  change H.chromatic ≤ R-1 at hh
  omega

lemma ContractionCritical.le_degree [DecidableEq V] (h : ContractionCritical G R)
    (hR : 1 ≤ R) (v : V) : R-1 ≤ G.degree v :=
  (h.minimal hR).le_degree hR v

lemma ContractionCritical.chromatic_le_order (h : ContractionCritical G R) :
    R ≤ Fintype.card V := by
  rw [← h.1]
  exact chromaticNumberNat_le_iff_colorable.mpr G.colorable_of_fintype

end HadwigerConstant.RootedHosts
