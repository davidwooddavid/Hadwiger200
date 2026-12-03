import HadwigerConstant.RootedHosts.CriticalMinor
import HadwigerConstant.Graph.OrdinaryVertexExtension

/-! # The minimum-degree bound for the actual chromatic minimal minor -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ}

lemma MinorMinimalChromatic.le_degree (h : MinorMinimalChromatic G R) (hR : 1 ≤ R) (v : V) :
    R-1 ≤ G.degree v := by
  let H : FiniteMinor G :=
    { Vertex := {x : V // x ≠ v}
      fintype := inferInstance
      decEq := inferInstance
      graph := G.induce {x | x ≠ v}
      model := inducedMinorModel G _ }
  have hLess : H.order < Fintype.card V := by
    have h := contractEdge_order (V := V) v
    change Fintype.card {x : V // x ≠ v} < Fintype.card V
    omega
  have hSmall : H.chromatic < R := h.2 H (Or.inl hLess)
  have hColour : (G.induce {x | x ≠ v}).Colorable (R-1) :=
    chromaticNumberNat_le_iff_colorable.mp (show H.chromatic ≤ R-1 by omega)
  by_contra hn
  have hWhole : G.Colorable (R-1) := colorable_extend_vertex v hColour (Nat.lt_of_not_ge hn)
  have hBound := chromaticNumberNat_le_iff_colorable.mpr hWhole
  rw [h.1] at hBound
  omega

lemma MinorMinimalChromatic.le_minDegree (h : MinorMinimalChromatic G R) (hR : 1 ≤ R) :
    R-1 ≤ G.minDegree := by
  have hNonempty : Nonempty V := by
    by_contra he
    haveI : IsEmpty V := not_nonempty_iff.mp he
    have hz : chromaticNumberNat G = 0 := chromaticNumberNat_zero_iff.mpr inferInstance
    rw [h.1] at hz
    omega
  letI : Nonempty V := hNonempty
  exact G.le_minDegree_of_forall_le_degree (R-1) (fun v => h.le_degree hR v)

assert_no_sorry MinorMinimalChromatic.le_degree
assert_no_sorry MinorMinimalChromatic.le_minDegree
#print axioms MinorMinimalChromatic.le_minDegree
end HadwigerConstant.RootedHosts
