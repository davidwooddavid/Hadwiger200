import HadwigerConstant.CriticalConnectivity.Basics
import HadwigerConstant.Graph.ColouringGluing
import HadwigerConstant.Graph.SeparationInduce
import HadwigerConstant.Graph.SeparationExistence

/-! # The disconnected case of contraction-critical connectivity

Proper induced shores are coloured by minor minimality. Their actual
colourings glue across an empty separator, which rules out cut order zero.
-/
set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {R : ℕ}

lemma ContractionCritical.colourable_shore (h : ContractionCritical G R)
    (S : Separation G) (hS : S.Nontrivial) :
    (G.induce (S.right : Set V)).Colorable (R-1) := by
  let H : FiniteMinor G :=
    { Vertex := (S.right : Set V)
      fintype := inferInstance
      decEq := inferInstance
      graph := G.induce (S.right : Set V)
      model := inducedMinorModel G _ }
  apply h.colourable_of_order_lt H
  have hcard : Fintype.card (S.right : Set V) = S.right.card := by
    apply Fintype.card_of_finset' S.right
    intro x
    rfl
  change Fintype.card (S.right : Set V) < Fintype.card V
  rw [hcard]
  exact S.right_card_lt hS

lemma ContractionCritical.no_zero_separation (h : ContractionCritical G R) (hR : 1 ≤ R)
    (S : Separation G) (hS : S.Nontrivial) : 1 ≤ S.order := by
  by_contra hn
  have hz : S.order = 0 := by omega
  obtain ⟨cL⟩ := h.colourable_shore S.flip ⟨hS.2, hS.1⟩
  obtain ⟨cR⟩ := h.colourable_shore S hS
  have hwhole : G.Colorable (R-1) := by
    apply S.colourable_of_agreeing cL cR
    intro x hxL hxR
    have hpos : 0 < S.order := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxL, hxR⟩⟩
    omega
  have hbound := chromaticNumberNat_le_iff_colorable.mpr hwhole
  rw [h.1] at hbound
  omega

/-- Contraction-critical graphs of chromatic number at least two are
connected. The strict graph-order convention is also supplied. -/
theorem ContractionCritical.vertexConnected_one (h : ContractionCritical G R) (hR : 2 ≤ R) :
    VertexConnected G 1 := by
  by_contra hn
  have hcard : 1 < Fintype.card V := lt_of_lt_of_le (by omega) h.chromatic_le_order
  obtain ⟨S, hS, horder⟩ := exists_separation_of_not_vertexConnected 1 hcard hn
  have hh := h.no_zero_separation (by omega) S hS
  omega

end HadwigerConstant.RootedHosts
