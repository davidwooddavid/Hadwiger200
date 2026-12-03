import HadwigerConstant.CriticalConnectivity.ShoreKnitting
import HadwigerConstant.CriticalConnectivity.ShoreColouring

/-! # Kawarabayashi's exact two-over-twenty-seven connectivity theorem

The proof follows the primary source's minimum-cut, linked-piece,
independent cut-class contraction and colouring-gluing argument.
Every minor, branch, vertex label and palette permutation is constructed.
-/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph RootedHosts Knitting
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma IsMinimumCut.flip {S : Separation G} (hS : IsMinimumCut S) : IsMinimumCut S.flip := by
  refine ⟨⟨hS.1.2, hS.1.1⟩, fun T hT => ?_⟩
  rw [Separation.order_flip]
  exact hS.2 T hT

/-- The exact primary Theorem3, including the complete graphs and all
integer chromatic numbers at least two. The critical-degree bound R-1
is sufficient because the density extraction keeps its integer margin. -/
theorem contraction_critical_connectivity {R : ℕ} (hR : 2 ≤ R)
    (hG : ContractionCritical G R) : VertexConnected G ((2*R+26)/27) := by
  by_contra hnot
  have horder : (2*R+26)/27 < Fintype.card V := by
    have hh := hG.chromatic_le_order
    omega
  obtain ⟨S, hS, hsmall⟩ := exists_minimum_cut horder hnot
  have hs : 1 ≤ S.order := hG.no_zero_separation (by omega) S hS.1
  have hnum := cut_order_bound R S.order hsmall
  let n := chromaticNumberNat (G.induce (S.separator : Set V))
  obtain ⟨c⟩ : (G.induce (S.separator : Set V)).Colorable n :=
    colorable_chromaticNumberNat _
  have hc : Function.Surjective c := optimal_colouring_surjective c
  have htouch := optimal_colourParts_touch S.separator c
  have hright := hS.shore_goodWithin hG (by omega) hs hnum
  obtain ⟨BRight⟩ := hright.realises_family hs (colourPart S.separator c)
    (colourPart_nonempty S.separator c hc) (colourPart_disjoint S.separator c)
    (colourPart_subset S.separator c) (colourParts_admissible S.separator c hc)
  obtain ⟨L⟩ := exists_shore_colouring hG S hS.1 c hc htouch BRight
  let cFlip := flipColouring S c
  have hcFlip : Function.Surjective cFlip := flipColouring_surjective S c hc
  have htouchFlip : ∀ i j, i ≠ j → AdjacentSets G
      (colourPart S.flip.separator cFlip i : Set V) (colourPart S.flip.separator cFlip j : Set V) := by
    simpa only [cFlip, colourPart_flip] using htouch
  have hsFlip : 1 ≤ S.flip.order := by simpa only [Separation.order_flip] using hs
  have hnumFlip : 27 * S.flip.order < 2 * R := by
    simpa only [Separation.order_flip] using hnum
  have hleft := hS.flip.shore_goodWithin hG (by omega) hsFlip hnumFlip
  obtain ⟨BLeft⟩ := hleft.realises_family hsFlip (colourPart S.flip.separator cFlip)
    (colourPart_nonempty S.flip.separator cFlip hcFlip) (colourPart_disjoint S.flip.separator cFlip)
    (colourPart_subset S.flip.separator cFlip) (colourParts_admissible S.flip.separator cFlip hcFlip)
  obtain ⟨Q⟩ := exists_shore_colouring hG S.flip hS.flip.1 cFlip hcFlip htouchFlip BLeft
  have hwhole := colourable_of_shore_colourings S c L Q
  have hχ := chromaticNumberNat_le_iff_colorable.mpr hwhole
  rw [hG.1] at hχ
  omega

/-- The precise external input pre:critical in the rooted-host API is
fully discharged. No contraction-critical graph theorem is assumed. -/
theorem criticalConnectivityStatement : RootedHosts.CriticalConnectivityStatement.{u} := by
  intro W _ _ Q R hR hQ
  exact contraction_critical_connectivity hR hQ

end HadwigerConstant.CriticalConnectivity
