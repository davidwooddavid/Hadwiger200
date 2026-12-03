import HadwigerConstant.CriticalConnectivity.MinimumCut
import HadwigerConstant.CriticalConnectivity.ShoreDegree
import HadwigerConstant.CriticalConnectivity.LinkedKnitting
import HadwigerConstant.CriticalConnectivity.InducedInclusion
import HadwigerConstant.Knitting.InducedGood

/-! # Every least-cut partition is realised in either shore

The proof constructs the dense linked piece in the strict shore, moves
its actual vertices into the shore subtype, and applies the checked
Menger transport. Every resulting branch remains inside that shore.
-/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph RootedHosts Knitting
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The actual contained goodness used for both class contractions. -/
theorem IsMinimumCut.shore_goodWithin {R : ℕ} (hG : ContractionCritical G R)
    (hR : 1 ≤ R) {S : Separation G} (hS : IsMinimumCut S)
    (hs : 1 ≤ S.order) (hsmall : 27 * S.order < 2 * R) :
    GoodWithin G (S.right : Set V) S.separator S.order S.order := by
  let A := S.right \ S.left
  letI : Nonempty (A : Set V) := hS.1.2.to_subtype
  have hdeg := strict_shore_minDegree hG hR S hS.1.2 hsmall
  obtain ⟨J, hJ, hconn, hlinked⟩ := linked_piece_of_cut_degree (G.induce (A : Set V)) S.order hs hdeg
  letI : Nonempty (J : Set (A : Set V)) := hJ.to_subtype
  have hmin : 2 * S.order ≤ ((G.induce (A : Set V)).induce (J : Set _)).minDegree :=
    SimpleGraph.le_minDegree_of_forall_le_degree _ _ (fun v => Graph.VertexConnected.le_degree _ hconn v)
  have hU := universal_of_linked ((G.induce (A : Set V)).induce (J : Set _)) S.order hs hlinked hmin
  have hAB : (A : Set V) ⊆ (S.right : Set V) := fun _ h => (Finset.mem_sdiff.mp h).1
  have hU' := universal_inclusion (G := G) hAB (J : Set (A : Set V))
    (m := S.order) (a := S.order) (s := S.order) (by
      convert hU using 1)
  have hgood := hS.shore_good hs (inducedInclusion hAB '' (J : Set (A : Set V))) (by
    convert hU' using 1)
  have hRoots : S.separator.subtype (fun v => v ∈ (S.right : Set V)) = shoreRoots S := by
    ext x
    simp only [Finset.mem_subtype, shoreRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  apply goodWithin_of_induced S.separator (fun _ hx => (Finset.mem_inter.mp hx).2) hs
  rw [hRoots]
  exact hgood

end HadwigerConstant.CriticalConnectivity
