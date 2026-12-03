import HadwigerConstant.Wollan.CommonNeighbours
import HadwigerConstant.Knitting.EdgeDeletionSaturation

/-!
# The real incident-mass upper bound from nonroot edge deletion

Wollan's common-neighbour bound prevents every new small rooted cut.
Deleting a nonroot edge therefore preserves second mass, and the second
minimum forces first mass to fail. The exact one-edge loss gives the bound.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem first_mass_fails_nonroot_edge_deletion (C : FiniteRootedGraph.{u})
    (h : IsMinimal F mass C) (hsize : (C.roots.card : ℝ) ≤ mass)
    {u v : C.Vertex} (huv : C.graph.Adj u v) (hu : u ∉ C.roots) (hv : v ∉ C.roots) :
    (rho (deleteSingleEdge C.graph u v) C.rootsᶜ : ℝ) ≤ mass*C.rootsᶜ.card := by
  have hmass0 : 0 ≤ mass := (Nat.cast_nonneg _).trans hsize
  have hfloor : C.roots.card ≤ Nat.floor mass := (Nat.le_floor_iff hmass0).mpr hsize
  have hcommon := (common_neighbours_minimal_counterexample C h hmass0 huv hv).2.1 hu
  have hsecond := second_mass_deleteSingleEdge huv C.roots mass h.1.2.1.2 (hfloor.trans hcommon)
  let D := edgeDeletedPair C u v
  by_contra hn
  have hDmass : Massed D.graph D.roots mass := ⟨lt_of_not_ge hn, hsecond⟩
  have hDbad : ¬ TargetGood D.graph D.roots F := by
    intro hgood
    exact h.1.2.2 (hgood.mono_edges (deleteSingleEdge_le u v))
  have hBound := h.2.2 D ⟨h.1.1, hDmass, hDbad⟩ rfl
  have hCount : D.nonrootEdges+1 = C.nonrootEdges :=
    rho_deleteSingleEdge_add_one huv C.rootsᶜ (Or.inr (Finset.mem_compl.mpr hv))
  omega

theorem rho_le_mass_add_one (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (hsize : (C.roots.card : ℝ) ≤ mass) :
    (rho C.graph C.rootsᶜ : ℝ) ≤ mass*C.rootsᶜ.card+1 := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_nonroot_edge C h hsize
  have hAfter := first_mass_fails_nonroot_edge_deletion C h hsize huv hu hv
  have hCount : (rho (deleteSingleEdge C.graph u v) C.rootsᶜ : ℝ)+1 = rho C.graph C.rootsᶜ := by
    exact_mod_cast rho_deleteSingleEdge_add_one huv C.rootsᶜ (Or.inr (Finset.mem_compl.mpr hv))
  linarith

end HadwigerConstant.Wollan
