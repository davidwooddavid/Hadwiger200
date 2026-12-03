import HadwigerConstant.Knitting.ContractionMass
import HadwigerConstant.Graph.SingleEdgeDeletion

/-!
# The non-root edge deletion and exact incident-mass saturation

Section4 deletes an actual edge between non-roots. The proved common-
neighbour bound restores every potentially new small separator. Thus
second mass survives. The pair remains bad and has one fewer counted
edge at the same order, so the paper's second minimality criterion
forces first mass to fail and gives rho=lambda*nonroots+1 exactly.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The same named rooted graph with one actual edge deleted. -/
def edgeDeletedPair (C : FiniteRootedGraph.{u}) (u v : C.Vertex) : FiniteRootedGraph.{u} :=
  { C with graph := deleteSingleEdge C.graph u v }

/-- The common-neighbour conclusion of the contraction proof prevents
any new rooted separation relevant to second mass after non-root edge deletion. -/
theorem second_mass_nonroot_edge_deletion {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y)
    {u v : C.Vertex} (huv : C.graph.Adj u v) (hu : u ∉ C.roots) (hv : v ∉ C.roots) :
    ∀ T : Separation (deleteSingleEdge C.graph u v), T.Nontrivial → C.roots ⊆ T.left →
      T.order < C.roots.card →
      (rho (deleteSingleEdge C.graph u v) (T.right \ T.left) : ℝ) ≤
        (massCoefficient m a s : ℝ) * (T.right \ T.left).card := by
  have hcommon := (common_neighbours_minimal_counterexample C hC hmin hs P hP hcross huv hv).2.1 hu
  have hrootmass : C.roots.card ≤ massCoefficient m a s :=
    hC.1.trans (by unfold massCoefficient; omega)
  exact second_mass_deleteSingleEdge huv C.roots (massCoefficient m a s : ℝ)
    hC.2.1.2 (hrootmass.trans hcommon)

/-- First mass fails after deleting the non-root edge, because otherwise
it is an actual same-order massed bad pair with strictly fewer incident
non-root edges. No deletion count or separator property is assumed. -/
theorem first_mass_fails_nonroot_edge_deletion {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hminEdges : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → D.order = C.order →
      C.nonrootEdges ≤ D.nonrootEdges)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y)
    {u v : C.Vertex} (huv : C.graph.Adj u v) (hu : u ∉ C.roots) (hv : v ∉ C.roots) :
    (rho (deleteSingleEdge C.graph u v) C.rootsᶜ : ℝ) ≤
      (massCoefficient m a s : ℝ) * C.rootsᶜ.card := by
  let D := edgeDeletedPair C u v
  by_contra hn
  have hfirst : (massCoefficient m a s : ℝ) * D.rootsᶜ.card < (rho D.graph D.rootsᶜ : ℝ) :=
    lt_of_not_ge hn
  have hsecond := second_mass_nonroot_edge_deletion C hC hmin hs P hP hcross huv hu hv
  have hmass : Massed D.graph D.roots (massCoefficient m a s : ℝ) := ⟨hfirst, hsecond⟩
  have hbad : ¬ Good D.graph D.roots a s := by
    intro hgood
    exact hC.2.2 (hgood.mono_edges (deleteSingleEdge_le u v))
  have hD : MassedCounterexample m a s D := ⟨hC.1, hmass, hbad⟩
  have hbound := hminEdges D hD rfl
  have hcount : D.nonrootEdges + 1 = C.nonrootEdges :=
    rho_deleteSingleEdge_add_one huv C.rootsᶜ (Or.inr (Finset.mem_compl.mpr hv))
  omega

/-- The exact saturation identity displayed after the non-root edge
argument in Section4. Its lower bound uses integral strict first mass,
and its upper bound uses the proved deleted-pair first-mass failure. -/
theorem nonroot_incident_saturation {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hminEdges : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → D.order = C.order →
      C.nonrootEdges ≤ D.nonrootEdges)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y)
    {u v : C.Vertex} (huv : C.graph.Adj u v) (hu : u ∉ C.roots) (hv : v ∉ C.roots) :
    rho C.graph C.rootsᶜ = massCoefficient m a s * C.rootsᶜ.card + 1 := by
  have hbefore : massCoefficient m a s * C.rootsᶜ.card < rho C.graph C.rootsᶜ := by
    exact_mod_cast hC.2.1.1
  have hafter : rho (deleteSingleEdge C.graph u v) C.rootsᶜ ≤
      massCoefficient m a s * C.rootsᶜ.card := by
    exact_mod_cast first_mass_fails_nonroot_edge_deletion C hC hmin hminEdges hs P hP hcross huv hu hv
  have hcount := rho_deleteSingleEdge_add_one huv C.rootsᶜ (Or.inr (Finset.mem_compl.mpr hv))
  omega

end HadwigerConstant.Knitting
