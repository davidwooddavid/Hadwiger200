import HadwigerConstant.Wollan.RootNeighbours
import HadwigerConstant.Wollan.EdgeDeletionMass

/-!
# The actual low-degree nonroot in pre:wollan(b)

Each root contributes at least two crossing edges. Combining their
degree sum with the exact real incident-mass upper bound rules out all
nonroots having degree greater than twice the mass. The source's
explicit hypothesis of at least three roots is retained.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical BigOperators
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem cut_degree_root (X : Finset V) {x : V} (hx : x ∈ X) :
    (cutGraph G Xᶜ).degree x = (G.neighborFinset x \ X).card := by
  rw [← (cutGraph G Xᶜ).card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [cutGraph, SimpleGraph.between_adj, hx]

theorem cut_sum_root_degrees (X : Finset V) :
    (∑ x ∈ X, (cutGraph G Xᶜ).degree x) = edgeCount (cutGraph G Xᶜ) := by
  have hDis : Disjoint ((Xᶜ : Finset V) : Set V) (((Xᶜ : Finset V)ᶜ : Finset V) : Set V) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact (Finset.mem_compl.mp hx') hx
  have hs := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges'
    (G.between_isBipartiteWith hDis)
  simpa only [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
    compl_compl, cutGraph, edgeCount, SimpleGraph.edgeFinset_card] using hs

variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem exists_low_degree_nonroot (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (hsize : (C.roots.card : ℝ) ≤ mass) (hroots : 3 ≤ C.roots.card) :
    ∃ v, v ∉ C.roots ∧ (C.graph.degree v : ℝ) ≤ 2*mass := by
  have hRho := rho_le_mass_add_one C h hsize
  have hRoot : ∀ x ∈ C.roots, 2 ≤ (cutGraph C.graph C.rootsᶜ).degree x := by
    intro x hx
    rw [cut_degree_root C.roots hx]
    exact root_nonroot_neighbours_two C h hsize x hx
  have hCut : 2*C.roots.card ≤ edgeCount (cutGraph C.graph C.rootsᶜ) := by
    have hs := Finset.sum_le_sum (fun x (hx : x ∈ C.roots) => hRoot x hx)
    rw [cut_sum_root_degrees C.roots] at hs
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs
  by_contra! hn
  have hSum : 2*mass*C.rootsᶜ.card ≤ ∑ v ∈ C.rootsᶜ, (C.graph.degree v : ℝ) := by
    have hs := Finset.sum_le_sum (fun v (hv : v ∈ C.rootsᶜ) =>
      (hn v (Finset.mem_compl.mp hv)).le)
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using hs
  have hIdentity : 2*(rho C.graph C.rootsᶜ : ℝ) =
      (∑ v ∈ C.rootsᶜ, (C.graph.degree v : ℝ)) + edgeCount (cutGraph C.graph C.rootsᶜ) := by
    exact_mod_cast twice_rho_eq_degree_sum_add_cut C.graph C.rootsᶜ
  have hCutR : (6 : ℝ) ≤ edgeCount (cutGraph C.graph C.rootsᶜ) := by
    exact_mod_cast (show 6 ≤ edgeCount (cutGraph C.graph C.rootsᶜ) by omega)
  linarith

end HadwigerConstant.Wollan
