import HadwigerConstant.Wollan.ContractionMass
import HadwigerConstant.Wollan.NoIsolated
import HadwigerConstant.Graph.ContractionCounts

/-!
# Wollan's exact real-mass contraction loss and common neighbours

The loss of incident nonroot edges is an integer strictly greater than
the original real mass. The exact root-edge correction is bounded by
the deleted vertex's other root neighbours, giving pre:wollan(a).
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem contraction_loss_gt {u v : V} (huv : G.Adj u v) (X : Finset V) (hv : v ∉ X)
    (mass : ℝ) (hbefore : mass * Xᶜ.card < (rho G Xᶜ : ℝ))
    (hafter : (rho (contractEdge G u v) (X.subtype (fun w => w ≠ v))ᶜ : ℝ) ≤
      mass * (X.subtype (fun w => w ≠ v))ᶜ.card) :
    mass < (1 + (commonNeighbours G u v).card + contractionRootCorrection G X u v : ℕ) := by
  have hcard : ((X.subtype (fun w => w ≠ v))ᶜ.card : ℝ) + 1 = Xᶜ.card := by
    exact_mod_cast contraction_nonroots_card X hv
  have hloss : (rho G Xᶜ : ℝ) =
      (rho (contractEdge G u v) (X.subtype (fun w => w ≠ v))ᶜ : ℝ) +
      1 + (commonNeighbours G u v).card + contractionRootCorrection G X u v := by
    exact_mod_cast rho_contractEdge G huv X hv
  push_cast
  rw [← hcard] at hbefore
  nlinarith

noncomputable def otherRootNeighbours (X : Finset V) (u v : V) : Finset V :=
  (G.neighborFinset v ∩ X).erase u

theorem contraction_correction_le_other_roots (X : Finset V) {u v : V} (hu : u ∈ X) :
    contractionRootCorrection G X u v ≤ (otherRootNeighbours (G := G) X u v).card := by
  rw [contractionRootCorrection, if_pos hu]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨hn, hx⟩ := Finset.mem_inter.mp hw
  obtain ⟨hne, hvw, _⟩ := (mem_newContractionNeighbours G u v w).mp hn
  exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, hx⟩⟩

variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem minimal_contraction_loss (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    {u v : C.Vertex} (huv : C.graph.Adj u v) (hv : v ∉ C.roots) :
    mass < (1 + (commonNeighbours C.graph u v).card + contractionRootCorrection C.graph C.roots u v : ℕ) :=
  contraction_loss_gt huv C.roots hv mass h.1.2.1.1 (first_mass_fails_contraction C h huv hv)

theorem common_neighbours_minimal_counterexample (C : FiniteRootedGraph.{u})
    (h : IsMinimal F mass C) (hmass : 0 ≤ mass)
    {u v : C.Vertex} (huv : C.graph.Adj u v) (hv : v ∉ C.roots) :
    mass < (C.graph.degree v : ℝ) ∧
      (u ∉ C.roots → Nat.floor mass ≤ (commonNeighbours C.graph u v).card) ∧
      (u ∈ C.roots → Nat.floor mass - (otherRootNeighbours (G := C.graph) C.roots u v).card ≤
        (commonNeighbours C.graph u v).card) := by
  have hloss := minimal_contraction_loss C h huv hv
  refine ⟨hloss.trans_le (by exact_mod_cast contraction_loss_le_degree C.graph C.roots huv), ?_, ?_⟩
  · intro hu
    simp only [contractionRootCorrection, if_neg hu, add_zero] at hloss
    have hf : Nat.floor mass < 1 + (commonNeighbours C.graph u v).card := (Nat.floor_lt hmass).mpr hloss
    omega
  · intro hu
    have hc := contraction_correction_le_other_roots (G := C.graph) C.roots hu (v := v)
    have hcR : (contractionRootCorrection C.graph C.roots u v : ℝ) ≤
        (otherRootNeighbours (G := C.graph) C.roots u v).card := by exact_mod_cast hc
    have hbound : mass < (1 + (commonNeighbours C.graph u v).card +
        (otherRootNeighbours (G := C.graph) C.roots u v).card : ℕ) := by
      push_cast at hloss ⊢
      linarith
    have hf := (Nat.floor_lt hmass).mpr hbound
    omega

theorem nonroot_degree_gt (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (hmass : 0 ≤ mass) (v : C.Vertex) (hv : v ∉ C.roots) : mass < (C.graph.degree v : ℝ) := by
  obtain ⟨u, hvu⟩ := h.nonroot_has_neighbour hmass v hv
  exact (common_neighbours_minimal_counterexample C h hmass hvu.symm hv).1

theorem exists_nonroot_edge (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C)
    (hsize : (C.roots.card : ℝ) ≤ mass) :
    ∃ u v, u ∉ C.roots ∧ v ∉ C.roots ∧ C.graph.Adj u v := by
  have hmass : 0 ≤ mass := (Nat.cast_nonneg C.roots.card).trans hsize
  obtain ⟨v, hv⟩ := h.1.nonroots_nonempty
  have hvR := Finset.mem_compl.mp hv
  have hd := nonroot_degree_gt C h hmass v hvR
  have hNot : ¬ C.graph.neighborFinset v ⊆ C.roots := by
    intro hSub
    have hc := Finset.card_le_card hSub
    rw [C.graph.card_neighborFinset_eq_degree] at hc
    have hcr : (C.graph.degree v : ℝ) ≤ C.roots.card := by exact_mod_cast hc
    linarith
  obtain ⟨u, hu, huR⟩ := Finset.not_subset.mp hNot
  exact ⟨v, u, hvR, huR, (C.graph.mem_neighborFinset v u).mp hu⟩

end HadwigerConstant.Wollan
