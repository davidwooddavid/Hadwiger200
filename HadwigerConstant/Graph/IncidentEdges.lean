import HadwigerConstant.Graph.Density
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Incident-edge counts for massed pairs

The count `ρ_G(Y)` in Sections3--4 counts each edge with an end in Y once.
It is the union of mathlib incidence finsets. The partial degree-sum
identity keeps crossing edges explicit, as needed by the strict first
mass inequality at the end of the knitting proof.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The actual edges with at least one end in Y, in the paper's rho convention. -/
noncomputable def incidentEdges (Y : Finset V) : Finset (Sym2 V) :=
  Y.biUnion (fun v => G.incidenceFinset v)

/-- The paper's incident-edge count, counting internal edges only once. -/
noncomputable def rho (Y : Finset V) : ℕ := (incidentEdges G Y).card

/-- Edges internal to a given vertex set. -/
noncomputable def insideEdges (Y : Finset V) : Finset (Sym2 V) := G.edgeFinset ∩ Y.sym2

@[simp] lemma mem_incidentEdges_pair (Y : Finset V) (a b : V) :
    s(a, b) ∈ incidentEdges G Y ↔ G.Adj a b ∧ (a ∈ Y ∨ b ∈ Y) := by
  simp only [incidentEdges, Finset.mem_biUnion, G.mem_incidenceFinset,
    G.mk'_mem_incidenceSet_iff]
  aesop

@[simp] lemma mem_insideEdges_pair (Y : Finset V) (a b : V) :
    s(a, b) ∈ insideEdges G Y ↔ G.Adj a b ∧ a ∈ Y ∧ b ∈ Y := by
  simp [insideEdges]

lemma incidentEdges_eq_sdiff (Y : Finset V) :
    incidentEdges G Y = G.edgeFinset \ insideEdges G Yᶜ := by
  ext ⟨⟨a, b⟩⟩
  simp only [mem_incidentEdges_pair, Finset.mem_sdiff, mem_insideEdges_pair,
    Finset.mem_compl, G.mem_edgeFinset]
  tauto

lemma insideEdges_subset (Y : Finset V) : insideEdges G Y ⊆ G.edgeFinset :=
  Finset.inter_subset_left

/-- Edge counts are independent of finite-enumeration instances. -/
lemma edgeCount_eq_nat_card_edgeSet {W : Type*} [Fintype W] (H : SimpleGraph W) :
    edgeCount H = Nat.card H.edgeSet := by
  classical
  simp [edgeCount, SimpleGraph.edgeFinset, Nat.card_eq_fintype_card]

/-- The induced graph count equals the internal-edge count in the ambient vertex type. -/
lemma insideEdges_card (Y : Finset V) : (insideEdges G Y).card = edgeCount (G.induce (Y : Set V)) := by
  have h := congrArg Finset.card (G.map_edgeFinset_induce (s := (Y : Set V)))
  have hn : (insideEdges G Y).card = Nat.card (G.induce (Y : Set V)).edgeSet := by
    simpa only [Finset.card_map, insideEdges, SimpleGraph.edgeFinset,
      Set.toFinset_card, ← Nat.card_eq_fintype_card, Finset.toFinset_coe] using h.symm
  rw [edgeCount_eq_nat_card_edgeSet]
  exact hn

/-- Incident and complementary internal edges partition the graph's edge set. -/
lemma rho_add_induced_compl (Y : Finset V) :
    rho G Y + edgeCount (G.induce ((Yᶜ : Finset V) : Set V)) = edgeCount G := by
  rw [rho, incidentEdges_eq_sdiff, ← insideEdges_card G Yᶜ]
  exact Finset.card_sdiff_add_card_eq_card (insideEdges_subset G Yᶜ)

@[simp] lemma rho_empty : rho G ∅ = 0 := by simp [rho, incidentEdges]

@[simp] lemma rho_singleton (v : V) : rho G {v} = G.degree v := by
  simp [rho, incidentEdges]

lemma rho_mono {Y Z : Finset V} (hYZ : Y ⊆ Z) : rho G Y ≤ rho G Z := by
  apply Finset.card_le_card
  exact Finset.biUnion_subset_biUnion_of_subset_left (fun v => G.incidenceFinset v) hYZ

/-- The boundary graph in the partial handshaking identity. -/
noncomputable def cutGraph (Y : Finset V) : SimpleGraph V :=
  G.between (Y : Set V) ((Yᶜ : Finset V) : Set V)

/-- Exactly the graph whose edges are counted by rho. -/
noncomputable def incidentGraph (Y : Finset V) : SimpleGraph V :=
  G.deleteEdges (insideEdges G Yᶜ)

lemma edgeFinset_incidentGraph (Y : Finset V) :
    (incidentGraph G Y).edgeFinset = incidentEdges G Y := by
  rw [incidentGraph, G.edgeFinset_deleteEdges, incidentEdges_eq_sdiff]

lemma degree_incidentGraph_of_mem (Y : Finset V) {v : V} (hv : v ∈ Y) :
    (incidentGraph G Y).degree v = G.degree v := by
  rw [← (incidentGraph G Y).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [incidentGraph, hv]

lemma degree_incidentGraph_of_not_mem (Y : Finset V) {v : V} (hv : v ∉ Y) :
    (incidentGraph G Y).degree v = (cutGraph G Y).degree v := by
  rw [← (incidentGraph G Y).card_neighborFinset_eq_degree,
    ← (cutGraph G Y).card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [incidentGraph, cutGraph, SimpleGraph.between_adj, hv]
  tauto

/-- The exact partial handshaking identity used in the massed-pair argument. -/
theorem twice_rho_eq_degree_sum_add_cut (Y : Finset V) :
    2 * rho G Y = (∑ v ∈ Y, G.degree v) + edgeCount (cutGraph G Y) := by
  have hdegrees := (incidentGraph G Y).sum_degrees_eq_twice_card_edges
  rw [edgeFinset_incidentGraph] at hdegrees
  change (∑ v, (incidentGraph G Y).degree v) = 2 * rho G Y at hdegrees
  have hsplit : (∑ v, (incidentGraph G Y).degree v) =
      (∑ v ∈ Y, G.degree v) + (∑ v ∈ Yᶜ, (cutGraph G Y).degree v) := by
    rw [← Finset.sum_add_sum_compl Y]
    congr 1
    · apply Finset.sum_congr rfl
      intro v hv
      exact degree_incidentGraph_of_mem G Y hv
    · apply Finset.sum_congr rfl
      intro v hv
      exact degree_incidentGraph_of_not_mem G Y (Finset.mem_compl.mp hv)
  have hcut : (∑ v ∈ Yᶜ, (cutGraph G Y).degree v) = edgeCount (cutGraph G Y) := by
    have hdisj : Disjoint (Y : Set V) ((Yᶜ : Finset V) : Set V) := by
      apply Set.disjoint_left.mpr
      intro v hv hvc
      exact (Finset.mem_compl.mp hvc) hv
    exact SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges'
      (G.between_isBipartiteWith hdisj)
  rw [hsplit, hcut] at hdegrees
  exact hdegrees.symm

/-- A nonempty proper vertex set in a connected graph has a crossing edge. -/
theorem exists_edge_across (hG : G.Connected) (Y : Finset V)
    (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty) :
    ∃ a ∈ Y, ∃ b ∈ Yᶜ, G.Adj a b := by
  by_contra hnone
  have hstep : ∀ a ∈ Y, ∀ b, G.Adj a b → b ∈ Y := by
    intro a ha b hab
    by_contra hb
    exact hnone ⟨a, ha, b, Finset.mem_compl.mpr hb, hab⟩
  have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ Y → b ∈ Y := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hab p ih => intro ha; exact ih (hstep _ ha _ hab)
  obtain ⟨a, ha⟩ := hY
  obtain ⟨b, hb⟩ := hYc
  obtain ⟨p⟩ := hG.preconnected a b
  exact (Finset.mem_compl.mp hb) (hwalk p ha)

/-- The crossing term in the partial handshaking formula is strictly positive. -/
lemma cutGraph_edgeCount_pos (hG : G.Connected) (Y : Finset V)
    (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty) : 0 < edgeCount (cutGraph G Y) := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_edge_across G hG Y hY hYc
  apply Finset.card_pos.mpr
  exact ⟨s(a, b), by simp [cutGraph, SimpleGraph.between_adj, hab, ha, Finset.mem_compl.mp hb]⟩

/-- The strict first mass inequality at the end of the knitting proof.
The crossing term, rather than a rounded average-degree argument, supplies strictness. -/
theorem rho_gt_of_degree_bound (hG : G.Connected) (Y : Finset V)
    (hY : Y.Nonempty) (hYc : Yᶜ.Nonempty) (mass : ℝ)
    (hdegree : ∀ v ∈ Y, 2 * mass ≤ (G.degree v : ℝ)) :
    mass * Y.card < (rho G Y : ℝ) := by
  have hsum : 2 * mass * Y.card ≤ ∑ v ∈ Y, (G.degree v : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using
      Finset.sum_le_sum (fun v (hv : v ∈ Y) => hdegree v hv)
  have hcount : (2 : ℝ) * rho G Y =
      (∑ v ∈ Y, (G.degree v : ℝ)) + edgeCount (cutGraph G Y) := by
    exact_mod_cast twice_rho_eq_degree_sum_add_cut G Y
  have hcut : (0 : ℝ) < edgeCount (cutGraph G Y) :=
    Nat.cast_pos.mpr (cutGraph_edgeCount_pos G hG Y hY hYc)
  linarith

end HadwigerConstant.Graph
