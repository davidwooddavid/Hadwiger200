import HadwigerConstant.Graph.IncidentEdges
import HadwigerConstant.Graph.MinorTransport

/-!
# Exact spanning edge deletion at the start of weighted extraction

The first step of dist:extraction retains exactly beta*t*n original
edges. This file constructs the actual spanning subgraph by selecting
that many original edges. Its singleton minor model preserves the
excluded-clique-minor hypothesis.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Delete actual edges to obtain any prescribed smaller spanning edge count. -/
theorem exists_spanning_exact_edges (r : ℕ) (hr : r ≤ edgeCount G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ edgeCount H = r := by
  obtain ⟨E, hE, hcard⟩ := Finset.exists_subset_card_eq hr
  let removed : Finset (Sym2 V) := G.edgeFinset \ E
  let H := G.deleteEdges removed
  have hH : H.edgeFinset = E := by
    change (G.deleteEdges (removed : Set (Sym2 V))).edgeFinset = E
    rw [SimpleGraph.edgeFinset_deleteEdges]
    dsimp only [removed]
    ext e
    have hsub : e ∈ E → e ∈ G.edgeFinset := fun h => hE h
    simp only [Finset.mem_sdiff]
    tauto
  have hc := congrArg Finset.card hH
  have hc' : edgeCount H = E.card := by
    rw [edgeCount_eq_nat_card_edgeSet]
    simpa only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] using hc
  exact ⟨H, G.deleteEdges_le _, hc'.trans hcard⟩

/-- Positive real density excludes the paper's null-graph convention. -/
lemma nonempty_of_density_pos (h : 0 < density G) : Nonempty V := by
  apply Fintype.card_pos_iff.mp
  by_contra hn
  have hc : Fintype.card V = 0 := by omega
  simp only [density, hc, Nat.cast_zero, div_zero] at h
  exact (lt_irrefl 0 h)

/-- The exact integer beta*t*n edge count required in dist:extraction. -/
theorem exists_spanning_density_edges (β t : ℕ)
    (hdensity : (β : ℝ) * t ≤ density G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ edgeCount H = β * t * Fintype.card V := by
  by_cases hn : Fintype.card V = 0
  · apply exists_spanning_exact_edges
    simp only [hn, mul_zero, Nat.zero_le]
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have he : (β : ℝ) * t * Fintype.card V ≤ (edgeCount G : ℝ) := (le_div_iff₀ hn0).mp hdensity
  apply exists_spanning_exact_edges
  exact_mod_cast he

end HadwigerConstant.Graph
