import HadwigerConstant.Districts.MaderConnectivity

/-!
# Full Mader extraction, manuscript Lemma dist:mader

The same actual minimum-order induced subgraph has all three required
properties: (k+1)-connectivity, minimum degree strictly above the original
density, and density strictly above the exact square-root function psi.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Mader

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The minimum-order proof also applies to any specified lower density
threshold mu. The full manuscript statement is the equality special case below. -/
theorem extraction_at_density (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) (μ : ℝ)
    (hμ : (2 : ℝ) * k ≤ μ) (hdense : μ ≤ density G) :
    ∃ S : Finset V, S.Nonempty ∧ VertexConnected (G.induce (S : Set V)) (k + 1) ∧
      μ < ((G.induce (S : Set V)).minDegree : ℝ) ∧
      psi μ k < density (G.induce (S : Set V)) := by
  obtain ⟨S, hS, hmin⟩ := exists_minimum_candidate μ k
    ⟨Finset.univ, initial_candidate k hk μ hμ hdense⟩
  have hSn : S.Nonempty := Finset.card_pos.mp (by have h := hS.1; omega)
  letI : Nonempty (S : Set V) := hSn.to_subtype
  have hconn := minimum_candidate_connected hk hμ S hS hmin
  have hdegree := minimum_candidate_degree hk hμ S hS hmin
  obtain ⟨v, hv⟩ := (G.induce (S : Set V)).exists_minimal_degree_vertex
  refine ⟨S, hSn, hconn, ?_, minimum_candidate_density hk hμ S hS⟩
  rw [hv]
  exact hdegree v

/-- The exact statement of manuscript Lemma 8.1 (dist:mader). -/
theorem extraction (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hμ : (2 : ℝ) * k ≤ density G) :
    ∃ S : Finset V, S.Nonempty ∧ VertexConnected (G.induce (S : Set V)) (k + 1) ∧
      density G < ((G.induce (S : Set V)).minDegree : ℝ) ∧
      psi (density G) k < density (G.induce (S : Set V)) :=
  extraction_at_density G k hk (density G) hμ le_rfl

end HadwigerConstant.Districts.Mader
