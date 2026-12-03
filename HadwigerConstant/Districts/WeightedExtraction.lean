import HadwigerConstant.Districts.AccountingConclusion
import HadwigerConstant.Districts.NeighborExtraction
import HadwigerConstant.Graph.ExactEdgeCount

/-!
# The full weighted-contraction extraction

This is manuscript dist:extraction, with the two cited extremal inputs
explicitly quantified. The proof constructs the spanning exact-edge graph,
executes the literal terminating process, proves that an original survives,
and extracts its actual small dense original-neighbour graph.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted
open Graph
open scoped Classical
universe u

/-- The complete proof of8.2. Allowing any positive M and t>=3 records
exactly the parameter inequalities used by the manuscript proof. -/
theorem extraction (hNP : Deletion.NorinPostleStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V)
    (t beta : ℕ) (ht : 3 ≤ t) (hbeta : 0 < beta) (a M : ℝ) (ha : 2 < a) (hM : 0 < M)
    (heta : 0 < (beta : ℝ) * (1 - 2 / a) - a)
    (herror : a * 6400 * Real.sqrt (2 * beta / M) + 2 * a * beta / (M * Real.log t) ≤
      ((beta : ℝ) * (1 - 2 / a) - a) / 2)
    (hempty : 60 * beta / (M * Real.sqrt (Real.log t)) < ((beta : ℝ) * (1 - 2 / a) - a) / 2)
    (hweight : M * Real.log t < a * (a - 1) * t)
    (hno : ¬ HasCliqueMinor G t) (hdensity : (beta : ℝ) * t ≤ density G) :
    ∃ F : Finset V, F.Nonempty ∧ (F.card : ℝ) < M * t * Real.log t ∧
      a * t - 1 < ((G.induce (F : Set V)).minDegree : ℝ) := by
  have ha0 : 0 < a := by linarith
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hb0 : (0 : ℝ) < beta := by exact_mod_cast hbeta
  have hV : Nonempty V := nonempty_of_density_pos ((mul_pos hb0 ht0).trans_le hdensity)
  obtain ⟨G0, hle, hcount⟩ := exists_spanning_density_edges (G := G) beta t hdensity
  have hno0 : ¬ HasCliqueMinor G0 t := fun hm =>
    hno ((MinorModel.ofInjectiveHom
      ({ toFun := id, map_rel' := fun h => hle h } : G0 →g G) Function.injective_id).hasCliqueMinor hm)
  have hcountR : (edgeCount G0 : ℝ) = (beta : ℝ) * t * Fintype.card V := by exact_mod_cast hcount
  let Q := M * t * Real.log t
  obtain ⟨S, htrace, hS⟩ := exists_terminal a (t : ℝ) Q (State.initial G0)
  obtain ⟨C⟩ := Accounting.exists_of_trace ha0.le htrace
  have he : a * (6400 * Real.sqrt (2 * beta / M) + 2 * beta / (M * Real.log t)) ≤
      ((beta : ℝ) * (1 - 2 / a) - a) / 2 := by
    convert herror using 1; ring
  have hO := C.originals_nonempty hNP hWood a beta M ((beta : ℝ) * (1 - 2 / a) - a)
    t ht ha0 hb0.le hM rfl heta he hempty hno0 hV hcountR
  obtain ⟨U, hmax⟩ := LightSet.exists_maximum hS ha0 hO
  have hQ : Q < a * (a - 1) * (t : ℝ) ^ 2 := by
    have hw := mul_lt_mul_of_pos_right hweight ht0
    dsimp only [Q]
    nlinarith
  obtain ⟨F, hF, hcard, hdegree⟩ := U.extracted_neighbor_graph hmax hS (by linarith) ht0 hQ
  refine ⟨F, hF, hcard, hdegree.trans_le ?_⟩
  have hmono : G0.induce (F : Set V) ≤ G.induce (F : Set V) := fun _ _ h => hle h
  exact_mod_cast SimpleGraph.minDegree_le_minDegree hmono

end HadwigerConstant.Districts.Weighted
