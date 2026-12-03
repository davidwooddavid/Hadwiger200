import HadwigerConstant.NorinSteiner.Vendor.Graph.SmallConnected.CrossGraph
import HadwigerConstant.NorinSteiner.ModelBridge
import HadwigerConstant.Deletion.Incidence

/-!
# The exact coefficient-6400 Norin--Postle theorem

The cited proof is supplied by the pinned Norin--Steiner development.
The common model bridge identifies its complete minor predicate exactly.
Applying its crossing-edge theorem to the two bipartition sets also permits
isolated vertices outside those sets, matching this paper's stated convention.
-/

namespace HadwigerConstant.Deletion
open Graph
open scoped BigOperators Classical
universe u

/-- The exact source input pre:np, including isolated vertices outside the
two parts and the real expression (t-2)(|A|+|B|). -/
theorem norinPostle_verified : NorinPostleStatement.{u} := by
  intro V _ _ G t ht hno A B hG
  have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    exact Set.disjoint_left.mp hG.disjoint hvA hvB
  have hno' : ¬ HadwigerLean.HasCliqueMinor G t :=
    fun h => hno (norinSteinerHasCliqueMinor_iff.mp h)
  have hbound := HadwigerLean.cross_edges_le_unbalanced_bound G A B hdisj t ht hno'
  have hneigh (v : V) (hv : v ∈ A) : G.neighborFinset v ∩ B = G.neighborFinset v := by
    apply Finset.inter_eq_left.mpr
    intro w hw
    exact hG.mem_of_mem_adj hv ((G.mem_neighborFinset v w).mp hw)
  have hsum : (∑ v ∈ A, ((G.neighborFinset v ∩ B).card : ℝ)) = (edgeCount G : ℝ) := by
    calc
      _ = ∑ v ∈ A, (G.degree v : ℝ) := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [hneigh v hv, G.card_neighborFinset_eq_degree]
      _ = (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.isBipartiteWith_sum_degrees_eq_card_edges hG
      _ = _ := rfl
  rw [hsum] at hbound
  simpa only [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat, mul_assoc] using hbound

end HadwigerConstant.Deletion
