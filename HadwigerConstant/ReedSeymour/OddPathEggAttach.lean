import HadwigerConstant.ReedSeymour.Eggs
import HadwigerConstant.ReedSeymour.OddPathEggParity

/-!
# Absorbing a connected set through a stable half

This is the weighted yolk calculation in Reed--Seymour Claim(1), with
the actual disjoint union and its connecting edge retained explicitly.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem egg_attach_stable_half (w : V → ℝ) {A T Z : Finset V}
    (hA : IsEgg G w A) (hT : (G.induce (T : Set V)).Connected)
    (hAT : Disjoint A T) (hZ : Z ⊆ T) (hStable : G.IsIndepSet (Z : Set V))
    (hHalf : vertexWeight w T ≤ 2 * vertexWeight w Z)
    (hNoEdge : ∀ x ∈ A, ∀ y ∈ Z, ¬ G.Adj x y)
    (hEdge : ∃ a ∈ A, ∃ t ∈ T, G.Adj a t) : IsEgg G w (A ∪ T) := by
  obtain ⟨a, ha, t, ht, hat⟩ := hEdge
  have hYDisj : Disjoint hA.yolk Z := hAT.mono hA.yolk_subset hZ
  have hYStable : G.IsIndepSet ((hA.yolk ∪ Z : Finset V) : Set V) := by
    intro x hx y hy hxy hAdj
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hA.yolk_independent hx hy hxy hAdj
    · exact hNoEdge x (hA.yolk_subset hx) y hy hAdj
    · exact hNoEdge y (hA.yolk_subset hy) x hx hAdj.symm
    · exact hStable hx hy hxy hAdj
  have hConn : (G.induce ((A ∪ T : Finset V) : Set V)).Connected := by
    have hc := SimpleGraph.connected_induce_union hA.connected.preconnected hT.preconnected ha ht hat
    have heq : ((A ∪ T : Finset V) : Set V) = (A : Set V) ∪ (T : Set V) := by
      ext v
      simp only [Finset.mem_coe, Finset.mem_union, Set.mem_union]
    rw [heq]
    exact hc
  refine ⟨hConn, hA.yolk ∪ Z, Finset.union_subset_union hA.yolk_subset hZ, hYStable, ?_⟩
  have hSource : vertexWeight w (A ∪ T) = vertexWeight w A + vertexWeight w T := by
    exact Finset.sum_union hAT
  have hTarget : vertexWeight w (hA.yolk ∪ Z) = vertexWeight w hA.yolk + vertexWeight w Z := by
    exact Finset.sum_union hYDisj
  rw [hSource, hTarget]
  linarith [hA.yolk_weight]

end HadwigerConstant.ReedSeymour
