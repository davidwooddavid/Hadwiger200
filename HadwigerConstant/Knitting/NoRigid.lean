import HadwigerConstant.Knitting.StrictRigid
import HadwigerConstant.Knitting.EqualOrderRigid

/-!
# No small rooted rigid separation in the minimal massed counterexample

This is the complete structural claim in Section4. Choose a rigid split
with minimum near-side cardinality. The strict-order and equal-order
reductions both construct a smaller rooted rigid split, a contradiction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The complete no-rigid-separation claim of Section4, with the original
graph-order minimality and every rooted/order hypothesis explicit. -/
theorem no_small_rigid_separation {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) :
    ∀ R : Separation C.graph, R.Nontrivial → C.roots ⊆ R.left → R.order ≤ C.roots.card →
      ¬ Rigid R a s := by
  intro R₀ hR₀ hroot₀ horder₀ hrigid₀
  let P (R : Separation C.graph) : Prop :=
    R.Nontrivial ∧ C.roots ⊆ R.left ∧ R.order ≤ C.roots.card ∧ Rigid R a s
  have hex : ∃ n, ∃ R : Separation C.graph, P R ∧ R.left.card = n :=
    ⟨R₀.left.card, R₀, ⟨hR₀, hroot₀, horder₀, hrigid₀⟩, rfl⟩
  obtain ⟨R, hR, hcardR⟩ := Nat.find_spec hex
  have hleast : ∀ L : Separation C.graph, P L → R.left.card ≤ L.left.card := by
    intro L hL
    rw [hcardR]
    exact Nat.find_min' hex ⟨L, hL, rfl⟩
  rcases hR with ⟨hRnontrivial, hrooted, horder, hrigid⟩
  have hsmaller : ∃ L : Separation C.graph, L.Nontrivial ∧ C.roots ⊆ L.left ∧
      L.order < C.roots.card ∧ Rigid L a s ∧ L.left.card < R.left.card := by
    by_cases hstrict : R.order < C.roots.card
    · exact strict_order_rigid_reduction C hC hmin hs R hRnontrivial hrooted hstrict hrigid
    · have heq : R.order = C.roots.card := by omega
      exact smaller_rigid_separation_of_equal_order C.roots hs hC.2.2 R
        hRnontrivial hrooted heq hrigid
  obtain ⟨L, hLnontrivial, hLrooted, hLorder, hLrigid, hlt⟩ := hsmaller
  exact not_lt_of_ge (hleast L ⟨hLnontrivial, hLrooted, hLorder.le, hLrigid⟩) hlt

/-- Consequently the same minimal bad pair has no universal subgraph,
as asserted immediately after the structural rigidity claim. -/
theorem minimal_counterexample_no_universal_subgraph {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (H : C.graph.Subgraph) : ¬ Universal H.coe m a s :=
  no_universal_subgraph_of_no_rigid_separation hs C.roots hC.1 hC.2.2
    (no_small_rigid_separation C hC hmin hs) H

end HadwigerConstant.Knitting
