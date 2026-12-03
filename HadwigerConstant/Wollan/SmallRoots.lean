import HadwigerConstant.NorinSteiner.MassedBridge
import HadwigerConstant.NorinSteiner.Vendor.Graph.RootedDensity.SmallRoots
import HadwigerConstant.Wollan.Minimality

/-!
# The small-root base case in Lemma8.8

For two roots, the mass inequalities force a path between the roots.
Splitting the path before its last vertex constructs every two-root
target model. The cited implementation sums the two anticomplete shores
obtained by grouping the components on the two sides of the roots.
This is the component-sum argument in the manuscript.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {F : SimpleGraph W} {X : Finset V} {mass : ℝ}

/-- The exact first base case of8.8, for every real mass and target. -/
theorem targetGood_of_massed_card_le_two (hm : Massed G X mass) (hX : X.card ≤ 2) :
    TargetGood G X F := by
  classical
  by_cases hsmall : X.card ≤ 1
  · exact targetGood_of_card_le_one hsmall
  have htwo : X.card = 2 := by omega
  obtain ⟨x, y, hxy, hXpair⟩ := Finset.card_eq_two.mp htwo
  subst X
  have hreach : G.Reachable x y :=
    HadwigerLean.RootedDensity.reachable_two_roots_of_massed G x y hxy mass
      (hm.norinSteiner G)
  intro pi
  have hroot : ∀ i : ({x, y} : Finset V), i.val = x ∨ i.val = y := by
    intro i
    simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
  obtain ⟨M⟩ := HadwigerLean.RootedDensity.rooted_minor_of_two_reachable
    G (F.comap pi) x y hxy hreach Subtype.val hroot Subtype.val_injective
  exact ⟨{
    branch := M.branch
    connected := M.connected
    disjoint := M.disjoint
    adjacent := fun i j hij => M.adjacent hij
  }, M.root_mem⟩

/-- Every massed counterexample in8.8 has at least three roots. -/
theorem Counterexample.roots_three_le [Fintype W] {C : FiniteRootedGraph.{u}}
    (h : Counterexample F mass C) : 3 ≤ C.roots.card := by
  by_contra hn
  exact h.2.2 (targetGood_of_massed_card_le_two h.2.1 (by omega))

end HadwigerConstant.Wollan
