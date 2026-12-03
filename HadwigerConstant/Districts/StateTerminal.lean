import HadwigerConstant.Districts.StateContractionIso
import HadwigerConstant.Districts.OriginalSetIso
import HadwigerConstant.Districts.StateDegrees
import HadwigerConstant.Graph.SetContractionDegrees

/-!
# The singleton stopping rule and literal contraction cost

The canonical contraction graph is actually isomorphic to set contraction
in the current graph. Thus the stopping rule applies to singleton sets
with zero loss, and every surviving original degree is strictly below Q.
These facts provide the small connected sets used in the final maximal
low-weight choice.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

namespace State
variable (S : State G)

lemma contractionCost_eq_loss (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals)
    (hconn : (G.induce (A : Set V)).Connected) :
    contractionCost S A hAO hconn = setContractionLoss S.graph (S.originalSet A) := by
  have he := edgeCount_iso (S.contractionIso A hA hAO hconn)
  unfold contractionCost setContractionLoss
  simp only [edgeCount_eq_nat_card_edgeSet] at he ⊢
  rw [he]

lemma singleton_connected (v : V) : (G.induce (({v} : Finset V) : Set V)).Connected := by
  have heq : (({v} : Finset V) : Set V) = {v} := by ext x; simp
  rw [heq]
  exact (singletonCliqueModel G v).connected 0

lemma singleton_cost (v : S.originals) (hsub : ({v.val} : Finset V) ⊆ S.originals)
    (hconn : (G.induce (({v.val} : Finset V) : Set V)).Connected) :
    contractionCost S {v.val} hsub hconn = 0 := by
  rw [S.contractionCost_eq_loss _ (Finset.singleton_nonempty _) hsub hconn,
    S.originalSet_singleton, setContractionLoss_singleton]

end State

/-- The actual singleton contraction stopping rule gives degree<Q for
all surviving originals, including at a terminal state of order one. -/
theorem Terminal.original_degree_lt {a t Q : ℝ} {S : State G}
    (hS : Terminal a t Q S) (ha : 0 < a) (v : S.originals) :
    (S.graph.degree (Sum.inr v) : ℝ) < Q := by
  by_contra hdeg
  have hsub : ({v.val} : Finset V) ⊆ S.originals := Finset.singleton_subset_iff.mpr v.property
  have hconn := State.singleton_connected (G := G) v.val
  have hweight : Q ≤ degreeWeight S.graph (S.originalSet {v.val}) := by
    rw [S.originalSet_singleton, degreeWeight_singleton]
    exact le_of_not_gt hdeg
  have hloss : contractionCost S {v.val} hsub hconn ≤
      a * t * ((({v.val} : Finset V).card : ℝ) - 1) + degreeWeight S.graph (S.originalSet {v.val}) / a := by
    rw [S.singleton_cost v hsub hconn]
    simp only [Finset.card_singleton, Nat.cast_one, sub_self, mul_zero, zero_add]
    exact div_nonneg (degreeWeight_nonneg _) ha.le
  exact hS _ (Step.contract S {v.val} (Finset.singleton_nonempty _) hsub hconn hweight hloss)

end HadwigerConstant.Districts.Weighted
