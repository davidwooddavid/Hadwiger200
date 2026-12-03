import HadwigerConstant.Districts.StateTerminal
import Mathlib.Data.Nat.Find

/-!
# The actual maximum low-weight connected set at a terminal state

Every surviving singleton has zero contraction loss and degree below Q,
so a nonempty original set supplies a light connected candidate. Maximum
cardinality is attained. Extending that maximum by an adjacent surviving
original must fail the contraction-loss inequality, whether its new
weight is below Q or at least Q.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

structure LightSet (S : State G) (a t Q : ℝ) where
  vertices : Finset V
  nonempty : vertices.Nonempty
  subset : vertices ⊆ S.originals
  connected : (G.induce (vertices : Set V)).Connected
  light : degreeWeight S.graph (S.originalSet vertices) < Q
  loss : contractionCost S vertices subset connected ≤
    a * t * ((vertices.card : ℝ) - 1) + degreeWeight S.graph (S.originalSet vertices) / a

namespace LightSet
variable {a t Q : ℝ} {S : State G}

lemma card_le (U : LightSet S a t Q) : U.vertices.card ≤ S.originals.card := Finset.card_le_card U.subset

def IsMaximum (U : LightSet S a t Q) : Prop := ∀ W : LightSet S a t Q, W.vertices.card ≤ U.vertices.card

noncomputable def singleton (hS : Terminal a t Q S) (ha : 0 < a) (v : S.originals) : LightSet S a t Q where
  vertices := {v.val}
  nonempty := Finset.singleton_nonempty _
  subset := Finset.singleton_subset_iff.mpr v.property
  connected := State.singleton_connected (G := G) v.val
  light := by rw [S.originalSet_singleton, degreeWeight_singleton]; exact hS.original_degree_lt ha v
  loss := by
    rw [S.singleton_cost v]
    simp only [Finset.card_singleton, Nat.cast_one, sub_self, mul_zero, zero_add]
    exact div_nonneg (degreeWeight_nonneg _) ha.le

/-- The paper's maximum-order low-weight connected set is actually selected. -/
theorem exists_maximum (hS : Terminal a t Q S) (ha : 0 < a) (hO : S.originals.Nonempty) :
    ∃ U : LightSet S a t Q, U.IsMaximum := by
  obtain ⟨v, hv⟩ := hO
  let U₀ := singleton hS ha ⟨v, hv⟩
  let P : ℕ → Prop := fun n => ∃ U : LightSet S a t Q, U.vertices.card = n
  have hm := Nat.findGreatest_spec (P := P) U₀.card_le (show P U₀.vertices.card from ⟨U₀, rfl⟩)
  obtain ⟨U, hU⟩ := hm
  refine ⟨U, fun W => ?_⟩
  by_contra h
  have hlt : Nat.findGreatest P S.originals.card < W.vertices.card := by omega
  exact Nat.findGreatest_is_greatest hlt W.card_le ⟨W, rfl⟩

/-- The extended inducing set is connected in the actual original graph. -/
lemma insert_connected (U : LightSet S a t Q) (z : V)
    (hadj : ∃ v ∈ U.vertices, G.Adj v z) : (G.induce ((insert z U.vertices : Finset V) : Set V)).Connected := by
  obtain ⟨v, hv, hvz⟩ := hadj
  have hs := State.singleton_connected (G := G) z
  have hc := SimpleGraph.connected_induce_union U.connected.preconnected hs.preconnected hv
    (Finset.mem_singleton_self z) hvz
  have heq : ((insert z U.vertices : Finset V) : Set V) =
      (U.vertices : Set V) ∪ (({z} : Finset V) : Set V) := by ext x; simp
  rw [heq]
  exact hc

/-- Extending the maximum fails the exact loss inequality in both possible
weight ranges, as in the last paragraph of dist:extraction. -/
theorem extension_loss_fails (U : LightSet S a t Q) (hmax : U.IsMaximum)
    (hS : Terminal a t Q S) (z : V) (hzU : z ∉ U.vertices) :
    ∀ (hsub : insert z U.vertices ⊆ S.originals)
      (hconn : (G.induce ((insert z U.vertices : Finset V) : Set V)).Connected),
      a * t * (((insert z U.vertices).card : ℝ) - 1) +
          degreeWeight S.graph (S.originalSet (insert z U.vertices)) / a <
        contractionCost S (insert z U.vertices) hsub hconn := by
  intro hsub hconn
  by_contra h
  have hloss := le_of_not_gt h
  by_cases hweight : degreeWeight S.graph (S.originalSet (insert z U.vertices)) < Q
  · let W : LightSet S a t Q :=
      { vertices := insert z U.vertices
        nonempty := Finset.insert_nonempty _ _
        subset := hsub
        connected := hconn
        light := hweight
        loss := hloss }
    have hm := hmax W
    change (insert z U.vertices).card ≤ U.vertices.card at hm
    rw [Finset.card_insert_of_notMem hzU] at hm
    omega
  · exact (not_lt_of_ge hloss)
      (hS.no_heavy_contraction (insert z U.vertices) (Finset.insert_nonempty _ _) hsub hconn
        (le_of_not_gt hweight))

end LightSet
end HadwigerConstant.Districts.Weighted
