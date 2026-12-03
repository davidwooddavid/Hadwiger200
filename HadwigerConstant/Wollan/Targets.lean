import HadwigerConstant.Graph.RootedTargets
import HadwigerConstant.Graph.MinorModelImage
import HadwigerConstant.Knitting.EdgeMonotonicity

/-!
# All partial rooted models of an arbitrary fixed target

Wollan's (F,lambda)-minimality ranges over every injection of the root
set into the fixed target F. These are precisely the partial rooted
models in pre:wollan and Lemma8.8, with the original root names retained.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V]
  {G H : SimpleGraph V} {F : SimpleGraph W} {X : Finset V}

def TargetGood (G : SimpleGraph V) (X : Finset V) (F : SimpleGraph W) : Prop :=
  ∀ pi : X ↪ W, RootedTargetModel G X F pi

/-- A literal singleton model when every required target edge already
joins its prescribed roots. -/
theorem rootedTargetModel_of_root_edges (pi : X ↪ W)
    (hEdge : ∀ x y : X, F.Adj (pi x) (pi y) → G.Adj x.val y.val) :
    RootedTargetModel G X F pi := by
  let f : F.comap pi →g G := { toFun := Subtype.val, map_rel' := fun h => hEdge _ _ h }
  exact ⟨MinorModel.ofInjectiveHom f Subtype.val_injective, fun _ => Set.mem_singleton _⟩

theorem TargetGood.of_clique (hX : G.IsClique (X : Set V)) : TargetGood G X F := by
  intro pi
  apply rootedTargetModel_of_root_edges pi
  intro x y hxy
  apply hX x.property y.property
  intro he
  have hsub : x = y := Subtype.ext he
  exact hxy.ne (congrArg pi hsub)

/-- Source8.8's empty/single-root base case, without an order assumption
on the ambient graph. -/
theorem targetGood_of_card_le_one (hX : X.card ≤ 1) : TargetGood G X F := by
  apply TargetGood.of_clique
  intro x hx y hy hxy
  exact (hxy (Finset.card_le_one.mp hX x hx y hy)).elim

theorem TargetGood.mono_edges (h : TargetGood G X F) (hle : G ≤ H) : TargetGood H X F := by
  intro pi
  obtain ⟨M, hM⟩ := h pi
  exact ⟨M.mono_host hle, hM⟩

end HadwigerConstant.Wollan
