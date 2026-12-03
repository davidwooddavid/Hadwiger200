import HadwigerConstant.Graph.MinorTransport
import HadwigerConstant.Knitting.EdgeMonotonicity

/-! The exact F-universal property in pre:wollan and Lemma8.8, including
its order condition so the root-assignment assertion cannot be vacuous. -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable {G H : SimpleGraph V} {F : SimpleGraph W}

/-- A model of F at every injection of its vertices into the host. -/
def TargetUniversal (G : SimpleGraph V) (F : SimpleGraph W) : Prop :=
  Fintype.card W ≤ Fintype.card V ∧
    ∀ r : W → V, Function.Injective r → ∃ M : MinorModel G F, M.RootedAt r

/-- An F-universal subgraph remains universal when the other host edges
are added on the same vertices. -/
theorem TargetUniversal.mono_edges (h : TargetUniversal G F) (hle : G ≤ H) :
    TargetUniversal H F := by
  refine ⟨h.1, ?_⟩
  intro r hr
  obtain ⟨M, hM⟩ := h.2 r hr
  exact ⟨M.mono_host hle, hM⟩

end HadwigerConstant.Graph
