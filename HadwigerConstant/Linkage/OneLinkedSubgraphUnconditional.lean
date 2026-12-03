import HadwigerConstant.Linkage.OneLinkedSubgraph
import HadwigerConstant.NorinSteiner.LinkednessBridge

/-! # Discharging the sole external input in the independent TW core proof -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph
open scoped Classical
universe u

/-- The independently checked Thomas--Wollan Section4 argument, with the
exact external KKY theorem now supplied by its checked primary proof. -/
theorem ten_k_linked_subgraph_unconditional
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (hk : 1 ≤ k) (horder : Fintype.card V ≤ 10 * k)
    (hdegree : 5 * k ≤ G.minDegree) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) k :=
  ten_k_linked_subgraph_all G NorinSteiner.degreeLinkedStatement k hk horder hdegree

end HadwigerConstant.Linkage.ThomasWollan
