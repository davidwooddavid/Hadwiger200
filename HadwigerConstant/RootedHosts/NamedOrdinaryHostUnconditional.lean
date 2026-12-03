import HadwigerConstant.RootedHosts.NamedOrdinaryHost
import HadwigerConstant.CriticalConnectivity.Main

/-! # Full ordinary rooted-host lemma with the critical input discharged -/
set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u

/-- Full paper10.2 with the actual original root names and no pending
external theorem premise. The proof is the existing protected-spare and
chromatic-minor construction with pre:critical now fully proved. -/
theorem ordinary_host_named_unconditional
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a : ℕ}
    (ha : 2 ≤ a) (hG : VertexConnected G a) (hR : 75*a ≤ chromaticNumberNat G)
    (roots : Fin a → V) (hRoots : Function.Injective roots) :
    Nonempty (NamedOrdinaryHost G roots (chromaticNumberNat G)) :=
  ordinary_host_named CriticalConnectivity.criticalConnectivityStatement ha hG hR roots hRoots

end HadwigerConstant.RootedHosts
