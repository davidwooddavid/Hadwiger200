import HadwigerConstant.RootedHosts.ProtectedHallMatching
import HadwigerConstant.RootedHosts.ProtectedNormalOutput

/-!
# Full protected-spare lemma10.1

All outputs, roots, input representatives and spare sets are constructed
from the stated hypotheses. The counterexample reductions, literal
Menger path lift, single-edge contraction and final Hall matching are
proved in the imported modules. No protected-spare conclusion is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}

/-- Paper Lemma `root:protected-spares` (10.1), with the exact r spare
labels and an injection recording the protected whole original inputs. -/
theorem protected_spares (C : InputFamily G roots ell) (hRoots : Function.Injective roots)
    (hk : 2 ≤ k) (_hΔ : 1 ≤ Δ) (hell : Δ + 3*k/2 ≤ ell) (hC : C.Hypotheses Δ) :
    Nonempty (ProtectedOutput (G := G) roots C.set Δ (ell-3*k/2)) := by
  by_cases hBase : ell-3*k/2 ≤ Δ
  · exact protected_spares_base C hRoots hBase
  have hr : Δ < ell-3*k/2 := Nat.lt_of_not_ge hBase
  by_contra hNo
  let E : ProtectedInstance.{u} k ell :=
    { Vertex := V
      fintype := inferInstance
      decEq := inferInstance
      graph := G
      roots := roots
      roots_injective := hRoots
      inputs := C }
  have hE : E.Counterexample Δ := ⟨hC, hNo⟩
  obtain ⟨D, hD, hMin, hEdges⟩ := ProtectedInstance.exists_minimal ⟨E, hE⟩
  have hNormal : D.inputs.EdgeNormalForm := D.edge_joins_distinct_inputs hD hMin hEdges
  have hNoIso : ∀ v, ¬ ∀ w, ¬ D.graph.Adj v w := D.no_isolated hD hMin hk hr
  have hCover := D.inputs.covers_vertices hNormal hNoIso
  obtain ⟨f, hf, hfAdj, hfR⟩ := D.inputs.exists_large_matching hD.1 hNormal D.roots_injective hCover hr
  exact hD.2 (D.inputs.output_of_large_matching hD.1 hNormal D.roots_injective hCover
    (by omega) f hf hfAdj hfR)

assert_no_sorry protected_spares
#print axioms protected_spares
end HadwigerConstant.RootedHosts
