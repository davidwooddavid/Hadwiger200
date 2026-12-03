import HadwigerConstant.Separation.Result
import HadwigerConstant.Wollan.SmallMassedVerified
import HadwigerConstant.Deletion.Verified

/-!
# Unconditional asymmetric and rooted separation

Every district, path system, history and model in the original
construction has already been constructed. The precise cited inputs
and the manuscript's massed-target theorem are now all discharged.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {kind : ColouringKind}
variable {t a : ℕ} {k : Bool → ℕ} {E τ : Bool → ℝ}

theorem rooted_separation_verified (ha : 1 ≤ a) (hat : a ≤ t) (hak : ∀ i, 2 * a ≤ k i)
    (hG : VertexConnected G a) (roots : Fin a → V) (hRoots : Function.Injective roots)
    (hExtract : ∀ i, ExtractionBound G kind (k i) (E i) (τ i))
    (hEntry : EntryCondition G kind t a E τ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    (∃ N : MinorModel G (⊤ : SimpleGraph (Fin a)), N.RootedAt roots) ∨
      OutputRegions kind G t a k E :=
  rooted_separation ha hat hak hG roots hRoots hExtract hEntry
    Deletion.norinPostle_verified Deletion.smallGraphChoosable_verified woodExtremal_verified
    ht hno (Wollan.small_massed_target_verified t ht)

theorem asymmetric_separation_verified (hak : ∀ i, 2 * t ≤ k i)
    (hExtract : ∀ i, ExtractionBound G kind (k i) (E i) (τ i))
    (hEntry : EntryCondition G kind t t E τ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    OutputRegions kind G t t k E :=
  asymmetric_separation hak hExtract hEntry
    Deletion.norinPostle_verified Deletion.smallGraphChoosable_verified woodExtremal_verified
    ht hno (Wollan.small_massed_target_verified t ht)

end HadwigerConstant.Separation
