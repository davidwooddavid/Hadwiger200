import HadwigerConstant.Separation.InitialStage
import HadwigerConstant.Separation.Iteration
import HadwigerConstant.Separation.BlockSchedule

/-!
# Asymmetric and rooted separation with the actual saved construction

The initial minimum systems, logarithmic schedule, every district and
path system, and the final complete model are constructed. The exact
upstream graph-theoretic inputs that remain unproved are explicit
premises, rather than new axioms or assumed round certificates.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {kind : ColouringKind}
variable {t a : ℕ} {k : Bool → ℕ} {E τ : Bool → ℝ}

/-- Paper9.2, with its entry maximum written as the equivalent two
inequalities for each type. Original roots retain their exact labels. -/
theorem rooted_separation (ha : 1 ≤ a) (hat : a ≤ t) (hak : ∀ i, 2 * a ≤ k i)
    (hG : VertexConnected G a) (roots : Fin a → V) (hRoots : Function.Injective roots)
    (hExtract : ∀ i, ExtractionBound G kind (k i) (E i) (τ i))
    (hEntry : EntryCondition G kind t a E τ)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t)) :
    (∃ N : MinorModel G (⊤ : SimpleGraph (Fin a)), N.RootedAt roots) ∨
      OutputRegions kind G t a k E := by
  by_cases hOut : OutputRegions kind G t a k E
  · exact Or.inr hOut
  · let S := blockSchedule a t ha hat ht
    obtain ⟨X⟩ := exists_rooted_initial_stage (S := S)
      (by have h := hak false; omega) (hExtract false) hEntry hRoots hG
    exact Or.inl (rooted_model_of_initial_stage X ha hat hak hExtract hEntry hNP hSmall hWood ht hno hTarget hOut)

/-- Paper9.1. The proof actually needs only k_i>=2t. The paper's extra
upper bound k_i<=8t concerns the extraction bounds used in applications. -/
theorem asymmetric_separation (hak : ∀ i, 2 * t ≤ k i)
    (hExtract : ∀ i, ExtractionBound G kind (k i) (E i) (τ i))
    (hEntry : EntryCondition G kind t t E τ)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t)) :
    OutputRegions kind G t t k E := by
  by_contra hOut
  have htpos : 1 ≤ t := by
    have h := (Real.exp_pos _).trans_le ht
    exact_mod_cast (show (0 : ℝ) < t from h)
  let S := blockSchedule t t htpos le_rfl ht
  obtain ⟨roots, _hRoots, X⟩ := exists_unrooted_initial_stage (S := S)
    (by have h := hak false; omega) (hExtract false) hEntry
  obtain ⟨X⟩ := X
  obtain ⟨N, _⟩ := rooted_model_of_initial_stage X htpos le_rfl hak hExtract hEntry hNP hSmall hWood ht hno hTarget hOut
  exact hno ⟨N.toCliqueModel⟩

assert_no_sorry rooted_separation
assert_no_sorry asymmetric_separation
#print axioms rooted_separation
#print axioms asymmetric_separation
end HadwigerConstant.Separation
