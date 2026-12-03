import HadwigerConstant.Separation.Step

/-! # Iterating the saved rounds to a complete model -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {kind : ColouringKind}
variable {t a : ℕ} {k : Bool → ℕ} {E τ : Bool → ℝ} {S : Schedule a t} {roots : Fin a → V}

/-- All saved rounds are constructed from the initial stage. The final
schedule graph is the complete graph, with the original roots retained. -/
theorem rooted_model_of_initial_stage (X : Stage G kind t a k E S roots 0)
    (ha : 1 ≤ a) (hat : a ≤ t) (hak : ∀ i, 2 * a ≤ k i)
    (hExtract : ∀ i, ExtractionBound G kind (k i) (E i) (τ i))
    (hEntry : EntryCondition G kind t a E τ)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t + 2 * t) ((52 / 5 : ℝ) * t))
    (hnot : ¬ OutputRegions kind G t a k E) :
    ∃ N : MinorModel G (⊤ : SimpleGraph (Fin a)), N.RootedAt roots := by
  have hStages : ∀ n, n ≤ S.rounds → Nonempty (Stage G kind t a k E S roots n) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨X⟩
    | succ n ih =>
        intro hn
        obtain ⟨Y⟩ := ih (by omega)
        exact stage_step Y (by omega) ha hat hak hExtract hEntry hNP hSmall hWood ht hno hTarget hnot
  obtain ⟨Y⟩ := hStages S.rounds le_rfl
  have hFinal := S.processed_final
  let N : MinorModel G (⊤ : SimpleGraph (Fin a)) :=
    { branch := Y.model.branch
      connected := Y.model.connected
      disjoint := Y.model.disjoint
      adjacent := fun i j hij => Y.model.adjacent i j (by rwa [hFinal]) }
  exact ⟨N, Y.originalRoots⟩

assert_no_sorry rooted_model_of_initial_stage
#print axioms rooted_model_of_initial_stage
end HadwigerConstant.Separation
