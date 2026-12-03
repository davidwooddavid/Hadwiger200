import HadwigerConstant.Separation.InitialExistence

/-! # Initialising the saved-history and model invariants -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {kind : ColouringKind}
variable {t a : ℕ} {k : Bool → ℕ} {E τ : Bool → ℝ} {S : Schedule a t} {roots : Fin a → V}

noncomputable def initialStage {H : Finset V} (Q : MinimumInitialSystem G H roots)
    (hConn : VertexConnected (G.induce (H : Set V)) (k false))
    (hColours : (kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E false ≤
      kind.value (G.induce (H : Set V))) : Stage G kind t a k E S roots 0 where
  current := Q.state
  history := Sequence.empty Q.state
  initial := Q.initialBatch
  final := rfl
  model := Q.model
  originalRoots := Q.model_roots
  tips := Q.tipEquiv
  tipRoots := Q.model_tips
  within := Q.model_within
  regionType := false
  region := H
  regionConnected := hConn
  regionColours := hColours
  regionIntersection := Q.region_intersection

private theorem extract_initial_region
    (hak : a ≤ k false) (hExtract : ExtractionBound G kind (k false) (E false) (τ false))
    (hEntry : EntryCondition G kind t a E τ) :
    ∃ H : Finset V, a ≤ H.card ∧ VertexConnected (G.induce (H : Set V)) (k false) ∧
      (kind.value G : ℝ) - Arithmetic.Assembly.historyCoefficient * t - E false ≤
        kind.value (G.induce (H : Set V)) := by
  have hx : 0 ≤ Arithmetic.Assembly.historyCoefficient * t := by
    unfold Arithmetic.Assembly.historyCoefficient
    positivity
  have hτ : τ false ≤ (kind.value G : ℝ) := by have h := (hEntry false).2; linarith
  obtain ⟨H, hConn, hχ⟩ := hExtract.whole hτ
  have hSize : a ≤ H.card := by
    have h := hConn.1
    rw [Districts.Mader.card_induced_finset] at h
    omega
  exact ⟨H, hSize, hConn, by linarith⟩

theorem exists_rooted_initial_stage (hak : a ≤ k false)
    (hExtract : ExtractionBound G kind (k false) (E false) (τ false))
    (hEntry : EntryCondition G kind t a E τ)
    (hRoots : Function.Injective roots) (hG : VertexConnected G a) :
    Nonempty (Stage G kind t a k E S roots 0) := by
  obtain ⟨H, hSize, hConn, hColours⟩ := extract_initial_region hak hExtract hEntry
  obtain ⟨Q⟩ := exists_rooted_initial_system H roots hRoots hG hSize
  exact ⟨initialStage Q hConn hColours⟩

theorem exists_unrooted_initial_stage (hak : a ≤ k false)
    (hExtract : ExtractionBound G kind (k false) (E false) (τ false))
    (hEntry : EntryCondition G kind t a E τ) :
    ∃ roots : Fin a → V, Function.Injective roots ∧ Nonempty (Stage G kind t a k E S roots 0) := by
  obtain ⟨H, hSize, hConn, hColours⟩ := extract_initial_region hak hExtract hEntry
  obtain ⟨roots, hRoots, Q⟩ := exists_unrooted_initial_system H hSize
  exact ⟨roots, hRoots, Q.elim (fun Q => ⟨initialStage Q hConn hColours⟩)⟩

assert_no_sorry initialStage
assert_no_sorry exists_rooted_initial_stage
assert_no_sorry exists_unrooted_initial_stage
#print axioms exists_rooted_initial_stage
end HadwigerConstant.Separation
