import HadwigerConstant.Recursion.Unconditional

/-! # One actual final-tree asymmetric split inside the original host -/
set_option autoImplicit false
namespace HadwigerConstant.FiniteColouring
open Graph Separation Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
variable {kind : ColouringKind} {t : ℕ} {k : Bool→ℕ} {E τ : Bool→ℝ}

theorem asymmetric_split (F : Finset V) (hak : ∀ b,2*t ≤ k b)
    (hExtract : ∀ b, ExtractionBound (G.induce (F : Set V)) kind (k b) (E b) (τ b))
    (hEntry : EntryCondition (G.induce (F : Set V)) kind t t E τ)
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t) :
    ∃ F₀ F₁ : Finset V, F₀ ⊆ F ∧ F₁ ⊆ F ∧ Disjoint F₀ F₁ ∧
      VertexConnected (G.induce (F₀ : Set V)) (k false) ∧
      VertexConnected (G.induce (F₁ : Set V)) (k true-t) ∧
      (kind.value (G.induce (F : Set V)) : ℝ)-Arithmetic.Assembly.historyCoefficient*t-E false ≤
        kind.value (G.induce (F₀ : Set V)) ∧
      (kind.value (G.induce (F : Set V)) : ℝ)-Arithmetic.Assembly.historyCoefficient*t-E true-t ≤
        kind.value (G.induce (F₁ : Set V)) := by
  obtain ⟨B₀,B₁,hd,h₀,h₁,hχ₀,hχ₁⟩ := asymmetric_separation hak hExtract hEntry
    Deletion.norinPostle_verified Deletion.smallGraphChoosable_verified woodExtremal_verified
    ht (noCliqueMinor_induce G (F : Set V) hno) (Wollan.small_massed_target_verified t ht)
  refine ⟨flatSet F B₀,flatSet F B₁,flatSet_subset F B₀,flatSet_subset F B₁,?_,
    h₀.iso (flattenIso G F B₀),h₁.iso (flattenIso G F B₁),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hv₀ hv₁
    obtain ⟨x,hx,hxv⟩ := Finset.mem_image.mp hv₀
    obtain ⟨y,hy,hyv⟩ := Finset.mem_image.mp hv₁
    have he : x=y := Subtype.ext (hxv.trans hyv.symm)
    exact Finset.disjoint_left.mp hd hx (he ▸ hy)
  · rw [kind.value_iso (flattenIso G F B₀)] at hχ₀
    exact hχ₀
  · rw [kind.value_iso (flattenIso G F B₁)] at hχ₁
    exact hχ₁

end HadwigerConstant.FiniteColouring
