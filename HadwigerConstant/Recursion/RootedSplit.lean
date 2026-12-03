import HadwigerConstant.Recursion.RootTransport
import HadwigerConstant.Separation.Result

/-!
# One actual recursive split with roots transported from the original host

An early local rooted model lifts along the separately constructed
paths. Under absence of an original rooted model, the separation lemma
therefore supplies two actual disjoint induced children inside the piece.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HadwigerConstant.Recursion
open Graph Separation Arithmetic.RootedTargetParameters
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {kind : ColouringKind} {a t : ℕ} {k : Bool → ℕ} {E τ : Bool → ℝ}

theorem rooted_split (hHost : VertexConnected G a) (roots : Fin a → V)
    (hRoots : Function.Injective roots)
    (hNoRooted : ¬ ∃ N : MinorModel G (⊤ : SimpleGraph (Fin a)), N.RootedAt roots)
    (F : Finset V) (hF : VertexConnected (G.induce (F : Set V)) a)
    (ha : 1 ≤ a) (hat : a ≤ t) (hak : ∀ i, 2*a ≤ k i)
    (hExtract : ∀ i, ExtractionBound (G.induce (F : Set V)) kind (k i) (E i) (τ i))
    (hEntry : EntryCondition (G.induce (F : Set V)) kind t a E τ)
    (hNP : Deletion.NorinPostleStatement.{u}) (hSmall : Deletion.SmallGraphChoosableStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hTarget : MassedRootedTargetStatement.{u} (cliqueMatchingTarget (smallCliqueSize t) t)
      (smallCliqueSize t+2*t) ((52/5 : ℝ)*t)) :
    ∃ F₀ F₁ : Finset V, F₀ ⊆ F ∧ F₁ ⊆ F ∧ Disjoint F₀ F₁ ∧
      VertexConnected (G.induce (F₀ : Set V)) (k false) ∧
      VertexConnected (G.induce (F₁ : Set V)) (k true-a) ∧
      (kind.value (G.induce (F : Set V)) : ℝ)-Arithmetic.Assembly.historyCoefficient*t-E false ≤
        kind.value (G.induce (F₀ : Set V)) ∧
      (kind.value (G.induce (F : Set V)) : ℝ)-Arithmetic.Assembly.historyCoefficient*t-E true-a ≤
        kind.value (G.induce (F₁ : Set V)) := by
  have hFsize : a ≤ F.card := by
    have h := hF.1
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset] using h.le
  obtain ⟨P⟩ := exists_root_transport F roots hRoots hHost hFsize
  rcases rooted_separation ha hat hak hF P.localRoot P.injective hExtract hEntry
      hNP hSmall hWood ht (noCliqueMinor_induce G (F : Set V) hno) hTarget with hModel | hOut
  · obtain ⟨M, hM⟩ := hModel
    exact (hNoRooted (P.lift_model M hM)).elim
  · obtain ⟨B₀, B₁, hd, h₀, h₁, hχ₀, hχ₁⟩ := hOut
    refine ⟨flatSet F B₀, flatSet F B₁, flatSet_subset F B₀, flatSet_subset F B₁,
      ?_, h₀.iso (flattenIso G F B₀), h₁.iso (flattenIso G F B₁), ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro v hv₀ hv₁
      simp only [flatSet, Finset.mem_image] at hv₀ hv₁
      obtain ⟨x, hx, hxv⟩ := hv₀
      obtain ⟨y, hy, hyv⟩ := hv₁
      have he : x = y := Subtype.ext (hxv.trans hyv.symm)
      exact Finset.disjoint_left.mp hd hx (he ▸ hy)
    · rw [kind.value_iso (flattenIso G F B₀)] at hχ₀
      exact hχ₀
    · rw [kind.value_iso (flattenIso G F B₁)] at hχ₁
      exact hχ₁

assert_no_sorry rooted_split
#print axioms rooted_split
end HadwigerConstant.Recursion
