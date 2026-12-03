import HadwigerConstant.History.TruncatedNeighbours
import HadwigerConstant.History.InducedColouring
import HadwigerConstant.Deletion.Ordinary

/-!
# Both history conclusions with the final round stopped after its first system

This proves the remaining truncated case of paper9.1 with exactly the
same18.628 coefficient. The final first system is retained in the
extended contraction family, so the deleted set is coloured/deleted
once. The only explicit pending inputs are pre:np and5.1, as in6.7.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion Arithmetic.HistoryEstimates Arithmetic.SmallGraphCoefficient
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Truncated
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a)
  (B : FirstBatch G t (H.state (Fin.last n)))

include I ha in
theorem truncated_history_deletion (hNP : NorinPostleStatement.{u})
    (hSmall : SmallGraphChoosableStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : ((n + 1 : ℕ) : ℝ) ≤ historyRounds (Real.log t)) :
    (listChromaticNumber G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      listChromaticNumber (G.induce ((B.minusFootprintᶜ : Finset V) : Set V)) ∧
    (chromaticNumberNat (G.induce (B.minusFootprint : Set V)) : ℝ) ≤
      (18628 / 1000 : ℝ) * t ∧
    (chromaticNumberNat G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      chromaticNumberNat (G.induce ((B.minusFootprintᶜ : Finset V) : Set V)) := by
  let X := excluded H I ha B
  let Y := retained H I ha B
  let F := B.minusFootprint
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hvX hvY
    exact (Finset.mem_sdiff.mp hvY).2 hvX
  have hsize := excluded_size H I ha B hNP ht hno hat hn
  have hdensity := retained_density H I ha B hat
  have hout := exterior_neighbours H I ha B
  have hlist := strong_deletion hNP hSmall G t ht hno X Y hXY
    (3003 / 500) (3753 / 500) smallGraphL
    (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by norm_num [smallGraphL]) (by norm_num [smallGraphL]) (by norm_num [smallGraphL])
    hsize hdensity hout
  have hord := ordinary_deletion_standard_loss hNP hSmall G t ht hno X Y hXY
    (3753 / 500) (by norm_num) (by norm_num) hsize hdensity
  have hF : F ⊆ X ∪ Y := by
    intro v hv
    by_cases hx : v ∈ X
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hx⟩)
  have hcomp : (((X ∪ Y)ᶜ : Finset V) : Set V) ⊆ ((Fᶜ : Finset V) : Set V) := by
    intro v hv
    exact Finset.mem_compl.mpr (fun hf => (Finset.mem_compl.mp hv) (hF hf))
  have hlistMono : (listChromaticNumber (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) ≤
      listChromaticNumber (G.induce ((Fᶜ : Finset V) : Set V)) := by
    exact_mod_cast induced_list_mono (G := G) _ _ hcomp
  have hwholeMono : (chromaticNumberNat (G.induce (F : Set V)) : ℝ) ≤
      chromaticNumberNat (G.induce ((X ∪ Y : Finset V) : Set V)) := by
    exact_mod_cast induced_chromatic_mono (G := G) _ _ hF
  have hrestMono : (chromaticNumberNat (G.induce (((X ∪ Y)ᶜ : Finset V) : Set V)) : ℝ) ≤
      chromaticNumberNat (G.induce ((Fᶜ : Finset V) : Set V)) := by
    exact_mod_cast induced_chromatic_mono (G := G) _ _ hcomp
  norm_num only [smallGraphL] at hlist
  exact ⟨by linarith, hwholeMono.trans hord.1, by linarith [hord.2]⟩

assert_no_sorry truncated_history_deletion
#print axioms truncated_history_deletion
end Truncated
end HadwigerConstant.History
