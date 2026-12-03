import HadwigerConstant.History.SequenceNeighbours
import HadwigerConstant.History.InducedColouring
import HadwigerConstant.Deletion.Ordinary

/-!
# Both history deletion conclusions for complete rounds

This is paper9.1 for a history whose final round is complete, conditional
on the same explicitly named Norin--Postle and small-graph inputs as6.7.
The path, snapshot, size, density and exterior-neighbour hypotheses are
all derived from the actual finite history. The possible final truncated
round is handled separately and is not claimed by this theorem.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths Deletion Arithmetic.HistoryEstimates Arithmetic.SmallGraphCoefficient
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence
variable (H : Sequence G t a n) (I : InitialBatch G (H.state 0)) (ha : 1 ≤ a)

include I ha in
theorem complete_history_deletion (hNP : NorinPostleStatement.{u})
    (hSmall : SmallGraphChoosableStatement.{u})
    (ht : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hat : a ≤ t) (hn : (n : ℝ) ≤ historyRounds (Real.log t)) :
    (listChromaticNumber G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      listChromaticNumber (G.induce (((H.state (Fin.last n)).footprintᶜ : Finset V) : Set V)) ∧
    (chromaticNumberNat (G.induce ((H.state (Fin.last n)).footprint : Set V)) : ℝ) ≤
      (18628 / 1000 : ℝ) * t ∧
    (chromaticNumberNat G : ℝ) - (18628 / 1000 : ℝ) * t ≤
      chromaticNumberNat (G.induce (((H.state (Fin.last n)).footprintᶜ : Finset V) : Set V)) := by
  let X := H.excluded I ha
  let Y := H.retained I ha
  let F := (H.state (Fin.last n)).footprint
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hvX hvY
    exact (Finset.mem_sdiff.mp hvY).2 hvX
  have hsize := H.excluded_size I ha hNP ht hno hat hn
  have hdensity := H.retained_density I ha hat
  have hout := H.exterior_neighbours I ha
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

assert_no_sorry complete_history_deletion
#print axioms complete_history_deletion
end Sequence
end HadwigerConstant.History
