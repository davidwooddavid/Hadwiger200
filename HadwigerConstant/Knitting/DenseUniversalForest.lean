import HadwigerConstant.Knitting.PartialForestFinal
import HadwigerConstant.Knitting.PartitionFamilies
import HadwigerConstant.Knitting.DenseNeighbourhood

/-!
# The full dense-neighbourhood partial-forest implication

This assembles the actual forest choice, both exchanges, residual graph,
three-neighbourhood count and final LRY application. Its only external
input is the explicitly named exact LRY degree proposition, which is
being proved separately. No partial-forest or universal-piece assertion
is assumed.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting.DenseForest

open scoped Classical

universe u

/-- The full Section4 dense-forest implication, conditional only on the exact LRY input. -/
theorem dense_universal_of_lry (m a s : ℕ) (hs : 1 ≤ s) (hLRY : LRYDegreeInput.{u} m) :
    DenseUniversalStatement.{u} m a s := by
  intro V instV instDec H horder hdelta
  cases Subsingleton.elim instDec (fun x y : V => Classical.propDecidable (x = y))
  by_contra hn
  push Not at hn
  have hnonempty : Nonempty V := by
    by_contra he
    letI : IsEmpty V := not_nonempty_iff.mp he
    have hz := H.minDegree_of_subsingleton
    rw [hz] at hdelta
    dsimp [massCoefficient] at hdelta
    omega
  letI : Nonempty V := hnonempty
  have hmδ : m ≤ H.minDegree := by
    dsimp [massCoefficient] at hdelta
    omega
  have hmorder : m ≤ Fintype.card V := hmδ.trans H.minDegree_lt_card.le
  have hnot := not_universal_of_no_universal_piece hn
  obtain ⟨R, hR, P, hP, hPnot⟩ := exists_failed_exact_partition hmorder hs hnot
  let groups : P.parts → Finset V := partitionGroups P
  have hne : ∀ i, (groups i).Nonempty := partitionGroups_nonempty P
  have hdisjoint : Pairwise (fun i j => Disjoint (groups i) (groups j)) := partitionGroups_disjoint P
  have hadm : AdmissibleFamily groups a s := partitionGroups_admissible P hP
  have hcount : (∑ i, (groups i).card) ≤ m := (partitionGroups_count P).trans_le hR.le
  have hunion : Finset.univ.biUnion groups = R := partitionGroups_union P
  have hterminalBound : (Finset.univ.biUnion groups).card ≤ H.minDegree := by
    rw [hunion, hR]
    exact hmδ
  obtain ⟨F, hF⟩ := PartialForest.exists_minimum_of_terminal_count (G := H) H.minDegree hdisjoint hterminalBound
  have hnotFamily : ¬ Nonempty (TerminalRealisation H groups) := by
    change ¬ Realises H P
    exact hPnot
  have hrootsub : R ⊆ F.vertices := by
    intro r hr
    have hrU : r ∈ Finset.univ.biUnion groups := by simpa only [hunion] using hr
    obtain ⟨i, _, hri⟩ := Finset.mem_biUnion.mp hrU
    exact F.roots_mem_vertices i r hri
  have hroot : m ≤ F.order := by
    have h := Finset.card_le_card hrootsub
    change R.card ≤ F.order at h
    rwa [hR] at h
  have hconnected := F.remaining_connected hLRY hF hadm hcount hroot hs horder hdelta hn
  have hknitted := F.remaining_knitted hLRY hF hadm hcount hne hnotFamily hconnected horder hdelta
  have huniversal := Knitted.universal (a := a) (s := s) hknitted hs
  exact hn (F.remaining : Set V) huniversal.change_fintype

assert_no_sorry dense_universal_of_lry
#print axioms dense_universal_of_lry

end HadwigerConstant.Knitting.DenseForest
