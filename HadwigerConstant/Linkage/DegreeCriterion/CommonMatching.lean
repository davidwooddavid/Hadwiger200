import HadwigerConstant.Linkage.DegreeCriterion.HallPadding
import HadwigerConstant.Linkage.DegreeCriterion.PairDegreeCounts
import HadwigerConstant.Arithmetic.DegreeLinkedBounds

/-! # The actual common-neighbour matching in KKY Lemma3.1 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def commonCandidates {k : ℕ} (ends : Fin k → Bool → V) (i : Fin k) : Finset V :=
  (G.neighborFinset (ends i false) ∩ G.neighborFinset (ends i true)) \ Graph.pairEnds ends

lemma mem_commonCandidates {k : ℕ} (ends : Fin k → Bool → V) (i : Fin k) (v : V) :
    v ∈ commonCandidates G ends i ↔
      (G.Adj (ends i false) v ∧ G.Adj (ends i true) v) ∧ v ∉ Graph.pairEnds ends := by
  simp only [commonCandidates, Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset]

/-- The source's deficiency bound, in the equivalent finite Hall form.
The minimum-degree case needs the same pair and missed-pair counts only. -/
theorem common_candidates_padded_hall {k : ℕ} (ends : Fin k → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (hcond : Arithmetic.DegreeLinked.Condition (Fintype.card V) k G.minDegree)
    (Q : Finset (Fin k)) :
    Q.card ≤ (Q.biUnion (commonCandidates G ends)).card + (Fintype.card V - 3 * k) := by
  have hQc : Q.card ≤ k := by simpa only [Fintype.card_fin] using Finset.card_le_univ Q
  by_cases hlarge : 4 * k ≤ Fintype.card V
  · omega
  by_contra hHall
  let X := Graph.pairEnds ends
  let R := Q.biUnion (commonCandidates G ends)
  let S : Finset V := Finset.univ \ (X ∪ R)
  let D := Fintype.card V - 3 * k
  have hXc : X.card = 2 * k := ThomasWollan.Partial.pairEnds_card_of_injective hinj
  have hD : D + 3 * k = Fintype.card V := Nat.sub_add_cancel hcond.1
  change ¬ Q.card ≤ R.card + D at hHall
  have hbad : R.card + D + 1 ≤ Q.card := by omega
  have hXR : Disjoint X R := by
    apply Finset.disjoint_left.mpr
    intro v hvX hvR
    obtain ⟨i, hiQ, hvi⟩ := Finset.mem_biUnion.mp hvR
    exact ((mem_commonCandidates G ends i v).mp hvi).2 hvX
  have hparts : S.card + R.card + 2 * k = Fintype.card V := by
    have hh := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (X ∪ R)
    rw [Finset.univ_inter, Finset.card_union_of_disjoint hXR, hXc, Finset.card_univ] at hh
    change S.card + (2 * k + R.card) = Fintype.card V at hh
    omega
  have hSnon : S.Nonempty := Finset.card_pos.mp (by omega)
  have hQnon : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hiQ⟩ := hQnon
  obtain ⟨x, hxS⟩ := hSnon
  have outsideX (y : V) (hyS : y ∈ S) : y ∉ X := by
    have hh := (Finset.mem_sdiff.mp hyS).2
    exact fun h => hh (Finset.mem_union_left _ h)
  have missed (y : V) (hyS : y ∈ S) (l : Fin k) (hlQ : l ∈ Q) :
      ¬ (G.Adj y (ends l false) ∧ G.Adj y (ends l true)) := by
    rintro ⟨hys, hyt⟩
    have hyC : y ∈ commonCandidates G ends l :=
      (mem_commonCandidates G ends l y).mpr ⟨⟨hys.symm, hyt.symm⟩, outsideX y hyS⟩
    have hyR : y ∈ R := Finset.mem_biUnion.mpr ⟨l, hlQ, hyC⟩
    exact (Finset.mem_sdiff.mp hyS).2 (Finset.mem_union_right _ hyR)
  have hst : ends i false ≠ ends i true := by
    intro he
    have hb : false = true := congrArg (fun z : Fin k × Bool => z.2) (@hinj (i, false) (i, true) he)
    cases hb
  have hsS : ends i false ∉ S := fun hs => outsideX _ hs (Graph.left_mem_pairEnds ends i)
  have htS : ends i true ∉ S := fun ht => outsideX _ ht (Graph.right_mem_pairEnds ends i)
  have hp := pair_degree_sum_missed_set G (ends i false) (ends i true) hst (hNonAdj i)
    S hsS htS (fun y hy hadj => missed y hy i hiQ ⟨hadj.1.symm, hadj.2.symm⟩)
  have hx := degree_missed_pairs G ends hinj Q x (outsideX x hxS) (missed x hxS)
  have hds := G.minDegree_le_degree (ends i false)
  have hdt := G.minDegree_le_degree (ends i true)
  have hdx := G.minDegree_le_degree x
  have hsmall := hcond.2.2 (by omega)
  have hcontra : 3 * G.minDegree + 6 ≤ Fintype.card V + 5 * k := by omega
  exact Arithmetic.DegreeLinked.small_hall_contradiction hsmall hcontra

/-- An actual common-neighbour matching with enough resolved pairs to
allocate two distinct unused vertices to every unresolved pair. -/
theorem exists_large_common_matching {k : ℕ} (ends : Fin k → Bool → V)
    (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (hcond : Arithmetic.DegreeLinked.Condition (Fintype.card V) k G.minDegree) :
    ∃ (S : Finset (Fin k)) (f : S → V), Function.Injective f ∧
      (∀ i, f i ∈ commonCandidates G ends i.val) ∧ 4 * k ≤ Fintype.card V + S.card := by
  obtain ⟨S, f, hf, hallowed, hc⟩ := partial_matching_of_padded_hall (commonCandidates G ends)
    (Fintype.card V - 3 * k) (common_candidates_padded_hall G ends hinj hNonAdj hcond)
  have hn := hcond.1
  have hd := Nat.sub_add_cancel hn
  rw [Fintype.card_fin] at hc
  exact ⟨S, f, hf, hallowed, by omega⟩

end HadwigerConstant.Linkage.DegreeCriterion
