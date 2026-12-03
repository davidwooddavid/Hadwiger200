import HadwigerConstant.SmallGraphs.PrivateLineModels

/-! # Assembling a clique minor from private line models and knitting -/

namespace HadwigerConstant.SmallGraphs
open Graph Knitting
open scoped Classical BigOperators
noncomputable section
universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {L : Type v} [Fintype L] [DecidableEq L]
  {G : SimpleGraph V} {t cap m s : ℕ}

omit [Fintype V] in
/-- The exact deterministic line-model assembly in the thinning proof.
The plane enters through its proved finite label sets. The actual private
minors are restricted, their anchors are chosen, distinct neighbours are
selected greedily, and the universal residual graph joins equal labels. -/
theorem line_minor_assembly (S : Finset V) (T : L → Finset V) (A : L → Finset (Fin t))
    (hT : Pairwise fun l m => Disjoint (T l) (T m))
    (hOut : ∀ l x, x ∈ T l → x ∉ S)
    (hMinor : ∀ l, HasCliqueMinor (G.induce (T l : Set V)) cap)
    (hSize : ∀ l, (A l).card ≤ cap)
    (hPair : ∀ a b : Fin t, a ≠ b → ∃ l, a ∈ A l ∧ b ∈ A l)
    (hs : 1 ≤ s) (hOccurrences : ∀ a, (Finset.univ.filter (fun l => a ∈ A l)).card = s)
    (hTotal : (∑ l, (A l).card) ≤ m)
    (hNeighbours : ∀ l x, x ∈ T l → m ≤ (S.filter (G.Adj x)).card)
    (hUniversal : Universal (G.induce (S : Set V)) m t s) : HasCliqueMinor G t := by
  have hOcard : Fintype.card (LabelOccurrence A) ≤ m := by
    rw [labelOccurrence_card A]
    exact hTotal
  have hFiber (a : Fin t) :
      (Finset.univ.filter (fun o : LabelOccurrence A => occurrenceLabel A o = a)).card = s := by
    rw [labelOccurrence_fiber_card A a, hOccurrences]
  have hFiberNonempty (a : Fin t) :
      (Finset.univ.filter (fun o : LabelOccurrence A => occurrenceLabel A o = a)).Nonempty := by
    apply Finset.card_pos.mp
    rw [hFiber]
    omega
  have hFiberTotal : (∑ a : Fin t,
      (Finset.univ.filter (fun o : LabelOccurrence A => occurrenceLabel A o = a)).card) ≤ m := by
    have he := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (LabelOccurrence A)) (Finset.univ : Finset (Fin t)) (occurrenceLabel A)
    have he' : (∑ a : Fin t, (Finset.univ.filter (fun o : LabelOccurrence A => occurrenceLabel A o = a)).card) =
        Fintype.card (LabelOccurrence A) := by simpa using he
    exact he'.le.trans hOcard
  apply private_model_of_universal S (retainedPiece A T hMinor hSize) (occurrenceLabel A)
    (retainedPiece_connected A T hMinor hSize) (retainedPiece_disjoint A T hT hMinor hSize)
  · intro o x hx
    exact hOut o.1 x (liftedPrivateModel_within T hMinor o.1 _ hx)
  · exact retainedPiece_pair_coverage A T hMinor hSize hPair
  · exact hFiberNonempty
  · intro a
    exact (hFiber a).le
  · exact hFiberTotal
  · intro o x hx
    exact hOcard.trans (hNeighbours o.1 x (liftedPrivateModel_within T hMinor o.1 _ hx))
  · exact hUniversal

end
end HadwigerConstant.SmallGraphs
