import HadwigerConstant.Districts.OriginalSets

/-!
# The actual terminating weighted-contraction simplification

These are the three operations of manuscript dist:extraction on the
canonical current graph. Operation iii changes even a singleton from
original to contracted. Every operation therefore strictly decreases
the number of surviving original vertices. No termination or final
original-vertex property is assumed.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted

open Graph
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V}

noncomputable def contractedNeighbors (S : State G) (v : S.originals) : Finset S.blocks :=
  Finset.univ.filter (fun A => S.graph.Adj (Sum.inr v) (Sum.inl A))

/-- The literal edge-count change between two canonical current graphs. -/
noncomputable def contractionCost (S : State G) (A : Finset V) (hAO : A ⊆ S.originals)
    (hAconn : (G.induce (A : Set V)).Connected) : ℝ :=
  (edgeCount S.graph : ℝ) - edgeCount (S.contractOriginals A hAO hAconn).graph

/-- The three actual simplification operations in dist:extraction. -/
inductive Step (a t Q : ℝ) : State G → State G → Prop
  | low (S : State G) (v : S.originals) (hdeg : (S.graph.degree (Sum.inr v) : ℝ) < a * t) :
      Step a t Q S (S.deleteOriginal v)
  | crowded (S : State G) (v : S.originals)
      (hdeg : (S.graph.degree (Sum.inr v) : ℝ) ≤ a * (contractedNeighbors S v).card) :
      Step a t Q S (S.deleteOriginal v)
  | contract (S : State G) (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals)
      (hAconn : (G.induce (A : Set V)).Connected)
      (hweight : Q ≤ degreeWeight S.graph (S.originalSet A))
      (hloss : contractionCost S A hAO hAconn ≤
        a * t * ((A.card : ℝ) - 1) + degreeWeight S.graph (S.originalSet A) / a) :
      Step a t Q S (S.contractOriginals A hAO hAconn)

theorem Step.measure_decreases {a t Q : ℝ} {S T : State G} (h : Step a t Q S T) :
    T.originals.card < S.originals.card := by
  cases h with
  | low v _ => exact State.deleteOriginal_measure _ v
  | crowded v _ => exact State.deleteOriginal_measure _ v
  | contract A hA hAO hconn _ _ => exact State.contractOriginals_measure _ A hA hAO hconn

def Terminal (a t Q : ℝ) (S : State G) : Prop := ∀ T : State G, ¬ Step a t Q S T

/-- A genuine finite sequence reaches a state with no applicable operation. -/
theorem exists_terminal (a t Q : ℝ) (S : State G) :
    ∃ T : State G, Relation.ReflTransGen (Step a t Q) S T ∧ Terminal a t Q T := by
  have aux : ∀ n : ℕ, ∀ S : State G, S.originals.card = n →
      ∃ T : State G, Relation.ReflTransGen (Step a t Q) S T ∧ Terminal a t Q T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS
      by_cases hex : ∃ T : State G, Step a t Q S T
      · obtain ⟨T, hT⟩ := hex
        have hmeasure : T.originals.card < n := by rw [← hS]; exact hT.measure_decreases
        obtain ⟨U, hTU, hU⟩ := ih T.originals.card hmeasure T rfl
        exact ⟨U, Relation.ReflTransGen.head hT hTU, hU⟩
      · exact ⟨S, Relation.ReflTransGen.refl, fun T hT => hex ⟨T, hT⟩⟩
  exact aux S.originals.card S rfl

namespace Terminal
variable {a t Q : ℝ} {S : State G} (hS : Terminal a t Q S)
include hS

lemma original_degree (v : S.originals) : a * t ≤ (S.graph.degree (Sum.inr v) : ℝ) := by
  by_contra h
  exact hS _ (Step.low S v (lt_of_not_ge h))

lemma contracted_neighbors (ha : 0 < a) (v : S.originals) :
    ((contractedNeighbors S v).card : ℝ) < (S.graph.degree (Sum.inr v) : ℝ) / a := by
  have hlt : a * (contractedNeighbors S v).card < (S.graph.degree (Sum.inr v) : ℝ) := by
    by_contra h
    exact hS _ (Step.crowded S v (le_of_not_gt h))
  apply (lt_div_iff₀ ha).mpr
  simpa only [mul_comm] using hlt

lemma no_heavy_contraction (A : Finset V) (hA : A.Nonempty) (hAO : A ⊆ S.originals)
    (hAconn : (G.induce (A : Set V)).Connected)
    (hweight : Q ≤ degreeWeight S.graph (S.originalSet A)) :
    a * t * ((A.card : ℝ) - 1) + degreeWeight S.graph (S.originalSet A) / a <
      contractionCost S A hAO hAconn := by
  by_contra h
  exact hS _ (Step.contract S A hA hAO hAconn hweight (le_of_not_gt h))

end Terminal
end HadwigerConstant.Districts.Weighted
