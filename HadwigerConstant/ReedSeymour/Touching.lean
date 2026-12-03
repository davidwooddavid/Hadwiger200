import HadwigerConstant.ReedSeymour.Elimination
import HadwigerConstant.Graph.CliqueSubgraph

/-!
# The actual touching pattern of a connected partition

Reed--Seymour(1.5) partitions the original vertex set into connected
pieces. The touching pattern is their literal minor. This module keeps
the original pieces, rather than replacing the minor assertion by an
abstract bound on its clique number.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

abbrev VertexPartition (V : Type u) [Fintype V] [DecidableEq V] :=
  Finpartition (Finset.univ : Finset V)

/-- The source touching pattern has one vertex for each actual part. -/
def touchingGraph (P : Finpartition S) : SimpleGraph P.parts where
  Adj i j := i ≠ j ∧ ∃ x ∈ i.val, ∃ y ∈ j.val, G.Adj x y
  symm.symm := by
    intro i j h
    obtain ⟨hne, x, hx, y, hy, hxy⟩ := h
    exact ⟨hne.symm, y, hy, x, hx, hxy.symm⟩
  loopless.irrefl := by intro i h; exact h.1 rfl

/-- Connected pieces in source(1.5), including their nonemptiness. -/
def ConnectedParts (G : SimpleGraph V) (P : Finpartition S) : Prop :=
  ∀ i : P.parts, (G.induce (i.val : Set V)).Connected

/-- The exact minor model that justifies the source clique bound. -/
def touchingModel (P : Finpartition S) (h : ConnectedParts G P) :
    MinorModel G (touchingGraph (G := G) P) where
  branch i := (i.val : Set V)
  connected := h
  disjoint := by
    intro i j hij
    exact Finset.disjoint_coe.mpr (P.disjoint i.property j.property
      (fun he => hij (Subtype.ext he)))
  adjacent := by
    intro i j hij
    exact hij.2

/-- Every clique in the touching pattern lifts with its original order. -/
theorem touching_clique_card_le (P : Finpartition S) (h : ConnectedParts G P)
    (A : Finset P.parts) (hA : (touchingGraph (G := G) P).IsClique (A : Set P.parts)) :
    A.card ≤ hadwigerNumber G := by
  exact le_hadwigerNumber_of_model G ((touchingModel P h).hasCliqueMinor
    (hasCliqueMinor_of_isNClique ⟨hA, rfl⟩))

/-- Source(1.5) then colours the pattern using at most had(G) colours. -/
theorem touching_colorable (P : Finpartition S) (h : ConnectedParts G P)
    (hE : HasSimplicialElimination (touchingGraph (G := G) P)) :
    (touchingGraph (G := G) P).Colorable (hadwigerNumber G) :=
  colorable_of_simplicial_elimination hE _ (touching_clique_card_le P h)

/-- Finite vertex weight, as in the source weighted egg definition. -/
def vertexWeight (w : V → ℝ) (X : Finset V) : ℝ := ∑ v ∈ X, w v

/-- Exact partition identity, used before the source heaviest-colour argument. -/
theorem sum_part_weights (P : VertexPartition V) (w : V → ℝ) :
    (∑ i : P.parts, vertexWeight w i.val) = ∑ v, w v := by
  rw [Finset.sum_coe_sort P.parts (vertexWeight w)]
  have h := Finset.sum_biUnion P.disjoint (f := w)
  rw [P.biUnion_parts] at h
  exact h.symm

end HadwigerConstant.ReedSeymour
