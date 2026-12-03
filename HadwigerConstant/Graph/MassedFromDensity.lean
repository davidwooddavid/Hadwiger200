import HadwigerConstant.Graph.Massed
import HadwigerConstant.Districts.InducedCounts

/-!
# The massed pair supplied by the density hypothesis in Lemma8.7

The prescribed roots and pair ends form a nonempty set X with |X|<=lambda.
The global edge bound then gives strict first mass after excluding edges
inside X. Connectivity makes every relevant second-mass separation
impossible. These are the exact two checks used before root replacement.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The exact density-to-massed verification in8.7. Strictness follows
from nonempty roots and lambda>=|X|, including the equality case. -/
theorem massed_of_edge_count {k : ℕ} (hG : VertexConnected G k)
    (X : Finset V) (hX : X.Nonempty) (hsize : X.card ≤ k)
    (mass : ℝ) (hmass : (X.card : ℝ) ≤ mass)
    (hedges : mass * (Fintype.card V : ℝ) ≤ (edgeCount G : ℝ)) :
    Massed G X mass := by
  constructor
  · have hcount := rho_add_induced_compl G Xᶜ
    rw [compl_compl] at hcount
    have hcountR : (rho G Xᶜ : ℝ) + (edgeCount (G.induce (X : Set V)) : ℝ) =
        (edgeCount G : ℝ) := by exact_mod_cast hcount
    have hcomplete := Districts.Mader.edgeCount_le_complete (G.induce (X : Set V))
    rw [Districts.Mader.card_induced_finset] at hcomplete
    have hcard := Finset.card_compl X
    have hcardR : (Xᶜ.card : ℝ) + (X.card : ℝ) = (Fintype.card V : ℝ) := by
      have hle := Finset.card_le_univ X
      exact_mod_cast (show Xᶜ.card + X.card = Fintype.card V by omega)
    have hxpos : (0 : ℝ) < X.card := by exact_mod_cast Finset.card_pos.mpr hX
    have hmul : 0 ≤ (mass - (X.card : ℝ)) * (X.card : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hmass) hxpos.le
    nlinarith
  · intro T hT _ horder
    have hlarge := T.order_ge_of_vertexConnected hG hT
    have hsmall := horder.trans_le hsize
    exact (not_lt_of_ge hlarge hsmall).elim

end HadwigerConstant.Graph
