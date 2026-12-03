import HadwigerConstant.NorinSteiner.LinkednessBridge

/-!
# The exact order range of the cited KKY theorem

The general two-range degree theorem implies paper pre:kky. The one
integer boundary n=4k-1 is checked in the smaller-order range. The
additive threshold n+2k<=2delta+3 is equivalent to the paper's ceiling
because delta and k are integers.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u

/-- The exact natural-number form of paper pre:kky. -/
theorem linked_of_half_degree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (horder : 4 * k - 1 ≤ Fintype.card V)
    (hdegree : Fintype.card V + 2 * k ≤ 2 * G.minDegree + 3) : Linked G k := by
  apply NorinSteiner.degreeLinkedStatement V G k hk (by omega)
  · exact fun _ => hdegree
  · intro hsmall
    omega

/-- The same statement with the literal real ceiling from pre:kky. -/
theorem linked_of_ceiling_half_degree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (horder : 4 * k - 1 ≤ Fintype.card V)
    (hdegree : ⌈((Fintype.card V : ℝ) - 3) / 2⌉₊ + k ≤ G.minDegree) : Linked G k := by
  apply linked_of_half_degree G k hk horder
  have hceil := Nat.le_ceil (((Fintype.card V : ℝ) - 3) / 2)
  have hdegreeR : (⌈((Fintype.card V : ℝ) - 3) / 2⌉₊ : ℝ) + k ≤ G.minDegree := by
    exact_mod_cast hdegree
  have hreal : (Fintype.card V : ℝ) + 2 * k ≤ 2 * G.minDegree + 3 := by
    linarith
  exact_mod_cast hreal

/-- The equivalent all-vertex formulation avoids a chosen vertex of
minimum degree when working inside nested induced subgraphs. -/
theorem linked_of_half_degree_forall {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (horder : 4 * k - 1 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + 2 * k ≤ 2 * G.degree v + 3) : Linked G k := by
  classical
  have hn : 0 < Fintype.card V := by omega
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  apply linked_of_half_degree G k hk horder
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hd := hdegree v
  simpa only [hv] using hd

end HadwigerConstant.Graph
