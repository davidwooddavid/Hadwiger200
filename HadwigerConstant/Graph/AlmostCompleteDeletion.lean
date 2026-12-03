import HadwigerConstant.Graph.VertexDeletionBounds
import HadwigerConstant.Graph.DegreeLinkedCorollary

/-!
# Deletion properties of the nearly complete side in Lemma8.8

A uniform bound on non-neighbours survives vertex deletion. The
remaining order then gives quadratic edge density or the precise KKY
degree threshold, according to the size of the deleted set.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem degree_add_missing_eq (A : Finset V) (x : (A : Set V)) :
    (G.induce (A : Set V)).degree x + (A \ G.neighborFinset x.val).card = A.card := by
  rw [degree_induce_finset]
  have h := Finset.card_sdiff_add_card_inter A (G.neighborFinset x.val)
  rw [Finset.inter_comm A (G.neighborFinset x.val)] at h
  omega

/-- The non-neighbour deficit includes the vertex itself and is
therefore one unit stronger than the degree bound used in the paper. -/
theorem degree_bound_of_missing (A : Finset V) (k : ℕ)
    (hmissing : ∀ x ∈ A, (A \ G.neighborFinset x).card + 1 ≤ k) :
    ∀ x : (A : Set V), A.card + 1 ≤ (G.induce (A : Set V)).degree x + k := by
  intro x
  have hm := hmissing x.val x.property
  have he := degree_add_missing_eq G A x
  omega

/-- The same additive degree deficit holds after every vertex deletion. -/
theorem nearly_complete_delete (k : ℕ)
    (hdegree : ∀ v, Fintype.card V ≤ G.degree v + k)
    (S : Finset V) :
    ∀ x : ((Sᶜ : Finset V) : Set V),
      Fintype.card ((Sᶜ : Finset V) : Set V) ≤
        (G.induce ((Sᶜ : Finset V) : Set V)).degree x + k := by
  intro x
  have hd := degree_le_delete_add G S x
  have hold := hdegree x.val
  have hcard : Fintype.card ((Sᶜ : Finset V) : Set V) + S.card = Fintype.card V := by
    rw [Districts.Mader.card_induced_finset]
    have hle := Finset.card_le_univ S
    rw [Finset.card_compl]
    omega
  omega

/-- The quadratic density implication used for(J1) in Case2. -/
theorem quadratic_density_of_nearly_complete (k : ℕ)
    (hdegree : ∀ v, Fintype.card V ≤ G.degree v + k)
    (hlarge : 50 * k ≤ 49 * Fintype.card V) :
    (1 / 100 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ (edgeCount G : ℝ) := by
  have hlargeR : 50 * (k : ℝ) ≤ 49 * Fintype.card V := by exact_mod_cast hlarge
  have hd : ∀ v, (1 / 50 : ℝ) * Fintype.card V ≤ (G.degree v : ℝ) := by
    intro v
    have hdegreeR : (Fintype.card V : ℝ) ≤ G.degree v + k := by exact_mod_cast hdegree v
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hd v)
  have hhand : (∑ v, (G.degree v : ℝ)) = 2 * edgeCount G := by
    exact_mod_cast sum_degrees_eq_twice_edgeCount G
  rw [hhand] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  nlinarith only [hsum]

/-- The exact KKY input proves(J2) after the prescribed deletion. -/
theorem linked_after_delete_nearly_complete (k m p : ℕ) (hm : 2 ≤ m)
    (hdegree : ∀ v, Fintype.card V ≤ G.degree v + k)
    (horder : 4 * m + p ≤ Fintype.card V)
    (hhalf : 2 * k + 2 * m + p ≤ Fintype.card V + 3)
    (S : Finset V) (hS : S.card = p) :
    Linked (G.induce ((Sᶜ : Finset V) : Set V)) m := by
  classical
  let H := G.induce ((Sᶜ : Finset V) : Set V)
  have hcard : Fintype.card ((Sᶜ : Finset V) : Set V) + p = Fintype.card V := by
    rw [Districts.Mader.card_induced_finset, ← hS]
    have hle := Finset.card_le_univ S
    rw [Finset.card_compl]
    omega
  apply linked_of_half_degree_forall H m hm (by omega)
  intro x
  have hd := nearly_complete_delete G k hdegree S x
  dsimp only [H]
  simp only [degree_eq_nat_card_neighborSet] at hd ⊢
  omega

end HadwigerConstant.Graph
