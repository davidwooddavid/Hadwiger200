import HadwigerConstant.Linkage.OptimalClosureDegree
import HadwigerConstant.Linkage.DegreeLinkedInput
import HadwigerConstant.Districts.InducedCounts

/-! # The complete smaller-side alternative in TW Claim4.12 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- Full Claim4.12, with the precise external degree-linkage theorem
explicit. Its own closure construction and degree count are proved. -/
theorem IsOptimal.closure_large_or_linked (hL : L.IsOptimal i)
    (hcriterion : DegreeLinkedStatement.{u}) (hk : 2 ≤ k) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (b : Bool) (hsmall : (L.side i b).card ≤ (L.side i (!b)).card) :
    4 * k ≤ (L.sideClosure i b).card ∨ Linked (G.induce (L.sideClosure i b : Set V)) k := by
  by_cases hlarge : 4 * k ≤ (L.sideClosure i b).card
  · exact Or.inl hlarge
  right
  let A := L.sideClosure i b
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hL.side_positive b)
  have hvA : v ∈ A := L.side_subset_closure i b hv
  letI : Nonempty (A : Set V) := ⟨⟨v, hvA⟩⟩
  have hd : 3 * k + 1 ≤ (G.induce (A : Set V)).minDegree := by
    apply SimpleGraph.le_minDegree_of_forall_le_degree
    intro x
    rw [Graph.degree_induce_finset]
    exact hL.closure_degree_lower hbound hinj horder hdegree b hsmall x.val x.property
  have hn : 3 * k ≤ Fintype.card (A : Set V) := by
    have hlt := (G.induce (A : Set V)).degree_lt_card_verts ⟨v, hvA⟩
    have hle := (G.induce (A : Set V)).minDegree_le_degree ⟨v, hvA⟩
    omega
  apply hcriterion (A : Set V) (G.induce (A : Set V)) k hk hn
  · intro h
    rw [Districts.Mader.card_induced_finset] at h
    exact (hlarge h).elim
  · intro _
    have hnsmall : Fintype.card (A : Set V) < 4 * k := by
      rw [Districts.Mader.card_induced_finset]
      exact Nat.lt_of_not_ge hlarge
    have hh : Fintype.card (A : Set V) + 5 * k ≤ 3 * (G.induce (A : Set V)).minDegree + 5 := by omega
    convert hh using 1
    congr 2

end HadwigerConstant.Linkage.ThomasWollan.Partial
