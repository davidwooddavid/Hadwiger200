import HadwigerConstant.Linkage.NoBothConclusion
import HadwigerConstant.Graph.LinkedIso

/-! # The full own proof of Thomas--Wollan Theorem1.6

The exact external degree-linkage theorem cited there as Theorem4.1 is
an explicit input. Every partial-linkage, exchange, closure, extremal
choice and final count in the Thomas--Wollan proof is proved here.
-/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Source Theorem1.6, following its actual bounded partial-linkage proof.
The induced subgraph returned is an actual k-linked subgraph of G. -/
theorem ten_k_linked_subgraph [Nonempty V] (hcriterion : DegreeLinkedStatement.{u})
    (k : ℕ) (hk : 2 ≤ k) (horder : Fintype.card V ≤ 10 * k)
    (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) k := by
  by_cases hlinked : Linked G k
  · refine ⟨Finset.univ, ?_⟩
    let e : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
      { toEquiv :=
          { toFun := fun v => ⟨v, Finset.mem_univ v⟩
            invFun := Subtype.val
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    exact hlinked.iso e
  have hn : 2 * k ≤ Fintype.card V := by
    let v : V := Classical.choice inferInstance
    have hd := hdegree v
    have hlt := G.degree_lt_card_verts v
    omega
  have hex : ∃ ends : Fin k → Bool → V, Function.Injective (Function.uncurry ends) ∧
      ¬ Nonempty (Graph.Linkage G ends) := by
    by_contra h
    apply hlinked
    refine ⟨hn, ?_⟩
    intro ends hinj
    by_contra hbad
    exact h ⟨ends, hinj, hbad⟩
  obtain ⟨ends, hinj, hbad⟩ := hex
  obtain ⟨L, hL⟩ := Partial.exists_minimum (G := G) (bound := 5) hinj
  by_cases hNoBoth : Partial.NoBothSides G ends 5
  · exact hNoBoth.exists_linked_induced hL hcriterion hk (by decide) (by decide) hinj horder hdegree hbad
  · have hwitness : ∃ (K : Partial G ends 5) (i : Fin k), K.IsMinimum ∧ K.route i = none ∧
        (K.side i false).Nonempty ∧ (K.side i true).Nonempty := by
      by_contra h
      exact hNoBoth h
    obtain ⟨K, i, hK, hi, hS, hT⟩ := hwitness
    have hpositive : 0 < K.sideMinimum i := lt_min (Finset.card_pos.mpr hS) (Finset.card_pos.mpr hT)
    obtain ⟨J, j, hJ⟩ := Partial.exists_optimal ⟨K, i, hK, hi, hpositive⟩
    exact hJ.exists_linked_induced_unoriented hcriterion hk (by decide) (by decide) hinj horder hdegree

/-- The source's literal minimum-degree formulation, including its
nonempty-graph consequence rather than adding it as a hidden hypothesis. -/
theorem ten_k_linked_subgraph_of_minDegree (hcriterion : DegreeLinkedStatement.{u})
    (k : ℕ) (hk : 2 ≤ k) (horder : Fintype.card V ≤ 10 * k) (hdegree : 5 * k ≤ G.minDegree) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) k := by
  cases isEmpty_or_nonempty V
  · have hz : G.minDegree = 0 := by simp
    omega
  · exact ten_k_linked_subgraph G hcriterion k hk horder (fun v => hdegree.trans (G.minDegree_le_degree v))

end HadwigerConstant.Linkage.ThomasWollan
