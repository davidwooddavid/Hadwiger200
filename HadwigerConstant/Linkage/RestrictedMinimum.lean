import HadwigerConstant.Linkage.RestrictedOrder
import HadwigerConstant.Linkage.DegreeLinkedInput
import HadwigerConstant.Graph.ClosedNeighbourhood
import HadwigerConstant.Districts.InducedCounts

/-! # The actual minimum-degree closure vertex and TW Claim4.20 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- Choose an actual minimum-degree vertex of the restricted closure,
and then an actual protected-related linkage whose T-side contains it.
The resulting degree count is exactly the one used for xi_3. -/
theorem IsOptimal.exists_minimum_restricted_witness (hL : L.IsOptimal i) (hupper : bound ≤ 5)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ L.side i true) (hAc : A.card ≤ 2) :
    ∃ (K : Partial G ends bound) (v : V), ModuloRelated i A L K ∧ v ∈ K.side i true \ A ∧
      3 * k ≤ (G.induce (L.restrictedClosure i A : Set V)).minDegree +
        (K.treacherousNeighbors i v \ L.restrictedClosure i A).card + 1 := by
  let R := L.restrictedClosure i A
  have hRcard : 3 * k ≤ R.card := hL.restricted_card_lower hupper hbound hinj horder hdegree hA hAc
  have hk : 0 < k := by have := i.isLt; omega
  have hRnon : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v0, hv0⟩ := hRnon
  letI : Nonempty (R : Set V) := ⟨⟨v0, hv0⟩⟩
  obtain ⟨v, hvmin⟩ := (G.induce (R : Set V)).exists_minimal_degree_vertex
  obtain ⟨K, hLK, hvK⟩ := mem_restrictedClosure.mp v.property
  have hKmin : K.IsMinimum := hLK.forget.target_minimum hL.minimum
  have hiK : K.route i = none := hLK.forget.target_unresolved hL.unresolved
  have hAK : A ⊆ K.side i true := hLK.preserve_protected_side hA hbound hinj horder hdegree
  have hReq : K.restrictedClosure i A = R := hLK.restricted_closure_eq hbound hinj horder hdegree
  have hvR : v.val ∈ K.restrictedClosure i A := hReq.symm ▸ v.property
  have hvOut : v.val ∉ K.vertices := K.side_outside i true (Finset.mem_sdiff.mp hvK).1
  have hd := hKmin.restricted_degree_count hiK hbound hinj horder hdegree hAK v.val hvR hvOut
  rw [hReq] at hd
  have hdeg : (G.induce (R : Set V)).degree v = (G.neighborFinset v.val ∩ R).card :=
    Graph.degree_induce_finset G R v
  refine ⟨K, v.val, hLK, hvK, ?_⟩
  change 3 * k ≤ (G.induce (R : Set V)).minDegree + (K.treacherousNeighbors i v.val \ R).card + 1
  rw [hvmin, hdeg]
  omega

/-- Full Claim4.20 with the exact external degree-linkage input explicit.
The protected set can have at most two vertices. -/
theorem IsOptimal.restricted_large_or_linked (hL : L.IsOptimal i)
    (hcriterion : DegreeLinkedStatement.{u}) (hk : 2 ≤ k) (hupper : bound ≤ 5)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ L.side i true) (hAc : A.card ≤ 2)
    (hsmall : (L.restrictedClosure i A).card < 4 * k) :
    ∃ (K : Partial G ends bound) (v : V), ModuloRelated i A L K ∧ v ∈ K.side i true \ A ∧
      (4 * k + 3 ≤ (L.restrictedClosure i A).card +
        3 * (K.treacherousNeighbors i v \ L.restrictedClosure i A).card ∨
        Linked (G.induce (L.restrictedClosure i A : Set V)) k) := by
  obtain ⟨K, v, hLK, hvK, hd⟩ := hL.exists_minimum_restricted_witness hupper hbound hinj horder hdegree hA hAc
  refine ⟨K, v, hLK, hvK, ?_⟩
  by_cases hlarge : 4 * k + 3 ≤ (L.restrictedClosure i A).card +
      3 * (K.treacherousNeighbors i v \ L.restrictedClosure i A).card
  · exact Or.inl hlarge
  right
  let R := L.restrictedClosure i A
  have hRcard : 3 * k ≤ R.card := hL.restricted_card_lower hupper hbound hinj horder hdegree hA hAc
  have hn : 3 * k ≤ Fintype.card (R : Set V) := by
    rw [Districts.Mader.card_induced_finset]
    exact hRcard
  apply hcriterion (R : Set V) (G.induce (R : Set V)) k hk hn
  · intro h
    rw [Districts.Mader.card_induced_finset] at h
    exact (not_le_of_gt hsmall h).elim
  · intro _
    have hc : Fintype.card (R : Set V) = R.card := Districts.Mader.card_induced_finset R
    have hh : Fintype.card (R : Set V) + 5 * k ≤ 3 * (G.induce (R : Set V)).minDegree + 5 := by
      change 3 * k ≤ (G.induce (R : Set V)).minDegree + (K.treacherousNeighbors i v \ R).card + 1 at hd
      change ¬ (4 * k + 3 ≤ R.card + 3 * (K.treacherousNeighbors i v \ R).card) at hlarge
      omega
    convert hh using 1
    congr 2

end HadwigerConstant.Linkage.ThomasWollan.Partial
