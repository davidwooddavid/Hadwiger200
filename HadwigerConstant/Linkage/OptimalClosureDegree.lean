import HadwigerConstant.Linkage.Optimal
import HadwigerConstant.Linkage.NeighborTriples
import HadwigerConstant.Linkage.ClosureInvariance
import HadwigerConstant.Graph.ClosedNeighbourhood

/-! # The literal smaller-side closure degree count in TW Claim4.12 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

/-- A third neighbour outside the smaller-side closure would be the
middle vertex of an actual proper flip, and hence would lie in the closure. -/
lemma IsOptimal.branch_outside_closure_le_two (hL : L.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (b : Bool) (hsmall : (L.side i b).card ≤ (L.side i (!b)).card)
    (v : V) (hvS : v ∈ L.side i b) (j : Fin k) :
    ((G.neighborFinset v ∩ L.branch j) \ L.sideClosure i b).card ≤ 2 := by
  have hv : v ∉ L.vertices := L.side_outside i b hvS
  cases hp : L.route j with
  | none =>
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((hL.minimum.unresolved_neighbors_le_one (by omega) j hp v hv).trans (by norm_num))
  | some p =>
    have hA : G.neighborFinset v ∩ L.branch j = p.neighborsOn v := by
      ext x
      rw [branch_some j p hp]
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
        GraphPath.neighborsOn, Finset.mem_filter]
      exact and_comm
    rw [hA]
    by_contra hmany
    have hthree : 3 ≤ ((p.neighborsOn v) \ L.sideClosure i b).card := by omega
    have hthreeAll := hthree.trans (Finset.card_le_card Finset.sdiff_subset)
    have hall : (p.neighborsOn v) \ L.sideClosure i b = p.neighborsOn v :=
      Finset.eq_of_subset_of_card_le Finset.sdiff_subset
        ((hL.minimum.neighborsOn_le_three j p hp v hv).trans hthree)
    obtain ⟨a, ha, hl, hm, hr⟩ := hL.minimum.three_neighbor_positions j p hp v hv hthreeAll
    have hproper := hL.flip_proper hbound hinj horder hdegree b hsmall j p hp v hv a ha hl hm hr hvS
    let K := flip hL.minimum j p hp v hv a ha hl hr
    have hstep : ProperStep i b L K :=
      ProperStep.intro L hL.minimum hL.unresolved j p hp v hv a ha hl hm hr hvS hproper
    have hrelated : Related i L K := by
      apply Relation.ReflTransGen.single
      cases b
      · exact Or.inl hstep
      · exact Or.inr hstep
    have huS : p.walk.getVert (a + 1) ∈ K.side i b :=
      (hL.minimum.flip_sides hbound hinj horder hdegree i hL.unresolved j p hp v hv a ha hl hm hr b).2.mpr hproper
    have huC : p.walk.getVert (a + 1) ∈ L.sideClosure i b :=
      mem_sideClosure.mpr ⟨K, hrelated, huS⟩
    have huN : p.walk.getVert (a + 1) ∈ p.neighborsOn v := by
      letI : DecidableEq V := Classical.decEq V
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.walk.getVert_mem_support _), hm⟩
    have huDiff : p.walk.getVert (a + 1) ∈ (p.neighborsOn v) \ L.sideClosure i b := hall.symm ▸ huN
    exact (Finset.mem_sdiff.mp huDiff).2 huC

lemma neighbor_outside_closure_eq_sum (L : Partial G ends bound) (i : Fin k) (b : Bool) (v : V) :
    ((G.neighborFinset v ∩ L.vertices) \ L.sideClosure i b).card =
      ∑ j, ((G.neighborFinset v ∩ L.branch j) \ L.sideClosure i b).card := by
  have heq : (G.neighborFinset v ∩ L.vertices) \ L.sideClosure i b =
      Finset.univ.biUnion (fun j => (G.neighborFinset v ∩ L.branch j) \ L.sideClosure i b) := by
    ext x
    simp only [vertices, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    aesop
  rw [heq]
  apply Finset.card_biUnion
  intro j _ l _ hjl
  exact (L.disjoint hjl).mono
    (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)
    (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)

/-- The exact source count2(k-1)+1, before subtracting from the ambient
minimum degree. Every residual neighbour already belongs to the closure. -/
theorem IsOptimal.outside_closure_bound (hL : L.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (b : Bool) (hsmall : (L.side i b).card ≤ (L.side i (!b)).card)
    (v : V) (hvS : v ∈ L.side i b) :
    (G.neighborFinset v \ L.sideClosure i b).card + 1 ≤ 2 * k := by
  have hv : v ∉ L.vertices := L.side_outside i b hvS
  have heq : G.neighborFinset v \ L.sideClosure i b =
      (G.neighborFinset v ∩ L.vertices) \ L.sideClosure i b := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hwN, hwC⟩
      refine ⟨⟨hwN, ?_⟩, hwC⟩
      by_contra hwOut
      have hww : w ∈ L.side i b := hL.minimum.side_closed hbound hinj horder hdegree i
        hL.unresolved b v w hvS hwOut ((G.mem_neighborFinset _ _).mp hwN)
      exact hwC (L.side_subset_closure i b hww)
    · tauto
  rw [heq, neighbor_outside_closure_eq_sum]
  have hsum : (∑ j : Fin k,
      (((G.neighborFinset v ∩ L.branch j) \ L.sideClosure i b).card + if j = i then 1 else 0)) ≤
      ∑ _j : Fin k, 2 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hji : j = i
    · subst j
      have hh := (Finset.card_le_card (show (G.neighborFinset v ∩ L.branch i) \ L.sideClosure i b ⊆
        G.neighborFinset v ∩ L.branch i from Finset.sdiff_subset)).trans
        (hL.minimum.unresolved_neighbors_le_one (by omega) i hL.unresolved v hv)
      simp only [ite_true]
      omega
    · simpa only [if_neg hji, add_zero] using
        hL.branch_outside_closure_le_two hbound hinj horder hdegree b hsmall v hvS j
  rw [Finset.sum_add_distrib] at hsum
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm k 2] using hsum

/-- The pointwise degree assertion underlying full Claim4.12. It applies
to every actual vertex of the entire smaller-side closure. -/
theorem IsOptimal.closure_degree_lower (hL : L.IsOptimal i) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (b : Bool) (hsmall : (L.side i b).card ≤ (L.side i (!b)).card)
    (v : V) (hv : v ∈ L.sideClosure i b) :
    3 * k + 1 ≤ (G.neighborFinset v ∩ L.sideClosure i b).card := by
  obtain ⟨K, hLK, hvK⟩ := mem_sideClosure.mp hv
  have hK : K.IsOptimal i := hLK.optimal hL hbound hinj horder hdegree
  have hsmallK : (K.side i b).card ≤ (K.side i (!b)).card := by
    rw [hLK.side_cards hbound hinj horder hdegree b, hLK.side_cards hbound hinj horder hdegree (!b)]
    exact hsmall
  have hout := hK.outside_closure_bound hbound hinj horder hdegree b hsmallK v hvK
  rw [hLK.side_closure_eq hbound hinj horder hdegree b] at hout
  have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (L.sideClosure i b)
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hd := hdegree v
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
