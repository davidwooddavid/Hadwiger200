import HadwigerConstant.Linkage.RestrictedClosureDynamics
import HadwigerConstant.Linkage.NeighborTriples

/-! # The literal restricted-closure degree count in TW Claim4.13 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

noncomputable def treacherousNeighbors (L : Partial G ends bound) (i : Fin k) (v : V) : Finset V :=
  Finset.univ.filter (fun u => L.Treacherous i u v)

lemma mem_treacherousNeighbors {u v : V} : u ∈ L.treacherousNeighbors i v ↔ L.Treacherous i u v := by
  simp only [treacherousNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

lemma neighbor_sdiff_sum (L : Partial G ends bound) (v : V) (X : Finset V) :
    ((G.neighborFinset v ∩ L.vertices) \ X).card =
      ∑ j, ((G.neighborFinset v ∩ L.branch j) \ X).card := by
  have heq : (G.neighborFinset v ∩ L.vertices) \ X =
      Finset.univ.biUnion (fun j => (G.neighborFinset v ∩ L.branch j) \ X) := by
    ext x
    simp only [vertices, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    aesop
  rw [heq]
  apply Finset.card_biUnion
  intro j _ l _ hjl
  exact (L.disjoint hjl).mono
    (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)
    (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)

lemma IsMinimum.branch_outside_restricted_nontr_le_two (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ L.side i true) (v : V)
    (hvR : v ∈ L.restrictedClosure i A) (hv : v ∉ L.vertices) (j : Fin k) :
    ((G.neighborFinset v ∩ L.branch j) \
      (L.restrictedClosure i A ∪ L.treacherousNeighbors i v)).card ≤ 2 := by
  cases hp : L.route j with
  | none =>
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((hL.unresolved_neighbors_le_one (by omega) j hp v hv).trans (by norm_num))
  | some p =>
    have hAeq : G.neighborFinset v ∩ L.branch j = p.neighborsOn v := by
      ext x
      rw [branch_some j p hp]
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
        GraphPath.neighborsOn, Finset.mem_filter]
      exact and_comm
    rw [hAeq]
    by_contra hmany
    have hthree : 3 ≤ ((p.neighborsOn v) \
        (L.restrictedClosure i A ∪ L.treacherousNeighbors i v)).card := by omega
    have hthreeAll := hthree.trans (Finset.card_le_card Finset.sdiff_subset)
    have hall : (p.neighborsOn v) \ (L.restrictedClosure i A ∪ L.treacherousNeighbors i v) = p.neighborsOn v :=
      Finset.eq_of_subset_of_card_le Finset.sdiff_subset ((hL.neighborsOn_le_three j p hp v hv).trans hthree)
    obtain ⟨a, ha, hl, hm, hr⟩ := hL.three_neighbor_positions j p hp v hv hthreeAll
    have huN : p.walk.getVert (a + 1) ∈ p.neighborsOn v := by
      letI : DecidableEq V := Classical.decEq V
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.walk.getVert_mem_support _), hm⟩
    have huNot := (Finset.mem_sdiff.mp (hall.symm ▸ huN)).2
    have huR : p.walk.getVert (a + 1) ∉ L.restrictedClosure i A := fun h => huNot (Finset.mem_union_left _ h)
    have htr := hL.missing_middle_treacherous hi hbound hinj horder hdegree hA v hvR hv j p hp a ha hl hm hr huR
    exact huNot (Finset.mem_union_right _ (mem_treacherousNeighbors.mpr htr))

lemma IsMinimum.restricted_nontr_inside_bound (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ L.side i true) (v : V)
    (hvR : v ∈ L.restrictedClosure i A) (hv : v ∉ L.vertices) :
    ((G.neighborFinset v ∩ L.vertices) \
      (L.restrictedClosure i A ∪ L.treacherousNeighbors i v)).card + 1 ≤ 2 * k := by
  rw [neighbor_sdiff_sum]
  have hsum : (∑ j : Fin k,
      (((G.neighborFinset v ∩ L.branch j) \
        (L.restrictedClosure i A ∪ L.treacherousNeighbors i v)).card + if j = i then 1 else 0)) ≤
      ∑ _j : Fin k, 2 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hji : j = i
    · subst j
      have hh := (Finset.card_le_card (show (G.neighborFinset v ∩ L.branch i) \
        (L.restrictedClosure i A ∪ L.treacherousNeighbors i v) ⊆
        G.neighborFinset v ∩ L.branch i from Finset.sdiff_subset)).trans
        (hL.unresolved_neighbors_le_one (by omega) i hi v hv)
      simp only [ite_true]
      omega
    · simpa only [if_neg hji, add_zero] using
        hL.branch_outside_restricted_nontr_le_two hi hbound hinj horder hdegree hA v hvR hv j
  rw [Finset.sum_add_distrib] at hsum
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm k 2] using hsum

/-- Full own counting argument in Claim4.13, with an arbitrary protected
set. For two protected vertices this is d_R(v)+xi≥3k-1. -/
theorem IsMinimum.restricted_degree_count (hL : L.IsMinimum) (hi : L.route i = none)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ L.side i true) (v : V)
    (hvR : v ∈ L.restrictedClosure i A) (hv : v ∉ L.vertices) :
    3 * k + 1 ≤ (G.neighborFinset v ∩ L.restrictedClosure i A).card +
      (L.treacherousNeighbors i v \ L.restrictedClosure i A).card + A.card := by
  let R := L.restrictedClosure i A
  let T := L.treacherousNeighbors i v
  let X := R ∪ T
  have hvT := hL.restricted_exterior_in_T hi hbound hinj horder hdegree hvR hv
  have hin := hL.restricted_nontr_inside_bound hi hbound hinj horder hdegree hA v hvR hv
  have hsub : G.neighborFinset v \ X ⊆ ((G.neighborFinset v ∩ L.vertices) \ X) ∪ A := by
    intro w hw
    obtain ⟨hwN, hwX⟩ := Finset.mem_sdiff.mp hw
    by_cases hwL : w ∈ L.vertices
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hwN, hwL⟩, hwX⟩)
    · have hwT : w ∈ L.side i true := hL.side_closed hbound hinj horder hdegree i hi true v w hvT hwL
        ((G.mem_neighborFinset _ _).mp hwN)
      by_cases hwA : w ∈ A
      · exact Finset.mem_union_right _ hwA
      · have hwR : w ∈ R := L.side_sdiff_subset_restrictedClosure i A (Finset.mem_sdiff.mpr ⟨hwT, hwA⟩)
        exact (hwX (Finset.mem_union_left _ hwR)).elim
  have hcardX : (G.neighborFinset v \ X).card ≤ ((G.neighborFinset v ∩ L.vertices) \ X).card + A.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hsubR : G.neighborFinset v \ R ⊆ (G.neighborFinset v \ X) ∪ (T \ R) := by
    intro w hw
    obtain ⟨hwN, hwR⟩ := Finset.mem_sdiff.mp hw
    by_cases hwT : w ∈ T
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwT, hwR⟩)
    · apply Finset.mem_union_left
      exact Finset.mem_sdiff.mpr ⟨hwN, fun h => (Finset.mem_union.mp h).elim hwR hwT⟩
  have hcardR : (G.neighborFinset v \ R).card ≤ (G.neighborFinset v \ X).card + (T \ R).card :=
    (Finset.card_le_card hsubR).trans (Finset.card_union_le _ _)
  have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset v) R
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hd := hdegree v
  change ((G.neighborFinset v ∩ L.vertices) \ X).card + 1 ≤ 2 * k at hin
  change 3 * k + 1 ≤ (G.neighborFinset v ∩ R).card + (T \ R).card + A.card
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
