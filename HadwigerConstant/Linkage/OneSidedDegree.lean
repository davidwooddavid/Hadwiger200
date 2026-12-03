import HadwigerConstant.Linkage.HeavyPath
import HadwigerConstant.Linkage.ClosureInvariance
import HadwigerConstant.Linkage.RestrictedDegree

/-! # The literal seven-k/2 closure degree in TW Claim4.10 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma NoBothSides.branch_outside_T_closure_le_two (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (v : V) (hvT : v ∈ L.side i true) (j : Fin k) :
    ((G.neighborFinset v ∩ L.branch j) \ L.sideClosure i true).card ≤ 2 := by
  have hv : v ∉ L.vertices := L.side_outside i true hvT
  cases hp : L.route j with
  | none =>
    exact (Finset.card_le_card Finset.sdiff_subset).trans
      ((hL.unresolved_neighbors_le_one (by omega) j hp v hv).trans (by norm_num))
  | some p =>
    have hA : G.neighborFinset v ∩ L.branch j = p.neighborsOn v := by
      ext x
      rw [branch_some j p hp]
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, List.mem_toFinset,
        GraphPath.neighborsOn, Finset.mem_filter]
      exact and_comm
    rw [hA]
    by_contra hmany
    have hthree : 3 ≤ ((p.neighborsOn v) \ L.sideClosure i true).card := by omega
    have hthreeAll := hthree.trans (Finset.card_le_card Finset.sdiff_subset)
    have hall : (p.neighborsOn v) \ L.sideClosure i true = p.neighborsOn v :=
      Finset.eq_of_subset_of_card_le Finset.sdiff_subset ((hL.neighborsOn_le_three j p hp v hv).trans hthree)
    obtain ⟨a, ha, hl, hm, hr⟩ := hL.three_neighbor_positions j p hp v hv hthreeAll
    have hproper := hNoBoth.T_flip_proper hL hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr hvT
    let K := flip hL j p hp v hv a ha hl hr
    have hstep : ProperStep i true L K := ProperStep.intro L hL hi j p hp v hv a ha hl hm hr hvT hproper
    have hrelated : Related i L K := Relation.ReflTransGen.single (Or.inr hstep)
    have huT : p.walk.getVert (a + 1) ∈ K.side i true :=
      (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr true).2.mpr hproper
    have huC : p.walk.getVert (a + 1) ∈ L.sideClosure i true := mem_sideClosure.mpr ⟨K, hrelated, huT⟩
    have huN : p.walk.getVert (a + 1) ∈ p.neighborsOn v := by
      letI : DecidableEq V := Classical.decEq V
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (p.walk.getVert_mem_support _), hm⟩
    exact (Finset.mem_sdiff.mp (hall.symm ▸ huN)).2 huC

omit [Fintype V] in
lemma branch_card_le_six (L : Partial G ends bound) (hupper : bound ≤ 5) (j : Fin k) :
    (L.branch j).card ≤ 6 := by
  cases hp : L.route j with
  | none =>
    simp only [branch, hp, routeSupport]
    exact (Finset.card_insert_le _ _).trans (by simp)
  | some p =>
    rw [branch_some j p hp, List.toFinset_card_of_nodup p.simple.support_nodup,
      SimpleGraph.Walk.length_support]
    change p.length + 1 ≤ 6
    have := L.length j p hp
    omega

lemma empty_S_neighbors_inside (L : Partial G ends bound) (i : Fin k) (hS : L.side i false = ∅) :
    G.neighborFinset (ends i false) ⊆ L.vertices := by
  intro v hv
  by_contra hvOut
  have hvFirst : v ∈ L.firstNeighbors i false := Finset.mem_sdiff.mpr ⟨hv, hvOut⟩
  have hvS := L.firstNeighbors_subset_side i false hvFirst
  rw [hS] at hvS
  exact Finset.notMem_empty v hvS

/-- Full source non-heavy degree count. Heavy paths force at least k/2
of the one-neighbour savings, giving doubled induced degree at least7k. -/
theorem NoBothSides.T_closure_degree_lower (hNoBoth : NoBothSides G ends bound)
    (hL : L.IsMinimum) (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none) (hS : L.side i false = ∅)
    (v : V) (hvT : v ∈ L.side i true) :
    7 * k ≤ 2 * (G.neighborFinset v ∩ L.sideClosure i true).card := by
  let good : Finset (Fin k) := Finset.univ.filter
    (fun j => 5 ≤ (G.neighborFinset (ends i false) ∩ L.branch j).card)
  have hgood (j : Fin k) : j ∈ good ↔ 5 ≤ (G.neighborFinset (ends i false) ∩ L.branch j).card := by
    simp only [good, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsbranch (j : Fin k) : (G.neighborFinset (ends i false) ∩ L.branch j).card ≤
      4 + if j ∈ good then 2 else 0 := by
    by_cases hj : j ∈ good
    · have hcard := (Finset.card_le_card (show G.neighborFinset (ends i false) ∩ L.branch j ⊆ L.branch j from Finset.inter_subset_right)).trans
        (L.branch_card_le_six hupper j)
      simp only [if_pos hj]
      omega
    · have hnot := mt (hgood j).mpr hj
      simp only [if_neg hj]
      omega
  have hssum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hsbranch j)
  rw [Finset.sum_add_distrib] at hssum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm k 4] at hssum
  have hsgood : (∑ j : Fin k, if j ∈ good then 2 else 0) = 2 * good.card := by simp [mul_comm]
  rw [hsgood, ← L.neighbor_count_eq_sum] at hssum
  have hsinter : G.neighborFinset (ends i false) ∩ L.vertices = G.neighborFinset (ends i false) :=
    Finset.inter_eq_left.mpr (empty_S_neighbors_inside L i hS)
  rw [hsinter, G.card_neighborFinset_eq_degree] at hssum
  have hdsi := hdegree (ends i false)
  have hg : k ≤ 2 * good.card := by omega
  have hvbranch (j : Fin k) : ((G.neighborFinset v ∩ L.branch j) \ L.sideClosure i true).card +
      (if j ∈ good then 1 else 0) ≤ 2 := by
    by_cases hj : j ∈ good
    · have hh := (Finset.card_le_card (show (G.neighborFinset v ∩ L.branch j) \ L.sideClosure i true ⊆
        G.neighborFinset v ∩ L.branch j from Finset.sdiff_subset)).trans
        (hNoBoth.heavy_path_neighbor_bound hL hupper hbound hinj horder hdegree i hi hS v hvT j ((hgood j).mp hj))
      simp only [if_pos hj]
      omega
    · simpa only [if_neg hj, add_zero] using
        hNoBoth.branch_outside_T_closure_le_two hL hbound hinj horder hdegree i hi v hvT j
  have hvsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hvbranch j)
  rw [Finset.sum_add_distrib] at hvsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Finset.sum_boole, mul_comm k 2] at hvsum
  have hgoodFilter : (Finset.univ.filter (fun j : Fin k => j ∈ good)) = good := by ext j; simp
  rw [hgoodFilter, ← neighbor_sdiff_sum L v (L.sideClosure i true)] at hvsum
  have heq : G.neighborFinset v \ L.sideClosure i true =
      (G.neighborFinset v ∩ L.vertices) \ L.sideClosure i true := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hwN, hwC⟩
      refine ⟨⟨hwN, ?_⟩, hwC⟩
      by_contra hwOut
      have hwT := hL.side_closed hbound hinj horder hdegree i hi true v w hvT hwOut ((G.mem_neighborFinset _ _).mp hwN)
      exact hwC (L.side_subset_closure i true hwT)
    · tauto
  rw [← heq] at hvsum
  have hvbound : (G.neighborFinset v \ L.sideClosure i true).card + good.card ≤ 2 * k := by
    simpa using hvsum
  have hsplit := Finset.card_sdiff_add_card_inter (G.neighborFinset v) (L.sideClosure i true)
  rw [G.card_neighborFinset_eq_degree] at hsplit
  have hdv := hdegree v
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
