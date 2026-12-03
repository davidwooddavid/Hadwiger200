import HadwigerConstant.Linkage.EndpointCounts

/-! # Exact global counts, including the uniform repair of TW Claim4.3 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

lemma exceptional_indicator_sum (L : Partial G ends bound) (i : Fin k) :
    (∑ j : Fin k, if j ∈ L.exceptionalThree i then 1 else 0) = (L.exceptionalThree i).card := by
  simp

/-- The source's unresolved-endpoint incidence estimate, expressed
without natural subtraction and with the actual exceptional-path count. -/
theorem IsMinimum.endpoint_total (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends)) (i : Fin k) (hi : L.route i = none)
    (v : V) (hv : v ∉ L.vertices) :
    (G.neighborFinset (ends i false) ∩ L.vertices).card +
        (G.neighborFinset (ends i true) ∩ L.vertices).card + 4 ≤
      L.order + 2 * k + (L.exceptionalThree i).card := by
  have hcardi : (L.branch i).card = 2 := by
    have hends : ends i false ≠ ends i true := by
      intro h
      have hb : false = true := congrArg Prod.snd (@hinj (i, false) (i, true) h)
      cases hb
    simp only [branch, hi, routeSupport, Finset.card_pair hends]
  have hsum : (∑ j : Fin k, ((G.neighborFinset (ends i false) ∩ L.branch j).card +
      (G.neighborFinset (ends i true) ∩ L.branch j).card + if j = i then 4 else 0)) ≤
      ∑ j : Fin k, ((L.branch j).card + 2 + if j ∈ L.exceptionalThree i then 1 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      have hself := hL.endpoint_count_self hbound i hi v hv
      simp only [ite_true, if_neg (L.not_exceptionalThree_self i hi), hcardi]
      omega
    · simpa only [if_neg hj, add_zero] using hL.endpoint_count_on_pair hbound hinj i hi j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [L.exceptional_indicator_sum i, ← L.neighbor_count_eq_sum (ends i false),
    ← L.neighbor_count_eq_sum (ends i true), ← L.order_eq_sum] at hsum
  omega

/-- The refined exterior bound retains the saving two from the unresolved
pair. This is the uniform repair of the source's final Claim4.3 count. -/
theorem IsMinimum.refined_exterior_neighbor_bound (hL : L.IsMinimum) (hbound : 2 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends)) (i : Fin k) (hi : L.route i = none)
    (v : V) (hv : v ∉ L.vertices) :
    (G.neighborFinset v ∩ L.vertices).card + (L.exceptionalThree i).card + 2 ≤ 3 * k := by
  have hsum : (∑ j : Fin k, ((G.neighborFinset v ∩ L.branch j).card +
      (if j ∈ L.exceptionalThree i then 1 else 0) + if j = i then 2 else 0)) ≤ ∑ _j : Fin k, 3 := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      have hself := hL.unresolved_neighbors_le_one hbound i hi v hv
      simp only [ite_true, if_neg (L.not_exceptionalThree_self i hi)]
      omega
    · by_cases hexc : j ∈ L.exceptionalThree i
      · have hb := hL.exceptional_neighbors_le_two hbound hinj i hi j hexc v hv
        simp only [if_pos hexc, if_neg hj]
        omega
      · simpa only [if_neg hj, if_neg hexc, add_zero] using hL.branch_neighbors_le_three hbound v hv j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [L.exceptional_indicator_sum i, ← L.neighbor_count_eq_sum v] at hsum
  omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
