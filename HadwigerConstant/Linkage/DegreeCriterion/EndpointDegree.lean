import HadwigerConstant.Linkage.DegreeCriterion.BadEndpointWitness

/-! # The exact degree-sum contradiction completing KKY Lemma3.2 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The unused bad terminal in the injection target supplies the fourth
missing incidence. This is the exact degree-sum bound used in Lemma3.2. -/
lemma degree_sum_of_missed_terminal_injection (X : Finset V) (s t z : V)
    (hs : s ∈ X) (ht : t ∈ X) (hst : s ≠ t) (hstAdj : ¬ G.Adj s t)
    (hz : z ∉ X) (hszAdj : ¬ G.Adj s z)
    (hinj : (G.neighborFinset s \ X).card ≤ ((X \ G.neighborFinset z).erase s).card) :
    G.degree s + G.degree z + 4 ≤ Fintype.card V + X.card := by
  have hsMiss : s ∈ X \ G.neighborFinset z := Finset.mem_sdiff.mpr
    ⟨hs, fun h => hszAdj ((G.mem_neighborFinset _ _).mp h).symm⟩
  have hErase := Finset.card_erase_add_one hsMiss
  have hSplitS := Finset.card_sdiff_add_card_inter (G.neighborFinset s) X
  have hSplitZ := Finset.card_sdiff_add_card_inter (G.neighborFinset z) X
  have hSplitMiss := Finset.card_sdiff_add_card_inter X (G.neighborFinset z)
  rw [Finset.inter_comm X (G.neighborFinset z)] at hSplitMiss
  rw [G.card_neighborFinset_eq_degree] at hSplitS hSplitZ
  have hDisjS : Disjoint (G.neighborFinset s ∩ X) ({s, t} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxEnd
    have hAdj : G.Adj s x := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1
    rcases Finset.mem_insert.mp hxEnd with he | he
    · exact hAdj.ne he.symm
    · exact hstAdj ((Finset.mem_singleton.mp he) ▸ hAdj)
  have hSubS : (G.neighborFinset s ∩ X) ∪ {s, t} ⊆ X :=
    Finset.union_subset Finset.inter_subset_right (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨hs, ht⟩)
  have hCountS := Finset.card_le_card hSubS
  rw [Finset.card_union_of_disjoint hDisjS, Finset.card_pair hst] at hCountS
  have hDisjZ : Disjoint (G.neighborFinset z \ X) ({z} : Finset V) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxz
    have hAdj := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hx).1
    exact hAdj.ne (Finset.mem_singleton.mp hxz).symm
  have hSubZ : (G.neighborFinset z \ X) ∪ {z} ⊆ Finset.univ \ X := by
    intro x hx
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_sdiff.mp hx).2
    · exact (Finset.mem_singleton.mp hx).symm ▸ hz
  have hCountZ := Finset.card_le_card hSubZ
  rw [Finset.card_union_of_disjoint hDisjZ, Finset.card_singleton] at hCountZ
  have hTotal := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) X
  rw [Finset.univ_inter, Finset.card_univ] at hTotal
  omega

namespace Configuration
variable {G} {k : ℕ} {ends : Fin k → Bool → V} {U : Finset (Fin k)}

/-- Full primary Lemma3.2. Every auxiliary vertex in a maximum-score
actual configuration is adjacent to its prescribed endpoint. -/
theorem EndpointMaximum.good {C : Configuration G ends U} (hC : C.EndpointMaximum)
    (hinj : Function.Injective (Function.uncurry ends))
    (hNonAdj : ∀ i, ¬ G.Adj (ends i false) (ends i true))
    (hcond : Arithmetic.DegreeLinked.Condition (Fintype.card V) k G.minDegree) : C.Good := by
  intro a
  by_contra hbad
  obtain ⟨f⟩ := hC.exists_bad_endpoint_injection hinj hNonAdj a hbad
  have hcard : (G.neighborFinset (ends a.1.val a.2) \ Graph.pairEnds ends).card ≤
      ((Graph.pairEnds ends \ G.neighborFinset (C.aux a)).erase (ends a.1.val a.2)).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding f
  let s := ends a.1.val a.2
  let t := ends a.1.val (!a.2)
  have hroot (b : Bool) : ends a.1.val b ∈ Graph.pairEnds ends := by
    cases b
    · exact Graph.left_mem_pairEnds ends a.1.val
    · exact Graph.right_mem_pairEnds ends a.1.val
  have hst : s ≠ t := by
    intro he
    have hp := @hinj (a.1.val, a.2) (a.1.val, !a.2) he
    have hb : a.2 = (!a.2) := congrArg (fun c : Fin k × Bool => c.2) hp
    exact Bool.not_ne_self a.2 hb.symm
  have hstAdj : ¬ G.Adj s t := by
    change ¬ G.Adj (ends a.1.val a.2) (ends a.1.val (!a.2))
    cases hb : a.2
    · exact hNonAdj a.1.val
    · exact fun h => hNonAdj a.1.val h.symm
  have hd := degree_sum_of_missed_terminal_injection G (Graph.pairEnds ends) s t (C.aux a)
    (hroot a.2) (hroot (!a.2)) hst hstAdj (C.aux_not_pairEnds a) hbad hcard
  rw [ThomasWollan.Partial.pairEnds_card_of_injective hinj] at hd
  have hds := G.minDegree_le_degree s
  have hdz := G.minDegree_le_degree (C.aux a)
  have hbound := Arithmetic.DegreeLinked.pair_bound hcond
  omega

end Configuration
end HadwigerConstant.Linkage.DegreeCriterion
