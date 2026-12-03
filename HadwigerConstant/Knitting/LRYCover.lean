import HadwigerConstant.Knitting.LRYCoverGrowth

/-!
# The extremal outside-region covering in Liu--Rolek--Yu

The two region first layers are nonempty. An uncovered outside vertex
misses one complete region. The actual degree count then supplies enough
common neighbours with an old first-layer vertex to perform the proved
eligible exchange. The removed nonterminal enlarges the region, which
contradicts the final extremal choice.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I]
  {G : SimpleGraph V} {groups : I → Finset V}

namespace IsExtremal
variable {C : Configuration G groups} (hC : IsExtremal C)
include hC

lemma no_uncovered_missing_right (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (w : V) (hwF : w ∉ C.forest.vertices) (hw : w ∉ C.regions)
    (hnoR : ∀ b ∈ C.side C.y, ¬ G.Adj w b) : False := by
  have houtside := hC.outside_size_at_least_six k hk hn hdegree
  have hA := hC.first_left_nonempty k hk (by omega) hdegree
  have hB := hC.first_right_nonempty k hk hn hdegree
  obtain ⟨u, hu⟩ := hB
  have hlower := C.common_neighbors_cover_lower k hdegree houtside w hwF hw hnoR u hu
  have hpos := Finset.card_pos.mpr hA
  obtain ⟨j, hj⟩ := C.forest.exists_owner_excess
    (G.neighborFinset w ∩ G.neighborFinset u) k hk (by omega)
  let N := (G.neighborFinset w ∩ G.neighborFinset u) ∩ C.forest.ownerVertices j
  have hN : N ⊆ G.neighborFinset w ∩ C.forest.ownerVertices j := by
    intro v hv
    obtain ⟨hvn, hvo⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hvn).1, hvo⟩
  obtain ⟨D, v, hv, hx, hy, hverts⟩ := C.eligible_exchange j w hwF N hN hj
  obtain ⟨hvN, hvowner⟩ := Finset.mem_inter.mp hv
  have huv := (G.mem_neighborFinset u v).mp (Finset.mem_inter.mp hvN).2
  have hvF : v ∈ C.forest.vertices := by
    obtain ⟨A, hAmem, hvA⟩ := Finset.mem_biUnion.mp hvowner
    exact C.forest.component_subset A (Finset.mem_filter.mp hAmem).1 hvA
  exact hC.no_region_growth_exchange hA ⟨u, hu⟩ w v u hw hvF hu huv D hx hy hverts

/-- The covering part of primary Lemma 5, proved from the literal region
exchange rather than assumed as a property of the configuration. -/
theorem regions_cover_outside (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2) :
    Finset.univ \ C.forest.vertices = C.regions := by
  apply Finset.Subset.antisymm
  · intro w hw
    have hwF := (Finset.mem_sdiff.mp hw).2
    by_contra hwreg
    have houtside := hC.outside_size_at_least_six k hk hn hdegree
    rcases C.missing_side houtside w hwF with hnoR | hnoL
    · exact hC.no_uncovered_missing_right k hk hn hdegree w hwF hwreg hnoR
    · have hswap := hC.swap (hC.first_left_nonempty k hk (by omega) hdegree)
        (hC.first_right_nonempty k hk hn hdegree)
      apply hswap.no_uncovered_missing_right k hk hn hdegree w hwF
      · rwa [C.swap_regions]
      · exact hnoL
  · intro w hw
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, C.regions_outside hw⟩

end IsExtremal
end HadwigerConstant.Knitting.LRY
