import HadwigerConstant.Knitting.LRYFinalPort
import HadwigerConstant.Knitting.PartitionFamilies

/-!
# The Liu--Rolek--Yu minimum-degree theorem, fully proved

This is Theorem 2 of Liu, Rolek and Yu, Minimum degree condition for a
graph to be knitted, arXiv:1811.07482v2, used as `pre:lry` in the pinned
manuscript. The proof follows the proper partial-knit, vertex-exchange,
maximal-region and final common-neighbour argument of its Section 2.
The pointwise doubled degree inequality is exactly its real threshold.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} [Fintype I]

/-- The full LRY proof for a fixed family of nonempty disjoint terminal groups. -/
theorem minimum_degree_realises (G : SimpleGraph V) (k : ℕ) (hk : 5 ≤ k)
    (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (groups : I → Finset V)
    (hnonempty : ∀ i, (groups i).Nonempty)
    (hdisj : Pairwise fun i j => Disjoint (groups i) (groups j))
    (hcount : ∑ i, (groups i).card = k) :
    Nonempty (TerminalRealisation G groups) := by
  by_contra hnot
  have hsmall : k < Fintype.card V := by
    have hkk : k < 2 * k := by omega
    omega
  have hproper : (Finset.univ.biUnion groups).card < Fintype.card V := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hdisj hij), hcount]
    exact hsmall
  obtain ⟨C, hC⟩ := exists_extremal_configuration (G := G) hdisj hnonempty hproper hnot
  have houtside := hC.outside_size_at_least_six k hcount hn hdegree
  have hcover := hC.regions_cover_outside k hcount hn hdegree
  have hA := hC.first_left_nonempty k hcount (by omega) hdegree
  have hB := hC.first_right_nonempty k hcount hn hdegree
  obtain ⟨u, hu⟩ := C.exists_outermost C.x hA
  obtain ⟨v, hv⟩ := C.exists_outermost C.y hB
  have huF := C.side_outside C.x u hu.1
  have hvF := C.side_outside C.y v hv.1
  obtain ⟨j, hj⟩ := C.exists_final_owner_excess k hcount hdegree houtside hcover hu.1 hv.1
  let N := (G.neighborFinset u ∩ G.neighborFinset v) ∩ C.forest.ownerVertices j
  obtain ⟨w, hw, D, E, hDx, hDy, hD, hEx, hEy, hE⟩ := C.two_eligible_exchanges j u v huF hvF N
    (Finset.Subset.refl _) hj
  obtain ⟨hwN, hwowner⟩ := Finset.mem_inter.mp hw
  obtain ⟨hwu, hwv⟩ := Finset.mem_inter.mp hwN
  have huw := (G.mem_neighborFinset u w).mp hwu
  have hvw := (G.mem_neighborFinset v w).mp hwv
  have hwF : w ∈ C.forest.vertices := by
    obtain ⟨A, hAmem, hwA⟩ := Finset.mem_biUnion.mp hwowner
    exact C.forest.component_subset A (Finset.mem_filter.mp hAmem).1 hwA
  exact C.final_port_degree_contradiction k hcount hn hdegree houtside hcover hu hv hwF huw hvw
    D E hDx hDy hD hEx hEy hE

omit [Fintype I] in
/-- Liu--Rolek--Yu Theorem 2 (`pre:lry`), with its exact integer degree domain. -/
theorem minimum_degree_knitted [DecidableEq V] (G : SimpleGraph V) (k : ℕ) (hk : 5 ≤ k)
    (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2) : Knitted G k := by
  refine ⟨by omega, ?_⟩
  intro S hS P
  exact (partitionGroups_realises G P).mp
    (minimum_degree_realises G k hk hn hdegree (partitionGroups P)
      (partitionGroups_nonempty P) (partitionGroups_disjoint P) ((partitionGroups_count P).trans hS))

end HadwigerConstant.Knitting.LRY
