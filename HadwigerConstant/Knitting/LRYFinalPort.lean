import HadwigerConstant.Knitting.LRYFinalCounts
import HadwigerConstant.Knitting.LRYTwoReplacements

/-!
# The last common-neighbour port contradiction in Liu--Rolek--Yu

If the omitted common neighbour met another old outside vertex, one of
the two literal replacements would give a short outside connector.
Outermost choices guarantee that the appropriate side route avoids the
vertex inserted by that replacement. Otherwise the omitted vertex has
outside degree at most one after replacement, contradicting the already
proved outside minimum degree of two for every minimum partial knit.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY.Configuration

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}
variable (C : Configuration G groups)

lemma outside_card_exchange (D : Configuration G groups) (u w : V)
    (hu : u ∉ C.forest.vertices) (hw : w ∈ C.forest.vertices)
    (hverts : D.forest.vertices = (insert u C.forest.vertices).erase w) :
    (Finset.univ \ D.forest.vertices).card = (Finset.univ \ C.forest.vertices).card := by
  have hc := Finset.card_erase_add_one
    (Finset.mem_insert_of_mem hw : w ∈ insert u C.forest.vertices)
  rw [← hverts, Finset.card_insert_of_notMem hu] at hc
  have hcard : D.forest.vertices.card = C.forest.vertices.card := by omega
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]

/-- A further left-region neighbour of the omitted port creates a short
connector in the replacement that inserted the selected left vertex. -/
theorem port_neighbor_left_obstruction
    (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    {u v w z : V} (hu : C.IsOutermost C.x u) (hv : v ∈ C.side C.y)
    (hw : w ∈ C.forest.vertices) (_huw : G.Adj u w) (hvw : G.Adj v w)
    (hz : z ∈ C.side C.x) (hzu : z ≠ u) (hwz : G.Adj w z)
    (D : Configuration G groups) (hx : D.x = C.x) (hy : D.y = C.y)
    (hverts : D.forest.vertices = (insert u C.forest.vertices).erase w) : False := by
  have huF := C.side_outside C.x u hu.1
  have hDoutside : 6 ≤ (Finset.univ \ D.forest.vertices).card := by
    rw [C.outside_card_exchange D u w huF hw hverts]
    exact houtside
  obtain ⟨a, ha, p, hp, hP, hup⟩ := hu.2 z hz hzu
  obtain ⟨b, hb, q, hq, hQ⟩ := C.side_reach_inside C.y v hv
  have hPout (c : V) (hc : c ∈ p.support) : c ∉ D.forest.vertices := by
    have hcu : c ≠ u := fun h => hup (h ▸ hc)
    exact C.outside_retained D hverts (C.side_outside C.x c (hP c hc)) hcu
  have hQout (c : V) (hc : c ∈ q.support) : c ∉ D.forest.vertices := by
    have hcR := hQ c hc
    have hcu : c ≠ u := by
      intro h
      exact Finset.disjoint_left.mp (C.sides_disjoint houtside) hu.1 (h ▸ hcR)
    exact C.outside_retained D hverts (C.side_outside C.y c hcR) hcu
  have hwD : w ∉ D.forest.vertices := by rw [hverts]; exact Finset.notMem_erase _ _
  let r : G.Walk a b := p.append
    (SimpleGraph.Walk.cons hwz.symm (SimpleGraph.Walk.cons hvw.symm q.reverse))
  apply D.no_short_external_connector hDoutside
    (by rw [hx]; exact ((C.mem_first C.x a).mp ha).1)
    (by rw [hy]; exact ((C.mem_first C.y b).mp hb).1) r
  · intro c hc
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hc with hc | hc
    · exact hPout c hc
    · rcases List.mem_cons.mp hc with hcz | hc
      · exact C.outside_retained D hverts (hcz ▸ C.side_outside C.x z hz) (hcz ▸ hzu)
      · rcases List.mem_cons.mp hc with hcw | hc
        · exact hcw ▸ hwD
        · exact hQout c (by simpa using hc)
  · simp only [r, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_reverse]
    omega

/-- The two replacements rule out every further outside neighbour of the port. -/
theorem no_other_outside_port_neighbor
    (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (hcover : Finset.univ \ C.forest.vertices = C.regions)
    {u v w : V} (hu : C.IsOutermost C.x u) (hv : C.IsOutermost C.y v)
    (hw : w ∈ C.forest.vertices) (huw : G.Adj u w) (hvw : G.Adj v w)
    (D E : Configuration G groups)
    (hDx : D.x = C.x) (hDy : D.y = C.y)
    (hD : D.forest.vertices = (insert u C.forest.vertices).erase w)
    (hEx : E.x = C.x) (hEy : E.y = C.y)
    (hE : E.forest.vertices = (insert v C.forest.vertices).erase w)
    (z : V) (hzF : z ∉ C.forest.vertices) (hwz : G.Adj w z) : z = u ∨ z = v := by
  by_contra h
  have hzu : z ≠ u := fun he => h (Or.inl he)
  have hzv : z ≠ v := fun he => h (Or.inr he)
  have hzreg : z ∈ C.regions := hcover ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hzF⟩
  rw [C.regions_eq_sides] at hzreg
  rcases Finset.mem_union.mp hzreg with hzL | hzR
  · exact C.port_neighbor_left_obstruction houtside hu hv.1 hw huw hvw hzL hzu hwz D hDx hDy hD
  · exact C.swap.port_neighbor_left_obstruction houtside hv hu.1 hw hvw huw hzR hzv hwz
      E.swap hEy hEx hE

variable [Fintype I]

/-- The final degree contradiction uses the actual omitted vertex and
its actual neighbourhood after one of the two proved replacements. -/
theorem final_port_degree_contradiction (k : ℕ) (hk : ∑ i, (groups i).card = k)
    (hn : 2 * k + 3 ≤ Fintype.card V)
    (hdegree : ∀ v, Fintype.card V + k ≤ 2 * G.degree v + 2)
    (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (hcover : Finset.univ \ C.forest.vertices = C.regions)
    {u v w : V} (hu : C.IsOutermost C.x u) (hv : C.IsOutermost C.y v)
    (hw : w ∈ C.forest.vertices) (huw : G.Adj u w) (hvw : G.Adj v w)
    (D E : Configuration G groups)
    (hDx : D.x = C.x) (hDy : D.y = C.y)
    (hD : D.forest.vertices = (insert u C.forest.vertices).erase w)
    (hEx : E.x = C.x) (hEy : E.y = C.y)
    (hE : E.forest.vertices = (insert v C.forest.vertices).erase w) : False := by
  have hwD : w ∉ D.forest.vertices := by rw [hD]; exact Finset.notMem_erase _ _
  have huD : u ∈ D.forest.vertices := by
    rw [hD]
    exact Finset.mem_erase.mpr ⟨huw.ne, Finset.mem_insert_self _ _⟩
  have hsub : G.neighborFinset w \ D.forest.vertices ⊆ ({v} : Finset V) := by
    intro z hz
    obtain ⟨hzN, hzD⟩ := Finset.mem_sdiff.mp hz
    have hwz := (G.mem_neighborFinset w z).mp hzN
    have hzF : z ∉ C.forest.vertices := by
      intro hmem
      have hzw : z ≠ w := hwz.ne.symm
      have hzD' : z ∈ D.forest.vertices := by
        rw [hD]
        exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_insert_of_mem hmem⟩
      exact hzD hzD'
    rcases C.no_other_outside_port_neighbor houtside hcover hu hv hw huw hvw D E
      hDx hDy hD hEx hEy hE z hzF hwz with hzu | hzv
    · exact (hzD (hzu ▸ huD)).elim
    · exact Finset.mem_singleton.mpr hzv
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hc
  have htwo := D.outside_neighbors_at_least_two k hk hn hdegree w hwD
  omega

end HadwigerConstant.Knitting.LRY.Configuration
