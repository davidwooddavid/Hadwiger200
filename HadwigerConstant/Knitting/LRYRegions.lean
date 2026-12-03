import HadwigerConstant.Knitting.LRYSmallComplement

/-!
# The two outside distance-two regions in Liu--Rolek--Yu

Short outside walks exclude intersections and edges between the two
regions. A vertex outside both regions can meet at most one region.
These are the literal region facts used by the final extremal covering
argument, and every short walk is constructed from the two layers.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

namespace Configuration
variable (C : Configuration G groups)

noncomputable def side (z : V) : Finset V := C.first z ∪ C.second z

lemma side_outside (z a : V) (ha : a ∈ C.side z) : a ∉ C.forest.vertices := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact ((C.mem_first z a).mp ha).2
  · exact ((C.mem_second z a).mp ha).2.1

lemma regions_eq_sides : C.regions = C.side C.x ∪ C.side C.y := by
  ext a
  simp [regions, side]

lemma side_reach (z a : V) (ha : a ∈ C.side z) :
    ∃ b ∈ C.first z, ∃ p : G.Walk b a, p.length ≤ 1 ∧
      ∀ c ∈ p.support, c ∉ C.forest.vertices := by
  rcases Finset.mem_union.mp ha with ha | ha
  · refine ⟨a, ha, SimpleGraph.Walk.nil, by simp, ?_⟩
    intro c hc
    have hca := SimpleGraph.Walk.mem_support_nil_iff.mp hc
    exact hca ▸ ((C.mem_first z a).mp ha).2
  · obtain ⟨_, haF, b, hb, hba⟩ := (C.mem_second z a).mp ha
    let p : G.Walk b a := SimpleGraph.Walk.cons hba SimpleGraph.Walk.nil
    refine ⟨b, hb, p, by simp [p], ?_⟩
    intro c hc
    have hcb : c = b ∨ c = a := by simpa [p] using hc
    rcases hcb with rfl | rfl
    · exact ((C.mem_first z _).mp hb).2
    · exact haF

lemma sides_disjoint (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card) :
    Disjoint (C.side C.x) (C.side C.y) := by
  apply Finset.disjoint_left.mpr
  intro a haL haR
  obtain ⟨b, hb, p, hp, houtp⟩ := C.side_reach C.x a haL
  obtain ⟨c, hc, q, hq, houtq⟩ := C.side_reach C.y a haR
  apply C.no_short_external_connector houtside ((C.mem_first C.x b).mp hb).1
    ((C.mem_first C.y c).mp hc).1 (p.append q.reverse)
  · intro z hz
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · exact houtp z hz
    · exact houtq z (by simpa using hz)
  · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega

lemma no_side_edge (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    {a b : V} (ha : a ∈ C.side C.x) (hb : b ∈ C.side C.y) : ¬ G.Adj a b := by
  intro hab
  obtain ⟨u, hu, p, hp, houtp⟩ := C.side_reach C.x a ha
  obtain ⟨v, hv, q, hq, houtq⟩ := C.side_reach C.y b hb
  apply C.no_short_external_connector houtside ((C.mem_first C.x u).mp hu).1
    ((C.mem_first C.y v).mp hv).1 (p.append (SimpleGraph.Walk.cons hab q.reverse))
  · intro z hz
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hz | hz
    · exact houtp z hz
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact C.side_outside C.x _ ha
      · exact houtq z (by simpa using hz)
  · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
    omega

lemma no_first_neighbor_outside_side (z w : V) (hwF : w ∉ C.forest.vertices)
    (hw : w ∉ C.side z) {a : V} (ha : a ∈ C.first z) : ¬ G.Adj a w := by
  intro haw
  have hnotfirst : w ∉ C.first z := fun h => hw (Finset.mem_union_left _ h)
  have hsecond := (C.mem_second z w).mpr ⟨hnotfirst, hwF, a, ha, haw⟩
  exact hw (Finset.mem_union_right _ hsecond)

/-- An outside vertex cannot have neighbours in both regions. -/
lemma missing_side (houtside : 6 ≤ (Finset.univ \ C.forest.vertices).card)
    (w : V) (hw : w ∉ C.forest.vertices) :
    (∀ b ∈ C.side C.y, ¬ G.Adj w b) ∨ (∀ a ∈ C.side C.x, ¬ G.Adj w a) := by
  by_cases hnR : ∀ b ∈ C.side C.y, ¬ G.Adj w b
  · exact Or.inl hnR
  · right
    push Not at hnR
    obtain ⟨b, hb, hwb⟩ := hnR
    intro a ha hwa
    obtain ⟨u, hu, p, hp, houtp⟩ := C.side_reach C.x a ha
    obtain ⟨v, hv, q, hq, houtq⟩ := C.side_reach C.y b hb
    apply C.no_short_external_connector houtside ((C.mem_first C.x u).mp hu).1
      ((C.mem_first C.y v).mp hv).1
      (p.append (SimpleGraph.Walk.cons hwa.symm (SimpleGraph.Walk.cons hwb q.reverse)))
    · intro z hz
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hz with hz | hz
      · exact houtp z hz
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact C.side_outside C.x _ ha
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact hw
          · exact houtq z (by simpa using hz)
    · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse]
      omega

/-- Reverse only the distinguished pair, leaving the minimum forest unchanged. -/
def swap : Configuration G groups where
  forest := C.forest
  minimum := C.minimum
  left := C.right
  right := C.left
  left_mem := C.right_mem
  right_mem := C.left_mem
  distinct := C.distinct.symm
  same_owner := C.same_owner.symm
  x := C.y
  y := C.x
  x_root := C.y_root
  y_root := C.x_root

lemma swap_first (z : V) : C.swap.first z = C.first z := rfl
lemma swap_second (z : V) : C.swap.second z = C.second z := rfl
lemma swap_side (z : V) : C.swap.side z = C.side z := rfl
lemma swap_regions : C.swap.regions = C.regions := by
  simp only [regions_eq_sides, swap, side, first, second]
  ext a
  simp only [Finset.mem_union]
  tauto

end Configuration

/-- Once both first layers are nonempty, reversing the distinguished pair
preserves its exact extremal score. -/
lemma IsExtremal.swap {C : Configuration G groups} (hC : IsExtremal C)
    (hx : (C.first C.x).Nonempty) (hy : (C.first C.y).Nonempty) : IsExtremal C.swap := by
  have hs : C.swap.score = C.score := by
    unfold Configuration.score
    rw [C.swap_regions]
    change (if (C.first C.y).Nonempty then 2 * (Fintype.card V + 1) else 0) +
      (if (C.first C.x).Nonempty then Fintype.card V + 1 else 0) + C.regions.card = _
    simp only [if_pos hx, if_pos hy]
  intro D
  rw [hs]
  exact hC D

end HadwigerConstant.Knitting.LRY
