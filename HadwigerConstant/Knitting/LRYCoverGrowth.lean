import HadwigerConstant.Knitting.LRYCoverCounts

/-!
# The literal strict growth of the LRY distance-two region

Replacing a vertex outside the old region preserves every old first
and second layer. The removed old nonterminal becomes a new second-layer
vertex through an old right first neighbour. Thus its new configuration
has a strictly larger region and the same two nonemptiness priorities.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting.LRY

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

namespace Configuration
variable (C D : Configuration G groups)

lemma regions_outside {a : V} (ha : a ∈ C.regions) : a ∉ C.forest.vertices := by
  rw [C.regions_eq_sides] at ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact C.side_outside C.x a ha
  · exact C.side_outside C.y a ha

lemma outside_retained {w v a : V}
    (hverts : D.forest.vertices = (insert w C.forest.vertices).erase v)
    (ha : a ∉ C.forest.vertices) (haw : a ≠ w) : a ∉ D.forest.vertices := by
  intro ham
  rw [hverts] at ham
  rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase ham) with h | h
  · exact haw h
  · exact ha h

lemma first_retained (z w v : V) (hverts : D.forest.vertices = (insert w C.forest.vertices).erase v)
    (hw : w ∉ C.regions) (hside : C.side z ⊆ C.regions) : C.first z ⊆ D.first z := by
  intro a ha
  obtain ⟨hza, haF⟩ := (C.mem_first z a).mp ha
  have haw : a ≠ w := fun h => hw (h ▸ hside (Finset.mem_union_left _ ha))
  exact (D.mem_first z a).mpr ⟨hza, C.outside_retained D hverts haF haw⟩

lemma side_retained (z w v : V) (hverts : D.forest.vertices = (insert w C.forest.vertices).erase v)
    (hw : w ∉ C.regions) (hside : C.side z ⊆ C.regions) : C.side z ⊆ D.side z := by
  have hfirst := C.first_retained D z w v hverts hw hside
  intro a ha
  rcases Finset.mem_union.mp ha with ha | ha
  · exact Finset.mem_union_left _ (hfirst ha)
  · obtain ⟨hna, haF, b, hb, hba⟩ := (C.mem_second z a).mp ha
    have haw : a ≠ w := fun h => hw (h ▸ hside (Finset.mem_union_right _ ha))
    have haD := C.outside_retained D hverts haF haw
    have hnD : a ∉ D.first z := by
      intro hm
      exact hna ((C.mem_first z a).mpr ⟨((D.mem_first z a).mp hm).1, haF⟩)
    exact Finset.mem_union_right _ ((D.mem_second z a).mpr ⟨hnD, haD, b, hfirst hb, hba⟩)

lemma regions_retained (w v : V) (hverts : D.forest.vertices = (insert w C.forest.vertices).erase v)
    (hw : w ∉ C.regions) (hx : D.x = C.x) (hy : D.y = C.y) : C.regions ⊆ D.regions := by
  have hleft : C.side C.x ⊆ C.regions := by rw [C.regions_eq_sides]; exact Finset.subset_union_left
  have hright : C.side C.y ⊆ C.regions := by rw [C.regions_eq_sides]; exact Finset.subset_union_right
  have hL := C.side_retained D C.x w v hverts hw hleft
  have hR := C.side_retained D C.y w v hverts hw hright
  rw [C.regions_eq_sides, D.regions_eq_sides, hx, hy]
  exact Finset.union_subset_union hL hR

end Configuration

/-- The exchange used in the covering argument strictly increases the
last extremal quantity while preserving the two earlier priorities. -/
theorem IsExtremal.no_region_growth_exchange {C : Configuration G groups} (hC : IsExtremal C)
    (hA : (C.first C.x).Nonempty) (hB : (C.first C.y).Nonempty)
    (w v u : V) (hw : w ∉ C.regions) (hvF : v ∈ C.forest.vertices)
    (hu : u ∈ C.first C.y) (huv : G.Adj u v)
    (D : Configuration G groups) (hx : D.x = C.x) (hy : D.y = C.y)
    (hverts : D.forest.vertices = (insert w C.forest.vertices).erase v) : False := by
  have hleft : C.side C.x ⊆ C.regions := by rw [C.regions_eq_sides]; exact Finset.subset_union_left
  have hright : C.side C.y ⊆ C.regions := by rw [C.regions_eq_sides]; exact Finset.subset_union_right
  have hAret := C.first_retained D C.x w v hverts hw hleft
  have hBret := C.first_retained D C.y w v hverts hw hright
  have hDA : (D.first D.x).Nonempty := by rw [hx]; exact hA.mono hAret
  have hDB : (D.first D.y).Nonempty := by rw [hy]; exact hB.mono hBret
  have hvD : v ∉ D.forest.vertices := by rw [hverts]; exact Finset.notMem_erase _ _
  have huD : u ∈ D.first D.y := by rw [hy]; exact hBret hu
  have hvnew : v ∈ D.regions := by
    rw [D.regions_eq_sides]
    exact Finset.mem_union_right _ (D.side_of_adj_first D.y u v huD hvD huv)
  have hvold : v ∉ C.regions := fun h => C.regions_outside h hvF
  have hsub := C.regions_retained D w v hverts hw hx hy
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub, fun h => hvold (h.symm ▸ hvnew)⟩)
  have hmax := hC.regions_maximum D (by simp only [hDA, hA]) (by simp only [hDB, hB])
  omega

end HadwigerConstant.Knitting.LRY
