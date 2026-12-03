import HadwigerConstant.Graph.ContractionCounts

/-!
# Uncontracting a separator vertex does not reduce far incident mass

When the contracted vertex is in a separation's separator, its strict
far vertices keep their original names. Every contracted edge incident
with them has an original representative incident with the same far
set. Mapping those original edges back gives the exact cardinal bound
used in Section4's contraction second-mass argument.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every contracted incident edge away from u has an actual original
representative. Shared original copies may be identified, which only
strengthens the incident-cardinality inequality. -/
theorem incident_contractEdge_subset_image {u v : V} (huv : G.Adj u v)
    (Y : Finset {w : V // w ≠ v}) (huY : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∉ Y) :
    incidentEdges (contractEdge G u v) Y ⊆
      (incidentEdges G (Y.image Subtype.val)).image (Sym2.map (contractionMap u v huv.ne)) := by
  rintro ⟨⟨x, y⟩⟩ he
  obtain ⟨hxy, hmem⟩ := (mem_incidentEdges_pair _ _ _ _).mp he
  rcases hxy.2 with hold | ⟨hxu, hedge⟩ | ⟨hyu, hedge⟩
  · refine Finset.mem_image.mpr ⟨s(x.val, y.val), ?_, ?_⟩
    · apply (mem_incidentEdges_pair G _ _ _).mpr
      exact ⟨hold, hmem.imp
        (fun hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        (fun hy => Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩
    · simp only [Sym2.map_mk, contractionMap_of_ne u v huv.ne x.property,
        contractionMap_of_ne u v huv.ne y.property]
  · have hxnot : x ∉ Y := by
      intro hx
      exact huY ((Subtype.ext hxu : x = ⟨u, huv.ne⟩) ▸ hx)
    have hy : y ∈ Y := hmem.resolve_left hxnot
    refine Finset.mem_image.mpr ⟨s(v, y.val), ?_, ?_⟩
    · exact (mem_incidentEdges_pair G _ _ _).mpr
        ⟨hedge, Or.inr (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩
    · simp only [Sym2.map_mk, contractionMap_at_deleted,
        contractionMap_of_ne u v huv.ne y.property]
      rw [show (⟨u, huv.ne⟩ : {w : V // w ≠ v}) = x from Subtype.ext hxu.symm]
  · have hynot : y ∉ Y := by
      intro hy
      exact huY ((Subtype.ext hyu : y = ⟨u, huv.ne⟩) ▸ hy)
    have hx : x ∈ Y := hmem.resolve_right hynot
    refine Finset.mem_image.mpr ⟨s(x.val, v), ?_, ?_⟩
    · exact (mem_incidentEdges_pair G _ _ _).mpr
        ⟨hedge, Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    · simp only [Sym2.map_mk, contractionMap_of_ne u v huv.ne x.property,
        contractionMap_at_deleted]
      rw [show (⟨u, huv.ne⟩ : {w : V // w ≠ v}) = y from Subtype.ext hyu.symm]

/-- The exact mass monotonicity used when uncontracting the separator
vertex. The strict far set excludes the retained contracted vertex. -/
theorem rho_contractEdge_le_away {u v : V} (huv : G.Adj u v)
    (Y : Finset {w : V // w ≠ v}) (huY : (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∉ Y) :
    rho (contractEdge G u v) Y ≤ rho G (Y.image Subtype.val) :=
  (Finset.card_le_card (incident_contractEdge_subset_image huv Y huY)).trans Finset.card_image_le

end HadwigerConstant.Graph
