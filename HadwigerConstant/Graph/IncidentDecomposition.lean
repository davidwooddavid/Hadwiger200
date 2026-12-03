import HadwigerConstant.Graph.InducedIncidentEdges

/-!
# Incident-edge decomposition across a separation

The first rigid-separation argument in Section4 subtracts the far-side
mass from the total mass. The equality here partitions actual edges into
those touching the far vertices and those entirely on the near side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Mapping induced incident edges keeps exactly the ambient incident
edges whose two ends lie in the inducing set. -/
lemma map_incidentEdges_induce (A : Finset V) [Fintype (A : Set V)]
    (Y : Finset (A : Set V)) :
    (incidentEdges (G.induce (A : Set V)) Y).map
      (Function.Embedding.subtype (fun v => v ∈ (A : Set V))).sym2Map =
      incidentEdges G (Y.image Subtype.val) ∩ insideEdges G A := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    rcases e' with ⟨⟨x, y⟩⟩
    obtain ⟨hxy, hY⟩ := (mem_incidentEdges_pair (G.induce (A : Set V)) Y x y).mp he'
    apply Finset.mem_inter.mpr
    refine ⟨(mem_incidentEdges_pair G _ _ _).mpr ⟨hxy, ?_⟩,
      (mem_insideEdges_pair G _ _ _).mpr ⟨hxy, x.property, y.property⟩⟩
    rcases hY with hx | hy
    · exact Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
  · rintro ⟨⟨x, y⟩⟩ he
    obtain ⟨hinc, hins⟩ := Finset.mem_inter.mp he
    obtain ⟨hxy, hx, hy⟩ := (mem_insideEdges_pair G A x y).mp hins
    let x' : (A : Set V) := ⟨x, hx⟩
    let y' : (A : Set V) := ⟨y, hy⟩
    have hY : x' ∈ Y ∨ y' ∈ Y := by
      rcases ((mem_incidentEdges_pair G _ _ _).mp hinc).2 with h | h
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h
        exact Or.inl ((Subtype.ext heq : z = x') ▸ hz)
      · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp h
        exact Or.inr ((Subtype.ext heq : z = y') ▸ hz)
    exact Finset.mem_map.mpr ⟨s(x', y'), (mem_incidentEdges_pair _ _ _ _).mpr ⟨hxy, hY⟩, rfl⟩

omit [Fintype V] in
/-- Subtyping a contained finite set and mapping its vertices back changes
no vertices. The explicit inducing predicate avoids hidden type changes. -/
lemma image_subtype_of_subset (A Y : Finset V) (hYA : Y ⊆ A) :
    (Y.subtype (fun v => v ∈ (A : Set V))).image Subtype.val = Y := by
  ext v
  simp only [Finset.mem_image, Finset.mem_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hv
    exact ⟨⟨v, hYA hv⟩, hv, rfl⟩

/-- The exact edge partition underlying the first mass-condition estimate.
Root vertices all lie on the near side. -/
lemma Separation.rho_decomposition (T : Separation G) (roots : Finset V)
    (hroots : roots ⊆ T.left) :
    rho G rootsᶜ = rho G (T.right \ T.left) +
      rho (G.induce (T.left : Set V))
        ((T.left \ roots).subtype (fun v => v ∈ (T.left : Set V))) := by
  let Y := (T.left \ roots).subtype (fun v => v ∈ (T.left : Set V))
  let E := (incidentEdges (G.induce (T.left : Set V)) Y).map
    (Function.Embedding.subtype (fun v => v ∈ (T.left : Set V))).sym2Map
  have hE : E = incidentEdges G (T.left \ roots) ∩ insideEdges G T.left := by
    have hm := map_incidentEdges_induce G T.left Y
    have hi := image_subtype_of_subset T.left (T.left \ roots)
      (fun _ h => (Finset.mem_sdiff.mp h).1)
    simpa only [Y, hi] using hm
  have hpart : incidentEdges G rootsᶜ = incidentEdges G (T.right \ T.left) ∪ E := by
    rw [hE]
    ext ⟨⟨x, y⟩⟩
    simp only [mem_incidentEdges_pair, Finset.mem_compl, Finset.mem_union,
      Finset.mem_inter, mem_insideEdges_pair, Finset.mem_sdiff]
    have hxcover := T.mem_left_or_right x
    have hycover := T.mem_left_or_right y
    have hxr : x ∈ roots → x ∈ T.left := fun h => hroots h
    have hyr : y ∈ roots → y ∈ T.left := fun h => hroots h
    tauto
  have hdisjoint : Disjoint (incidentEdges G (T.right \ T.left)) E := by
    rw [hE]
    apply Finset.disjoint_left.mpr
    rintro ⟨⟨x, y⟩⟩ hfar hnear
    obtain ⟨_, hx | hy⟩ := (mem_incidentEdges_pair G _ _ _).mp hfar
    · exact (Finset.mem_sdiff.mp hx).2 ((mem_insideEdges_pair G _ _ _).mp
        (Finset.mem_inter.mp hnear).2).2.1
    · exact (Finset.mem_sdiff.mp hy).2 ((mem_insideEdges_pair G _ _ _).mp
        (Finset.mem_inter.mp hnear).2).2.2
  have hc := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisjoint] at hc
  simpa only [E, Finset.card_map, rho] using hc

end HadwigerConstant.Graph
