import HadwigerConstant.ReedSeymour.Elimination

/-!
# Simplicial elimination under the two source refinements

In Reed--Seymour Section2 the old pattern with one part removed is the
core. Every new residual component is simplicial. These elementary
lemmas isolate the exact elimination property preserved by that step.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W}

/-- A finite induced restriction retains the source elimination property. -/
theorem HasSimplicialElimination.induce (h : HasSimplicialElimination G) (S : Set V) :
    HasSimplicialElimination (G.induce S) := by
  intro A hA
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨v, hv, hs⟩ := h (A.image f) (hA.image f)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨x, hx, ?_⟩
  intro y hy z hz hyz hxy hxz
  exact hs y.val (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    z.val (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    (fun he => hyz (Subtype.ext he)) hxy hxz

/-- The source core may be relabelled without changing elimination. -/
theorem HasSimplicialElimination.of_iso (e : G ≃g H) (h : HasSimplicialElimination H) :
    HasSimplicialElimination G := by
  intro A hA
  obtain ⟨v, hv, hs⟩ := h (A.image e) (hA.image e)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨x, hx, ?_⟩
  intro y hy z hz hyz hxy hxz
  exact e.map_rel_iff.mp (hs (e y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    (e z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
    (fun he => hyz (e.injective he)) (e.map_rel_iff.mpr hxy) (e.map_rel_iff.mpr hxz))

/-- A core with elimination plus simplicial new vertices has elimination.
The source residual components are such new vertices in the pattern. -/
theorem elimination_of_simplicial_outside [Fintype V] (K : Finset V)
    (hCore : HasSimplicialElimination (G.induce (K : Set V)))
    (hOutside : ∀ x ∉ K, SimplicialOn G Finset.univ x) :
    HasSimplicialElimination G := by
  intro A hA
  by_cases hAK : A ⊆ K
  · let B : Finset (K : Set V) := A.attach.image (fun x => ⟨x.val, hAK x.property⟩)
    have hB : B.Nonempty := by
      obtain ⟨x, hx⟩ := hA
      exact ⟨⟨x, hAK hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
    obtain ⟨x, hx, hs⟩ := hCore B hB
    have hxA : x.val ∈ A := by
      obtain ⟨y, _, he⟩ := Finset.mem_image.mp hx
      exact (congrArg Subtype.val he) ▸ y.property
    refine ⟨x.val, hxA, ?_⟩
    intro y hy z hz hyz hxy hxz
    exact hs ⟨y, hAK hy⟩ (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
      ⟨z, hAK hz⟩ (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)
      (fun he => hyz (congrArg Subtype.val he)) hxy hxz
  · obtain ⟨x, hx, hxK⟩ := Finset.not_subset.mp hAK
    exact ⟨x, hx, (hOutside x hxK).mono (Finset.subset_univ _)⟩

/-- The source initial component pattern is edgeless. -/
theorem elimination_bot : HasSimplicialElimination (⊥ : SimpleGraph V) := by
  intro A hA
  obtain ⟨x, hx⟩ := hA
  exact ⟨x, hx, fun _ _ _ _ _ h => h.elim⟩

end HadwigerConstant.ReedSeymour
