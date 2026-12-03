import HadwigerConstant.Wollan.MinimalityConsequences
import HadwigerConstant.Wollan.Rigidity
import HadwigerConstant.Wollan.InducedLift

/-!
# A small rooted far side cannot have strict first mass

This is Wollan's two-alternative contraction obstruction. The far pair
is either massed itself or has a least violating massed inner far side.
Minimality supplies all targets there, giving a forbidden rigid split.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

/-- The two-alternative obstruction used in the separator-vertex case
of the contraction second-mass proof. No conclusion about contractions
is assumed here. Every nested far side is lifted on its actual vertices. -/
theorem far_first_mass_obstruction (C : FiniteRootedGraph.{u})
    (hmin : IsMinimal F mass C)
    (hnone : ∀ R : Separation C.graph, R.Nontrivial → C.roots ⊆ R.left →
      R.order ≤ C.roots.card → ¬ Rigid F R)
    (R : Separation C.graph) (hR : R.Nontrivial) (hrooted : C.roots ⊆ R.left)
    (horder : R.order ≤ C.roots.card)
    (hfirst : mass *
      (R.separator.subtype (fun v => v ∈ (R.right : Set C.Vertex)))ᶜ.card <
      (rho (C.graph.induce (R.right : Set C.Vertex))
        (R.separator.subtype (fun v => v ∈ (R.right : Set C.Vertex)))ᶜ : ℝ)) : False := by
  let D := C.induced R.right R.separator
  have hDsize : D.roots.card ≤ Fintype.card W := by
    change (R.separator.subtype (fun v => v ∈ (R.right : Set C.Vertex))).card ≤ Fintype.card W
    rw [R.boundary_subtype_card]
    exact horder.trans hmin.1.1
  have hDsmall : D.order < C.order := by
    rw [FiniteRootedGraph.induced_order]
    exact R.right_card_lt hR
  by_cases hmass : Massed D.graph D.roots mass
  · have hgood := IsMinimal.good_of_smaller F mass hmin D hDsize hDsmall hmass
    exact hnone R hR hrooted horder hgood
  · obtain ⟨T, hT, hTmin⟩ := exists_minimal_mass_violation D.roots mass
      (exists_violation_of_not_massed D.roots mass hfirst hmass)
    have hfar := good_far_side_of_minimal_violation C hmin D hDsize hDsmall.le T hT hTmin
    have hsep : R.separator ⊆ T.left.image Subtype.val := by
      intro v hv
      let x : (R.right : Set C.Vertex) := ⟨v, (Finset.mem_inter.mp hv).2⟩
      exact Finset.mem_image.mpr ⟨x, hT.2.1 (Finset.mem_subtype.mpr hv), rfl⟩
    let L := R.liftRight T hsep
    have hL : L.Nontrivial := R.liftRight_nontrivial T hsep hT.1
    have hLrooted : C.roots ⊆ L.left := fun _ hv => Finset.mem_union_left _ (hrooted hv)
    have hLorder : L.order ≤ C.roots.card := by
      rw [R.liftRight_order T hsep]
      have hboundary : D.roots.card = R.order := R.boundary_subtype_card
      change T.order ≤ C.roots.card
      exact ((hT.2.2.1.trans_eq hboundary).le).trans horder
    have hinner : TargetGoodWithin D.graph (T.right : Set D.Vertex) T.separator F :=
      targetGoodWithin_of_induced (fun _ hv => (Finset.mem_inter.mp hv).2) hfar
    have hlift : TargetGoodWithin C.graph (Subtype.val '' (T.right : Set D.Vertex))
        (T.separator.image Subtype.val) F := targetGoodWithin_lift_induced hinner
    have hwithin : TargetGoodWithin C.graph (L.right : Set C.Vertex)
        (T.separator.image Subtype.val) F := hlift.mono_allowed (by
      rintro v ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hrigid : Rigid F L := by
      unfold Rigid
      rw [R.liftRight_separator T hsep]
      have hRight : (T.separator.image Subtype.val : Set C.Vertex) ⊆ (L.right : Set C.Vertex) := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨y, (Finset.mem_inter.mp hy).2, rfl⟩
      exact targetGood_induced_of_within hRight hwithin
    exact hnone L hL hLrooted hLorder hrigid

/-- The same obstruction in the literal ambient far-vertex rho form.
No edge incident with a far vertex leaves its induced far side. -/
theorem far_rho_mass_obstruction (C : FiniteRootedGraph.{u})
    (hmin : IsMinimal F mass C)
    (hnone : ∀ R : Separation C.graph, R.Nontrivial → C.roots ⊆ R.left →
      R.order ≤ C.roots.card → ¬ Rigid F R)
    (R : Separation C.graph) (hR : R.Nontrivial) (hrooted : C.roots ⊆ R.left)
    (horder : R.order ≤ C.roots.card)
    (hfirst : mass * (R.right \ R.left).card <
      (rho C.graph (R.right \ R.left) : ℝ)) : False := by
  apply far_first_mass_obstruction C hmin hnone R hR hrooted horder
  rw [R.compl_boundary_subtype, R.rho_induced_far]
  have hcard : ((R.right \ R.left).subtype (fun v => v ∈ (R.right : Set C.Vertex))).card =
      (R.right \ R.left).card := by
    rw [Finset.card_subtype]
    apply congrArg Finset.card
    exact Finset.filter_eq_self.mpr (fun _ hx => (Finset.mem_sdiff.mp hx).1)
  simpa only [hcard] using hfirst

end HadwigerConstant.Wollan
