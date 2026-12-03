import HadwigerConstant.Knitting.MinimalityConsequences
import HadwigerConstant.Knitting.UniversalObstruction
import HadwigerConstant.Knitting.InducedLift

/-!
# Strict first mass on a small rooted far side is impossible

The contraction paragraph of Section4 has two alternatives when the
contracted vertex lies in a separator. If the lifted far pair is
massed, minimality makes it good. Otherwise a least violating nested
far side is massed and good, and lifts to a forbidden rigid separation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The two-alternative obstruction used in the separator-vertex case
of the contraction second-mass proof. No conclusion about contractions
is assumed here. Every nested far side is lifted on its actual vertices. -/
theorem far_first_mass_obstruction {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hsize : C.roots.card ≤ m)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s)
    (hnone : ∀ R : Separation C.graph, R.Nontrivial → C.roots ⊆ R.left →
      R.order ≤ C.roots.card → ¬ Rigid R a s)
    (R : Separation C.graph) (hR : R.Nontrivial) (hrooted : C.roots ⊆ R.left)
    (horder : R.order ≤ C.roots.card)
    (hfirst : (massCoefficient m a s : ℝ) *
      (R.separator.subtype (fun v => v ∈ (R.right : Set C.Vertex)))ᶜ.card <
      (rho (C.graph.induce (R.right : Set C.Vertex))
        (R.separator.subtype (fun v => v ∈ (R.right : Set C.Vertex)))ᶜ : ℝ)) : False := by
  let D := C.induced R.right R.separator
  have hDsize : D.roots.card ≤ m := by
    change (R.separator.subtype (fun v => v ∈ (R.right : Set C.Vertex))).card ≤ m
    rw [R.boundary_subtype_card]
    exact horder.trans hsize
  have hDsmall : D.order < C.order := by
    rw [FiniteRootedGraph.induced_order]
    exact R.right_card_lt hR
  by_cases hmass : Massed D.graph D.roots (massCoefficient m a s : ℝ)
  · have hgood := good_of_smaller_massed C hmin D hDsize hDsmall hmass
    exact hnone R hR hrooted horder hgood
  · obtain ⟨T, hT, hTmin⟩ := exists_minimal_mass_violation D.roots (massCoefficient m a s : ℝ)
      (exists_violation_of_not_massed D.roots (massCoefficient m a s : ℝ) hfirst hmass)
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
    have hinner : GoodWithin D.graph (T.right : Set D.Vertex) T.separator a s :=
      goodWithin_of_induced T.separator (fun _ hv => (Finset.mem_inter.mp hv).2) hs hfar
    have hlift : GoodWithin C.graph (Subtype.val '' (T.right : Set D.Vertex))
        (T.separator.image Subtype.val) a s := goodWithin_lift_induced hs hinner
    have hwithin : GoodWithin C.graph (L.right : Set C.Vertex)
        (T.separator.image Subtype.val) a s := hlift.mono_allowed (by
      rintro v ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    have hrigid : Rigid L a s := by
      unfold Rigid
      rw [R.liftRight_separator T hsep]
      exact good_induced_of_goodWithin hs hwithin
    exact hnone L hL hLrooted hLorder hrigid

/-- The same obstruction in the literal ambient far-vertex rho form.
No edge incident with a far vertex leaves its induced far side. -/
theorem far_rho_mass_obstruction {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hsize : C.roots.card ≤ m)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s)
    (hnone : ∀ R : Separation C.graph, R.Nontrivial → C.roots ⊆ R.left →
      R.order ≤ C.roots.card → ¬ Rigid R a s)
    (R : Separation C.graph) (hR : R.Nontrivial) (hrooted : C.roots ⊆ R.left)
    (horder : R.order ≤ C.roots.card)
    (hfirst : (massCoefficient m a s : ℝ) * (R.right \ R.left).card <
      (rho C.graph (R.right \ R.left) : ℝ)) : False := by
  apply far_first_mass_obstruction C hsize hmin hs hnone R hR hrooted horder
  rw [R.compl_boundary_subtype, R.rho_induced_far]
  have hcard : ((R.right \ R.left).subtype (fun v => v ∈ (R.right : Set C.Vertex))).card =
      (R.right \ R.left).card := by
    rw [Finset.card_subtype]
    apply congrArg Finset.card
    exact Finset.filter_eq_self.mpr (fun _ hx => (Finset.mem_sdiff.mp hx).1)
  simpa only [hcard] using hfirst

end HadwigerConstant.Knitting
