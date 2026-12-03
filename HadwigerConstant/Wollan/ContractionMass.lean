import HadwigerConstant.Wollan.NoRigid
import HadwigerConstant.Wollan.FarMassObstruction
import HadwigerConstant.Wollan.ContractionLift
import HadwigerConstant.Knitting.ContractionMass

/-!
# Exact real-mass preservation under a nonroot contraction

Wollan's smallest violating contracted far side lifts either to a rigid
separator or to a forbidden strict far-side mass. Thus second mass
survives contraction, and minimality forces failure of first mass.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

/-- The complete second-mass preservation claim in Section4. The
least violating far side, its goodness, and both uncontracting cases
are derived from the original minimal counterexample hypotheses. -/
theorem second_mass_contraction (C : FiniteRootedGraph.{u})
    (hmin : IsMinimal F mass C) {u v : C.Vertex} (huv : C.graph.Adj u v) (hv : v ∉ C.roots) :
    ∀ T : Separation (contractEdge C.graph u v), T.Nontrivial →
      C.roots.subtype (fun w => w ≠ v) ⊆ T.left →
      T.order < (C.roots.subtype (fun w => w ≠ v)).card →
      (rho (contractEdge C.graph u v) (T.right \ T.left) : ℝ) ≤
        mass * (T.right \ T.left).card := by
  let D := C.contracted u v
  have hDsize : D.roots.card ≤ Fintype.card W := by
    rw [FiniteRootedGraph.contracted_roots_card C u v hv]
    exact hmin.1.1
  have hDsmall : D.order < C.order := by
    have h : D.order + 1 = C.order := C.contracted_order u v
    omega
  have hnone := no_small_rigid_separation C hmin
  by_contra hn
  push Not at hn
  obtain ⟨T, hTnontrivial, hTrooted, hTorder, hTmass⟩ := hn
  have hex : ∃ T : Separation (contractEdge C.graph u v),
      ViolatesMass (contractEdge C.graph u v) (C.roots.subtype (fun w => w ≠ v))
        mass T := ⟨T, hTnontrivial, hTrooted, hTorder, hTmass⟩
  obtain ⟨T, hT, hTmin⟩ := exists_minimal_mass_violation
    (G := contractEdge C.graph u v) (C.roots.subtype (fun w => w ≠ v))
      mass hex
  have hgoodT : TargetGood ((contractEdge C.graph u v).induce
      (T.right : Set {w : C.Vertex // w ≠ v}))
      (T.separator.subtype (fun w => w ∈ (T.right : Set {w : C.Vertex // w ≠ v}))) F :=
    good_far_side_of_minimal_violation C hmin D hDsize hDsmall.le T hT hTmin
  let R := liftContractionSeparation huv T
  have hR : R.Nontrivial := liftContractionSeparation_nontrivial huv T hT.1
  have hRrooted : C.roots ⊆ R.left := liftContractionSeparation_rooted huv C.roots hv T hT.2.1
  have hrootcard : (C.roots.subtype (fun w => w ≠ v)).card = C.roots.card :=
    contraction_roots_card C.roots hv
  have hRorder : R.order ≤ C.roots.card := by
    rw [liftContractionSeparation_order]
    have ht : T.order < C.roots.card := hT.2.2.1.trans_eq hrootcard
    split_ifs <;> omega
  by_cases huSep : (⟨u, huv.ne⟩ : {w : C.Vertex // w ≠ v}) ∈ T.separator
  · have huFar : (⟨u, huv.ne⟩ : {w : C.Vertex // w ≠ v}) ∉ T.right \ T.left := by
      intro h
      exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp huSep).1
    have hfar : R.right \ R.left = (T.right \ T.left).image Subtype.val := by
      rw [liftContractionSeparation_far, expandContractSet_eq, if_neg huFar]
    have hfarcard : (R.right \ R.left).card = (T.right \ T.left).card := by
      rw [hfar, Finset.card_image_of_injective _ Subtype.val_injective]
    have hrho : rho (contractEdge C.graph u v) (T.right \ T.left) ≤ rho C.graph (R.right \ R.left) := by
      rw [hfar]
      exact rho_contractEdge_le_away huv _ huFar
    have hstrict : mass * (R.right \ R.left).card <
        (rho C.graph (R.right \ R.left) : ℝ) := by
      rw [hfarcard]
      exact hT.2.2.2.trans_le (by exact_mod_cast hrho)
    exact far_rho_mass_obstruction C hmin hnone R hR hRrooted hRorder hstrict
  · have hsep : R.separator = T.separator.image Subtype.val := by
      rw [liftContractionSeparation_separator, expandContractSet_eq, if_neg huSep]
    have hsource : TargetGoodWithin (contractEdge C.graph u v)
        (T.right : Set {w : C.Vertex // w ≠ v}) T.separator F :=
      targetGoodWithin_of_induced (fun _ hx => (Finset.mem_inter.mp hx).2) hgoodT
    let f : {w : C.Vertex // w ≠ v} ↪ C.Vertex := Function.Embedding.subtype (fun w => w ≠ v)
    have hlift : TargetGoodWithin C.graph
        ((contractionModel C.graph huv).expand (T.right : Set {w : C.Vertex // w ≠ v}))
        (T.separator.image f) F :=
      hsource.lift_model (contractionModel C.graph huv) f (contractionModel_rooted C.graph huv)
    have hwithin : TargetGoodWithin C.graph (R.right : Set C.Vertex)
        (T.separator.image Subtype.val) F := hlift.mono_allowed (by
      intro x hx
      rw [contractionModel_expand] at hx
      exact hx)
    have hrigid : Rigid F R := by
      unfold Rigid
      rw [hsep]
      have hRight : (T.separator.image Subtype.val : Set C.Vertex) ⊆ (R.right : Set C.Vertex) := by
        rw [← hsep]
        intro x hx
        exact (Finset.mem_inter.mp hx).2
      exact targetGood_induced_of_within hRight hwithin
    exact hnone R hR hRrooted hRorder hrigid

/-- With second mass proved, minimality forces failure of the strict
first mass after contracting an edge with a deleted non-root endpoint. -/
theorem first_mass_fails_contraction (C : FiniteRootedGraph.{u})
    (hmin : IsMinimal F mass C) {u v : C.Vertex} (huv : C.graph.Adj u v) (hv : v ∉ C.roots) :
    (rho (contractEdge C.graph u v) (C.roots.subtype (fun w => w ≠ v))ᶜ : ℝ) ≤
      mass * (C.roots.subtype (fun w => w ≠ v))ᶜ.card := by
  let D := C.contracted u v
  by_contra hn
  have hfirst : mass * D.rootsᶜ.card < (rho D.graph D.rootsᶜ : ℝ) :=
    lt_of_not_ge hn
  have hmass : Massed D.graph D.roots mass :=
    ⟨hfirst, second_mass_contraction C hmin huv hv⟩
  have hsize : D.roots.card ≤ Fintype.card W := (C.contracted_roots_card u v hv).le.trans hmin.1.1
  have hsmall : D.order < C.order := by
    have h : D.order + 1 = C.order := C.contracted_order u v
    omega
  have hgood := IsMinimal.good_of_smaller F mass hmin D hsize hsmall hmass
  exact hmin.1.2.2 (targetGood_of_contraction huv C.roots hv hgood)


end HadwigerConstant.Wollan
