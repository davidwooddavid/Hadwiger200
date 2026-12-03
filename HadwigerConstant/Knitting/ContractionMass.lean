import HadwigerConstant.Knitting.NoRigid
import HadwigerConstant.Knitting.FarMassObstruction
import HadwigerConstant.Knitting.MinorGoodLift
import HadwigerConstant.Knitting.ContractionLift
import HadwigerConstant.Knitting.ContractionBounds
import HadwigerConstant.Graph.ContractionSeparation
import HadwigerConstant.Graph.ContractionIncident

/-!
# The second mass condition survives the paper's edge contraction

Section4 chooses a least violating contracted far side and lifts its
actual separator. If the contracted vertex is outside the separator,
its good far side lifts to a forbidden rigid separation. If it is in
the separator, the lifted far pair has strict first mass, contradicting
the proved two-alternative far-mass obstruction. Thus second mass
holds after contraction and first mass must fail by minimality.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

namespace FiniteRootedGraph

/-- The actual single-edge contraction with every surviving root name retained. -/
noncomputable def contracted (C : FiniteRootedGraph.{u}) (u v : C.Vertex) :
    FiniteRootedGraph.{u} where
  Vertex := {w : C.Vertex // w ≠ v}
  vertexFintype := inferInstance
  vertexDecidableEq := inferInstance
  graph := contractEdge C.graph u v
  roots := C.roots.subtype (fun w => w ≠ v)

/-- A contraction removes exactly one vertex. -/
lemma contracted_order (C : FiniteRootedGraph.{u}) (u v : C.Vertex) :
    (C.contracted u v).order + 1 = C.order := contractEdge_order v

/-- A non-root contraction deletes or identifies no root names. -/
lemma contracted_roots_card (C : FiniteRootedGraph.{u}) (u v : C.Vertex) (hv : v ∉ C.roots) :
    (C.contracted u v).roots.card = C.roots.card := contraction_roots_card C.roots hv

end FiniteRootedGraph

/-- The complete second-mass preservation claim in Section4. The
least violating far side, its goodness, and both uncontracting cases
are derived from the original minimal counterexample hypotheses. -/
theorem second_mass_contraction {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) {u v : C.Vertex} (huv : C.graph.Adj u v) (hv : v ∉ C.roots) :
    ∀ T : Separation (contractEdge C.graph u v), T.Nontrivial →
      C.roots.subtype (fun w => w ≠ v) ⊆ T.left →
      T.order < (C.roots.subtype (fun w => w ≠ v)).card →
      (rho (contractEdge C.graph u v) (T.right \ T.left) : ℝ) ≤
        (massCoefficient m a s : ℝ) * (T.right \ T.left).card := by
  let D := C.contracted u v
  have hDsize : D.roots.card ≤ m := by
    rw [FiniteRootedGraph.contracted_roots_card C u v hv]
    exact hC.1
  have hDsmall : D.order < C.order := by
    have h : D.order + 1 = C.order := C.contracted_order u v
    omega
  have hnone := no_small_rigid_separation C hC hmin hs
  by_contra hn
  push Not at hn
  obtain ⟨T, hTnontrivial, hTrooted, hTorder, hTmass⟩ := hn
  have hex : ∃ T : Separation (contractEdge C.graph u v),
      ViolatesMass (contractEdge C.graph u v) (C.roots.subtype (fun w => w ≠ v))
        (massCoefficient m a s : ℝ) T := ⟨T, hTnontrivial, hTrooted, hTorder, hTmass⟩
  obtain ⟨T, hT, hTmin⟩ := exists_minimal_mass_violation
    (G := contractEdge C.graph u v) (C.roots.subtype (fun w => w ≠ v))
      (massCoefficient m a s : ℝ) hex
  have hgoodT : Good ((contractEdge C.graph u v).induce
      (T.right : Set {w : C.Vertex // w ≠ v}))
      (T.separator.subtype (fun w => w ∈ (T.right : Set {w : C.Vertex // w ≠ v}))) a s :=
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
    have hstrict : (massCoefficient m a s : ℝ) * (R.right \ R.left).card <
        (rho C.graph (R.right \ R.left) : ℝ) := by
      rw [hfarcard]
      exact hT.2.2.2.trans_le (by exact_mod_cast hrho)
    exact far_rho_mass_obstruction C hC.1 hmin hs hnone R hR hRrooted hRorder hstrict
  · have hsep : R.separator = T.separator.image Subtype.val := by
      rw [liftContractionSeparation_separator, expandContractSet_eq, if_neg huSep]
    have hsource : GoodWithin (contractEdge C.graph u v)
        (T.right : Set {w : C.Vertex // w ≠ v}) T.separator a s :=
      goodWithin_of_induced T.separator (fun _ hx => (Finset.mem_inter.mp hx).2) hs hgoodT
    let f : {w : C.Vertex // w ≠ v} ↪ C.Vertex := Function.Embedding.subtype (fun w => w ≠ v)
    have hlift : GoodWithin C.graph
        ((contractionModel C.graph huv).expand (T.right : Set {w : C.Vertex // w ≠ v}))
        (T.separator.image f) a s :=
      hsource.lift_model hs (contractionModel C.graph huv) f (contractionModel_rooted C.graph huv)
    have hwithin : GoodWithin C.graph (R.right : Set C.Vertex)
        (T.separator.image Subtype.val) a s := hlift.mono_allowed (by
      intro x hx
      rw [contractionModel_expand] at hx
      exact hx)
    have hrigid : Rigid R a s := by
      unfold Rigid
      rw [hsep]
      exact good_induced_of_goodWithin hs hwithin
    exact hnone R hR hRrooted hRorder hrigid

/-- With second mass proved, minimality forces failure of the strict
first mass after contracting an edge with a deleted non-root endpoint. -/
theorem first_mass_fails_contraction {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) {u v : C.Vertex} (huv : C.graph.Adj u v) (hv : v ∉ C.roots) :
    (rho (contractEdge C.graph u v) (C.roots.subtype (fun w => w ≠ v))ᶜ : ℝ) ≤
      (massCoefficient m a s : ℝ) * (C.roots.subtype (fun w => w ≠ v))ᶜ.card := by
  let D := C.contracted u v
  by_contra hn
  have hfirst : (massCoefficient m a s : ℝ) * D.rootsᶜ.card < (rho D.graph D.rootsᶜ : ℝ) :=
    lt_of_not_ge hn
  have hmass : Massed D.graph D.roots (massCoefficient m a s : ℝ) :=
    ⟨hfirst, second_mass_contraction C hC hmin hs huv hv⟩
  have hsize : D.roots.card ≤ m := (C.contracted_roots_card u v hv).le.trans hC.1
  have hsmall : D.order < C.order := by
    have h : D.order + 1 = C.order := C.contracted_order u v
    omega
  have hgood := good_of_smaller_massed C hmin D hsize hsmall hmass
  exact not_good_contraction huv C.roots hv hs hC.2.2 hgood

/-- The paper's full degree/common-neighbour claim for any specified
non-root edge, after the structural contraction proof has been discharged. -/
theorem common_neighbours_minimal_counterexample {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (P : Finpartition C.roots) (hP : Admissible P a s)
    (hcross : ∀ p q : P.parts, p ≠ q → ∀ x ∈ p.val, ∀ y ∈ q.val, C.graph.Adj x y)
    {u v : C.Vertex} (huv : C.graph.Adj u v) (hv : v ∉ C.roots) :
    massCoefficient m a s + 1 ≤ C.graph.degree v ∧
      (u ∉ C.roots → massCoefficient m a s ≤ (commonNeighbours C.graph u v).card) ∧
      (u ∈ C.roots → massCoefficient m a s - s ≤ (commonNeighbours C.graph u v).card) :=
  common_neighbours_of_mass_drop huv C.roots hv (massCoefficient m a s) P hP hcross
    hC.2.1.1 (first_mass_fails_contraction C hC hmin hs huv hv)

end HadwigerConstant.Knitting
