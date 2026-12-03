import HadwigerConstant.Wollan.CompletedNearPair
import HadwigerConstant.Wollan.TransferContainment
import HadwigerConstant.Wollan.InducedLift
import HadwigerConstant.Knitting.StrictRigid

/-!
# Wollan's strict-order rigid-separation reduction

The completed near pair has a least violating inner split. If its old
clique separator lies in the near side, the original mass condition fails.
Otherwise the proved target transfer produces a smaller rigid separation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

/-- If the old completed separator is on the near side of the inner
violation, that violation is already forbidden in the original graph. -/
theorem contradiction_of_completed_separator_near (C : FiniteRootedGraph.{u})
    (hC : Counterexample F mass C) (R : Separation C.graph)
    (hrooted : C.roots ⊆ R.left)
    (T : Separation (completedNearPair C R).graph)
    (hT : ViolatesMass (completedNearPair C R).graph (completedNearPair C R).roots
      mass T)
    (hX : R.separator ⊆ T.left.image Subtype.val) : False := by
  let T₀ := originalInnerSeparation C R T
  have hboundary : R.flip.separator ⊆ T₀.left.image Subtype.val := by
    intro v hv
    change v ∈ T.left.image Subtype.val
    exact hX (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv).2, (Finset.mem_inter.mp hv).1⟩)
  let L := R.flip.liftRight T₀ hboundary
  have hnontrivial : L.Nontrivial := R.flip.liftRight_nontrivial T₀ hboundary hT.1
  have hrootL : C.roots ⊆ L.left := by
    intro v hv
    let x : (R.left : Set C.Vertex) := ⟨v, hrooted hv⟩
    have hxroot : x ∈ (completedNearPair C R).roots := Finset.mem_subtype.mpr hv
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hT.2.1 hxroot, rfl⟩)
  have horderL : L.order < C.roots.card := by
    rw [R.flip.liftRight_order T₀ hboundary]
    have hrootcard := completedNearPair_roots_card C R hrooted
    have horderT := hT.2.2.1
    change T.order < C.roots.card
    omega
  have hfar : L.right \ L.left = (T.right \ T.left).image Subtype.val :=
    R.flip.liftRight_far T₀ hboundary
  have hY : ∀ x ∈ T.right \ T.left, x.val ∉ R.separator := by
    intro x hx hxX
    obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp (hX hxX)
    exact (Finset.mem_sdiff.mp hx).2 ((Subtype.ext heq : y = x) ▸ hy)
  have hrho := rho_completedNearPair_away_separator C R (T.right \ T.left) hY
  have hcard : ((T.right \ T.left).image Subtype.val).card = (T.right \ T.left).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hbound := hC.2.1.2 L hnontrivial hrootL horderL
  rw [hfar, hcard, ← hrho] at hbound
  exact not_lt_of_ge hbound hT.2.2.2

/-- If the old separator lies in the inner far side, completion transfers
its extracted goodness to a genuinely smaller rigid separation of G. -/
theorem smaller_rigid_of_completed_separator_far (C : FiniteRootedGraph.{u})
    (R : Separation C.graph) (hRcard : R.order ≤ Fintype.card W) (hrooted : C.roots ⊆ R.left) (hrigid : Rigid F R)
    (T : Separation (completedNearPair C R).graph)
    (hT : ViolatesMass (completedNearPair C R).graph (completedNearPair C R).roots
      mass T)
    (hfar : TargetGood ((completedNearPair C R).graph.induce
      (T.right : Set (completedNearPair C R).Vertex))
      (T.separator.subtype (fun v => v ∈ (T.right : Set (completedNearPair C R).Vertex))) F)
    (hX : R.separator ⊆ T.right.image Subtype.val) :
    ∃ L : Separation C.graph, L.Nontrivial ∧ C.roots ⊆ L.left ∧ L.order < C.roots.card ∧
      Rigid F L ∧ L.left.card < R.left.card := by
  let H := cliqueCompletion C.graph R.separator
  let B' : Finset C.Vertex := T.right.image Subtype.val
  let S' : Finset C.Vertex := T.separator.image Subtype.val
  have hinner : TargetGoodWithin (completedNearPair C R).graph
      (T.right : Set (completedNearPair C R).Vertex) T.separator F :=
    targetGoodWithin_of_induced (fun _ h => (Finset.mem_inter.mp h).2) hfar
  have hlift : TargetGoodWithin H (Subtype.val '' (T.right : Set (completedNearPair C R).Vertex)) S' F :=
    targetGoodWithin_lift_induced (G := H) hinner
  have hsource : TargetGoodWithin H (B' : Set C.Vertex) S' F := hlift.mono_allowed (by
    rintro v ⟨x, hx, rfl⟩
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have hinter : B' ∩ R.right = R.separator := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvB, hvR⟩ := Finset.mem_inter.mp hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hvB
      exact Finset.mem_inter.mpr ⟨x.property, hvR⟩
    · intro hv
      exact Finset.mem_inter.mpr ⟨hX hv, (Finset.mem_inter.mp hv).2⟩
  have hdest : TargetGoodWithin C.graph (R.right : Set C.Vertex) R.separator F :=
    Rigid.within F hrigid
  have hdest' : TargetGoodWithin C.graph (R.right : Set C.Vertex) (B' ∩ R.right) F := by
    rw [hinter]
    exact hdest
  have hsource' : TargetGoodWithin (cliqueCompletion C.graph (B' ∩ R.right))
      (B' : Set C.Vertex) S' F := by
    rw [hinter]
    exact hsource
  have hcard : (B' ∩ R.right).card ≤ Fintype.card W := by rw [hinter]; exact hRcard
  have hcombined := targetGoodWithin_of_completed_side B' R.right S' hcard hdest' hsource'
  let T₀ := originalInnerSeparation C R T
  have hboundary : R.separator ⊆ T₀.right.image Subtype.val := hX
  let L := R.extendFar T₀ hboundary
  have hnontrivial : L.Nontrivial := R.extendFar_nontrivial T₀ hboundary hT.1
  have hrootL : C.roots ⊆ L.left := by
    intro v hv
    let x : (R.left : Set C.Vertex) := ⟨v, hrooted hv⟩
    have hxroot : x ∈ (completedNearPair C R).roots := Finset.mem_subtype.mpr hv
    exact Finset.mem_image.mpr ⟨x, hT.2.1 hxroot, rfl⟩
  have horderL : L.order < C.roots.card := by
    rw [R.extendFar_order T₀ hboundary]
    have hrootcard := completedNearPair_roots_card C R hrooted
    have horderT := hT.2.2.1
    change T.order < C.roots.card
    omega
  have hwithin : TargetGoodWithin C.graph (L.right : Set C.Vertex) S' F :=
    hcombined.mono_allowed (by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ h)
  have hrigidL : Rigid F L := by
    unfold Rigid
    rw [R.extendFar_separator T₀ hboundary]
    have hSright : (S' : Set C.Vertex) ⊆ (L.right : Set C.Vertex) := by
      rw [show S' = L.separator from (R.extendFar_separator T₀ hboundary).symm]
      intro x hx
      exact (Finset.mem_inter.mp hx).2
    exact targetGood_induced_of_within hSright hwithin
  exact ⟨L, hnontrivial, hrootL, horderL, hrigidL,
    R.extendFar_left_card_lt T₀ hboundary hT.1⟩

/-- Both clique-side alternatives in Wollan's strict-order case. -/
theorem strict_order_rigid_reduction (C : FiniteRootedGraph.{u})
    (h : IsMinimal F mass C) (R : Separation C.graph) (hR : R.Nontrivial)
    (hrooted : C.roots ⊆ R.left) (horder : R.order < C.roots.card) (hrigid : Rigid F R) :
    ∃ L : Separation C.graph, L.Nontrivial ∧ C.roots ⊆ L.left ∧ L.order < C.roots.card ∧
      Rigid F L ∧ L.left.card < R.left.card := by
  obtain ⟨T, hT, hfar⟩ := completedNearPair_good_far_violation C h R hR hrooted horder hrigid
  let X : Finset (completedNearPair C R).Vertex :=
    R.separator.subtype (fun v => v ∈ (R.left : Set C.Vertex))
  have hclique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (completedNearPair C R).graph.Adj x y := by
    intro x hx y hy hxy
    refine Or.inr ⟨?_, Finset.mem_subtype.mp hx, Finset.mem_subtype.mp hy⟩
    exact fun heq => hxy (Subtype.ext heq)
  rcases T.clique_subset_side X hclique with hleft | hright
  · have hX : R.separator ⊆ T.left.image Subtype.val := by
      intro v hv
      let x : (completedNearPair C R).Vertex := ⟨v, (Finset.mem_inter.mp hv).1⟩
      exact Finset.mem_image.mpr ⟨x, hleft (Finset.mem_subtype.mpr hv), rfl⟩
    exact (contradiction_of_completed_separator_near C h.1 R hrooted T hT hX).elim
  · have hX : R.separator ⊆ T.right.image Subtype.val := by
      intro v hv
      let x : (completedNearPair C R).Vertex := ⟨v, (Finset.mem_inter.mp hv).1⟩
      exact Finset.mem_image.mpr ⟨x, hright (Finset.mem_subtype.mpr hv), rfl⟩
    exact smaller_rigid_of_completed_separator_far C R (horder.le.trans h.1.1)
      hrooted hrigid T hT hfar hX

end HadwigerConstant.Wollan
