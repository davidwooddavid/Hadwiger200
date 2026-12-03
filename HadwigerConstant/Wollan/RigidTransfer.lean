import HadwigerConstant.Wollan.TransferAdjacency
import HadwigerConstant.Wollan.ContainedTargets
import HadwigerConstant.Knitting.SeparatorCompletion

/-!
# The constructed rooted-model transfer of Wollan Lemma3.2

The reverse truncation implication is proved by the source's actual
two-coloured matching, injective boundary labelling and reconstructed
branch unions. All intermediate data are constructed from side models.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v w
variable {V : Type u} {I : Type v} {W : Type w}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype W]
  {G H : SimpleGraph V} {F : SimpleGraph W}

theorem exists_rigid_transfer_data (A B Z : Finset V) (hZ : Z = A ∩ B)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (pi : I ↪ W) (M : MinorModel H (F.comap pi))
    (hr : M.RootedAt r) (hNear : ∀ i, M.branch i ⊆ (A : Set V))
    (hcard : Z.card ≤ Fintype.card W) (hFar : TargetGoodWithin G (B : Set V) Z F) :
    ∃ D : RigidTransferData G H F r pi,
      D.nearSide = A ∧ D.farSide = B ∧ D.separator = Z ∧ D.old = M := by
  let relation := transferRelation M Z hOriginal r hr
  obtain ⟨N⟩ := exists_neighbour_cover_matching relation Finset.univ Finset.univ
  obtain ⟨phi, hAnchor, hMatched⟩ := exists_boundary_labelling M Z hOriginal r hr
    (N.red ∪ N.blue) N.matching pi hcard
  obtain ⟨U, hU, hWithin⟩ := hFar phi
  exact ⟨{
    nearSide := A
    farSide := B
    separator := Z
    separator_eq := hZ
    original := hOriginal
    old := M
    old_roots := hr
    old_within := hNear
    matching := N
    label := phi
    anchor_label := hAnchor
    matched_label := hMatched
    far := U
    far_roots := hU
    far_within := hWithin }, rfl, rfl, rfl, rfl⟩

/-- The complete reverse rooted-model implication. Unlike its internal
data record, this theorem assumes only the original side models. -/
theorem rooted_model_of_rigid_side (A B Z : Finset V) (hZ : Z = A ∩ B)
    (hOriginal : ∀ x, x ∉ Z → ∀ y, H.Adj x y → G.Adj x y)
    (r : I → V) (pi : I ↪ W) (M : MinorModel H (F.comap pi))
    (hr : M.RootedAt r) (hNear : ∀ i, M.branch i ⊆ (A : Set V))
    (hcard : Z.card ≤ Fintype.card W) (hFar : TargetGoodWithin G (B : Set V) Z F) :
    ∃ N : MinorModel G (F.comap pi), N.RootedAt r := by
  obtain ⟨D, _⟩ := exists_rigid_transfer_data A B Z hZ hOriginal r pi M hr hNear hcard hFar
  exact ⟨D.toModel, D.toModel_rooted⟩

omit [Fintype I] [DecidableEq I] in
/-- All partial rooted targets transfer from the clique-completed near
side through a rigid far side, as in Wollan Lemma3.2. -/
theorem targetGood_of_completed_side (A B X : Finset V)
    (hcard : (A ∩ B).card ≤ Fintype.card W)
    (hFar : TargetGoodWithin G (B : Set V) (A ∩ B) F)
    (hNear : TargetGoodWithin (Knitting.cliqueCompletion G (A ∩ B)) (A : Set V) X F) :
    TargetGood G X F := by
  intro pi
  obtain ⟨M, hr, hM⟩ := hNear pi
  exact rooted_model_of_rigid_side A B (A ∩ B) rfl
    (fun _ hx _ hxy => Knitting.cliqueCompletion_original_of_outside (A ∩ B) hx hxy)
    Subtype.val pi M hr hM hcard hFar

end HadwigerConstant.Wollan
