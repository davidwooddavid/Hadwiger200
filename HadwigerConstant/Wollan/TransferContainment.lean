import HadwigerConstant.Wollan.RigidTransfer

/-!
# The rigid transfer stays inside its two actual sides

Wollan's nested strict-separation argument uses the reconstructed model
inside the union of the new near side and the old rigid far side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v w
variable {V : Type u} {I : Type v} {W : Type w}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] [Fintype W]
  {G H : SimpleGraph V} {F : SimpleGraph W}

namespace RigidTransferData
variable {r : I → V} {pi : I ↪ W} (D : RigidTransferData G H F r pi)

theorem bundle_within (p : D.Port) : D.bundle p ⊆ ((D.nearSide ∪ D.farSide : Finset V) : Set V) := by
  intro x hx
  rcases hx with hx | hx
  · exact Finset.mem_union_left _ (D.old_within p.1.val
      (modelPiece_subset D.old D.separator D.original p hx))
  · exact Finset.mem_union_right _ (D.far_within (portAt D.old D.separator p) hx)

theorem base_within (i : I) : D.base i ⊆ ((D.nearSide ∪ D.farSide : Finset V) : Set V) := by
  by_cases hi : (modelBoundary D.old D.separator i).Nonempty
  · rw [D.base_touch ⟨i, hi⟩]
    exact D.bundle_within _
  · rw [D.base_free ⟨i, hi⟩]
    exact fun _ hx => Finset.mem_union_left _ (D.old_within i hx)

theorem toModel_within (i : I) :
    D.toModel.branch i ⊆ ((D.nearSide ∪ D.farSide : Finset V) : Set V) := by
  intro x hx
  rcases hx with hx | ⟨p, _, hx⟩
  · exact D.base_within i hx
  · exact D.bundle_within p.val hx

end RigidTransferData

omit [Fintype I] [DecidableEq I] in
theorem targetGoodWithin_of_completed_side (A B X : Finset V)
    (hcard : (A ∩ B).card ≤ Fintype.card W)
    (hFar : TargetGoodWithin G (B : Set V) (A ∩ B) F)
    (hNear : TargetGoodWithin (Knitting.cliqueCompletion G (A ∩ B)) (A : Set V) X F) :
    TargetGoodWithin G ((A ∪ B : Finset V) : Set V) X F := by
  intro pi
  obtain ⟨M, hr, hM⟩ := hNear pi
  obtain ⟨D, hA, hB, _, _⟩ := exists_rigid_transfer_data A B (A ∩ B) rfl
    (fun _ hx _ hxy => Knitting.cliqueCompletion_original_of_outside (A ∩ B) hx hxy)
    Subtype.val pi M hr hM hcard hFar
  refine ⟨D.toModel, D.toModel_rooted, ?_⟩
  intro i v hv
  have h := D.toModel_within i hv
  simpa only [hA, hB] using h

end HadwigerConstant.Wollan
