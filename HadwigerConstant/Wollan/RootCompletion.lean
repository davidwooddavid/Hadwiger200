import HadwigerConstant.Wollan.Targets
import HadwigerConstant.Graph.RootAugmentation

/-!
# Completing only root pairs absent from the fixed target

The root-edge maximum step in Thomas--Wollan completes every pair of
roots that is not a required target edge. Such an added edge cannot
occur inside a rooted branch or realise a required target adjacency.
Thus the same fixed failed assignment remains failed.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V]
  {G : SimpleGraph V} {F : SimpleGraph W} {X : Finset V}

def rootNonedgeCompletion (G : SimpleGraph V) (F : SimpleGraph W) (pi : X ↪ W) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ ∃ x y : X,
    x.val = a ∧ y.val = b ∧ x ≠ y ∧ ¬ F.Adj (pi x) (pi y)
  symm := ⟨by
    intro a b hab
    rcases hab with hab | ⟨x, y, hxa, hyb, hne, hnot⟩
    · exact Or.inl hab.symm
    · exact Or.inr ⟨y, x, hyb, hxa, hne.symm, fun hyx => hnot hyx.symm⟩⟩
  loopless := ⟨by
    intro a ha
    rcases ha with ha | ⟨x, y, hxa, hya, hne, _⟩
    · exact G.loopless.irrefl a ha
    · exact hne (Subtype.ext (hxa.trans hya.symm))⟩

theorem le_rootNonedgeCompletion (pi : X ↪ W) : G ≤ rootNonedgeCompletion G F pi :=
  fun _ _ h => Or.inl h

theorem rootNonedgeCompletion_root_addition (pi : X ↪ W) (a b : V)
    (h : (rootNonedgeCompletion G F pi).Adj a b) : G.Adj a b ∨ a ∈ X ∧ b ∈ X := by
  rcases h with h | ⟨x, y, hxa, hyb, _, _⟩
  · exact Or.inl h
  · exact Or.inr ⟨hxa ▸ x.property, hyb ▸ y.property⟩

theorem rooted_branch_root_index {H : SimpleGraph X} (M : MinorModel G H)
    (hr : M.RootedAt Subtype.val) (i x : X) (hx : x.val ∈ M.branch i) : x = i := by
  by_contra hne
  exact Set.disjoint_left.mp (M.disjoint hne) (hr x) hx

def model_of_rootNonedgeCompletion (pi : X ↪ W)
    (M : MinorModel (rootNonedgeCompletion G F pi) (F.comap pi))
    (hr : M.RootedAt Subtype.val) : MinorModel G (F.comap pi) where
  branch := M.branch
  connected i := by
    let f : (rootNonedgeCompletion G F pi).induce (M.branch i) →g G.induce (M.branch i) :=
      { toFun := id
        map_rel' := by
          intro a b hab
          rcases hab with hab | ⟨x, y, hxa, hyb, hne, _⟩
          · exact hab
          · have hxi := rooted_branch_root_index M hr i x (hxa.symm ▸ a.property)
            have hyi := rooted_branch_root_index M hr i y (hyb.symm ▸ b.property)
            exact (hne (hxi.trans hyi.symm)).elim }
    exact (M.connected i).map f Function.surjective_id
  disjoint := M.disjoint
  adjacent := by
    intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := M.adjacent i j hij
    refine ⟨a, ha, b, hb, ?_⟩
    rcases hab with hab | ⟨x, y, hxa, hyb, _, hnot⟩
    · exact hab
    · have hxi := rooted_branch_root_index M hr i x (hxa.symm ▸ ha)
      have hyj := rooted_branch_root_index M hr j y (hyb.symm ▸ hb)
      exact (hnot (by simpa only [SimpleGraph.comap_adj, hxi, hyj] using hij)).elim

theorem rootedTargetModel_of_rootNonedgeCompletion (pi : X ↪ W)
    (h : RootedTargetModel (rootNonedgeCompletion G F pi) X F pi) : RootedTargetModel G X F pi := by
  obtain ⟨M, hr⟩ := h
  exact ⟨model_of_rootNonedgeCompletion pi M hr, hr⟩

end HadwigerConstant.Wollan
