import HadwigerConstant.Graph.Separation

/-!
# A separator cannot split a clique

The rigid-separation argument in Section4 completes the old separator X
to a clique. Every later separation therefore contains all of X in one
side, which determines which of the two contradiction constructions applies.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph.Separation

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A clique lies in one side of any separation, including when the clique
is empty or has a single vertex. -/
lemma clique_subset_side (T : Separation G) (X : Finset V)
    (hclique : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y) :
    X ⊆ T.left ∨ X ⊆ T.right := by
  classical
  by_cases hleft : X ⊆ T.left
  · exact Or.inl hleft
  · right
    obtain ⟨x, hx, hxl⟩ := Finset.not_subset.mp hleft
    have hxr : x ∈ T.right := (T.mem_left_or_right x).resolve_left hxl
    intro y hy
    by_contra hyr
    have hyl : y ∈ T.left := (T.mem_left_or_right y).resolve_right hyr
    have hne : y ≠ x := fun h => hyr (h ▸ hxr)
    exact T.no_cross y hyl hyr x hxr hxl (hclique y hy x hx hne)

end HadwigerConstant.Graph.Separation
