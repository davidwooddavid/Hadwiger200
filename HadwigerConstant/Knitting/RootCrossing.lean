import HadwigerConstant.Knitting.UniversalObstruction
import HadwigerConstant.Graph.IncidentEdges

/-!
# A small rigid-separation obstruction forces a root crossing edge

Section4 needs a genuine edge between roots and non-roots in the final
partial degree sum. Otherwise the two sets form a rigid separation of
order zero, since its separator is empty and therefore automatically good.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- If no root/non-root edge exists, the two actual vertex sets form a
separation with empty separator. -/
def rootCutSeparation (roots : Finset V)
    (hnone : ∀ x ∈ roots, ∀ y ∈ rootsᶜ, ¬ G.Adj x y) : Separation G where
  left := roots
  right := rootsᶜ
  cover := by ext v; simp
  no_cross := fun x hx _ y hy _ => hnone x hx y hy

lemma rootCutSeparation_separator (roots : Finset V)
    (hnone : ∀ x ∈ roots, ∀ y ∈ rootsᶜ, ¬ G.Adj x y) :
    (rootCutSeparation roots hnone).separator = ∅ := by
  ext v
  simp [Separation.separator, rootCutSeparation]

/-- The only realisation demanded at an empty separator is the empty one. -/
lemma rootCutSeparation_rigid (roots : Finset V)
    (hnone : ∀ x ∈ roots, ∀ y ∈ rootsᶜ, ¬ G.Adj x y) (a s : ℕ) :
    Rigid (rootCutSeparation roots hnone) a s := by
  unfold Rigid
  rw [rootCutSeparation_separator]
  have he : (∅ : Finset V).subtype (fun v => v ∈ ((rootCutSeparation roots hnone).right : Set V)) = ∅ := by
    ext x
    simp only [Finset.mem_subtype, Finset.notMem_empty]
  rw [he]
  exact good_empty _ a s

/-- This is the root crossing asserted immediately before Section4's
averaging argument. The no-rigid-separation claim is its exact input. -/
theorem exists_root_crossing {roots : Finset V} {a s : ℕ}
    (hroots : roots.Nonempty) (hnonroots : rootsᶜ.Nonempty)
    (hnone : ∀ T : Separation G, T.Nontrivial → roots ⊆ T.left → T.order ≤ roots.card → ¬ Rigid T a s) :
    ∃ x ∈ roots, ∃ y ∈ rootsᶜ, G.Adj x y := by
  by_contra hnoedge
  push Not at hnoedge
  let T := rootCutSeparation roots hnoedge
  have hnontrivial : T.Nontrivial := by
    constructor
    · obtain ⟨v, hv⟩ := hroots
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun h => (Finset.mem_compl.mp h) hv⟩⟩
    · obtain ⟨v, hv⟩ := hnonroots
      exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, Finset.mem_compl.mp hv⟩⟩
  have horder : T.order ≤ roots.card := by
    rw [Separation.order, rootCutSeparation_separator]
    simp
  exact hnone T hnontrivial (Finset.Subset.refl _) horder (rootCutSeparation_rigid roots hnoedge a s)

/-- The crossing term in the partial degree sum is strictly positive. -/
theorem cut_edges_pos_of_no_rigid {roots : Finset V} {a s : ℕ}
    (hroots : roots.Nonempty) (hnonroots : rootsᶜ.Nonempty)
    (hnone : ∀ T : Separation G, T.Nontrivial → roots ⊆ T.left → T.order ≤ roots.card → ¬ Rigid T a s) :
    0 < edgeCount (cutGraph G rootsᶜ) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_root_crossing hroots hnonroots hnone
  apply Finset.card_pos.mpr
  refine ⟨s(x, y), ?_⟩
  simp [cutGraph, SimpleGraph.between_adj, hxy, hx, Finset.mem_compl.mp hy]

end HadwigerConstant.Knitting
