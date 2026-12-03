import HadwigerConstant.Graph.MinorTransport
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Clique subgraphs as singleton clique models

The reserved-prefix argument7.4 uses that a graph with no K_h minor
has no K_h subgraph. The bridge below constructs its literal singleton
model, retaining the same vertices and edges.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- A clique subgraph gives the identical-order clique minor by singleton branches. -/
theorem hasCliqueMinor_of_isNClique {n : ℕ} {S : Finset V} (hS : G.IsNClique n S) :
    HasCliqueMinor G n := by
  classical
  let e : Fin n ≃ S := Fintype.equivOfCardEq (by simp [hS.card_eq])
  let f : (⊤ : SimpleGraph (Fin n)) →g G :=
    { toFun := fun i => (e i).val
      map_rel' := by
        intro i j hij
        have hne : i ≠ j := by simpa using hij
        exact hS.isClique (e i).property (e j).property
          (fun he => hne (e.injective (Subtype.ext he))) }
  exact ⟨(MinorModel.ofInjectiveHom f (Subtype.val_injective.comp e.injective)).toCliqueModel⟩

/-- Excluding a clique minor excludes the corresponding clique subgraph. -/
theorem cliqueFree_of_noCliqueMinor {n : ℕ} (hno : ¬ HasCliqueMinor G n) : G.CliqueFree n :=
  fun _ hS => hno (hasCliqueMinor_of_isNClique hS)

end HadwigerConstant.Graph
