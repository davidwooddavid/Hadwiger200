import HadwigerConstant.Graph.MinorModel

/-!
# Complete models at every prescribed root assignment

The fresh host in Lemma10.5 must contain a rooted complete model for
every injection of its branch labels. The property below permits any
finite label type. Its equivalence under label renaming ensures that
labels given by the designated groups express exactly a K_a model.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

universe u v w
variable {V : Type u} {I : Type v} {J : Type w} {G : SimpleGraph V}

/-- Rooted complete models for every injection of the branch labels. -/
def RootedComplete (G : SimpleGraph V) (I : Type v) : Prop :=
  ∀ r : I → V, Function.Injective r →
    ∃ N : MinorModel G (⊤ : SimpleGraph I), N.RootedAt r

/-- Relabel a complete model by an injection, retaining the exact branches. -/
def MinorModel.reindex_complete (N : MinorModel G (⊤ : SimpleGraph I)) (e : J ↪ I) :
    MinorModel G (⊤ : SimpleGraph J) where
  branch j := N.branch (e j)
  connected j := N.connected (e j)
  disjoint := fun _ _ h => N.disjoint (fun heq => h (e.injective heq))
  adjacent := by
    intro i j hij
    apply N.adjacent (e i) (e j)
    simpa only [SimpleGraph.top_adj] using (show e i ≠ e j from fun h => hij (e.injective h))

/-- The root-assignment property depends only on the number of labels. -/
theorem RootedComplete.relabel (h : RootedComplete G I) (e : J ≃ I) : RootedComplete G J := by
  intro r hr
  obtain ⟨N, hN⟩ := h (r ∘ e.symm) (hr.comp e.symm.injective)
  refine ⟨N.reindex_complete e.toEmbedding, ?_⟩
  intro j
  change r j ∈ N.branch (e j)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hN (e j)

/-- The paper's Fin a clique-model formulation gives exactly the complete
minor-model root-assignment property on those same labels. -/
theorem rootedComplete_of_clique_models {a : ℕ}
    (h : ∀ r : Fin a → V, Function.Injective r →
      ∃ N : CliqueModel G a, ∀ i, r i ∈ N.branch i) : RootedComplete G (Fin a) := by
  intro r hr
  obtain ⟨N, hN⟩ := h r hr
  exact ⟨N.toMinorModel, hN⟩

/-- Relabelling proves equivalence with the paper's K_a model convention. -/
theorem rootedComplete_iff_clique_models {a : ℕ} (e : I ≃ Fin a) :
    RootedComplete G I ↔
      ∀ r : Fin a → V, Function.Injective r →
        ∃ N : CliqueModel G a, ∀ i, r i ∈ N.branch i := by
  constructor
  · intro h r hr
    obtain ⟨N, hN⟩ := h.relabel e.symm r hr
    exact ⟨N.toCliqueModel, hN⟩
  · intro h
    exact (rootedComplete_of_clique_models h).relabel e

end HadwigerConstant.Graph
