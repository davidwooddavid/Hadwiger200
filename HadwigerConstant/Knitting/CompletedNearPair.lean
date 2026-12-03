import HadwigerConstant.Knitting.MinimalityConsequences
import HadwigerConstant.Knitting.SeparatorCompletion
import HadwigerConstant.Knitting.UniversalObstruction
import HadwigerConstant.Graph.SeparationLeftExtension
import HadwigerConstant.Graph.SeparationClique

/-!
# The bad completed near pair in the strict-order rigidity case

Section4 completes a rigid separator X of order<|S| and deletes the
original far vertices. Its strict first mass survives, while goodness
would transfer back to the original pair. Minimality therefore produces
a violating inner split whose extracted far pair is good.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u

/-- The actual completed near-side graph, with unchanged finite root names. -/
noncomputable def completedNearPair (C : FiniteRootedGraph.{u}) (R : Separation C.graph) :
    FiniteRootedGraph.{u} :=
  { C.induced R.left C.roots with
    graph := (cliqueCompletion C.graph R.separator).induce (R.left : Set C.Vertex) }

lemma completedNearPair_order (C : FiniteRootedGraph.{u}) (R : Separation C.graph) :
    (completedNearPair C R).order = R.left.card := FiniteRootedGraph.induced_order C R.left C.roots

lemma completedNearPair_roots_card (C : FiniteRootedGraph.{u}) (R : Separation C.graph)
    (hrooted : C.roots ⊆ R.left) : (completedNearPair C R).roots.card = C.roots.card :=
  FiniteRootedGraph.induced_roots_card C R.left C.roots hrooted

lemma le_cliqueCompletion {V : Type u} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) :
    G ≤ cliqueCompletion G X := fun _ _ h => Or.inl h

/-- The completed near-side pair cannot be good, by the proved completion
observation and the original rigid far side. -/
lemma completedNearPair_not_good {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C) (hs : 1 ≤ s) (R : Separation C.graph)
    (hrooted : C.roots ⊆ R.left) (hrigid : Rigid R a s) :
    ¬ Good (completedNearPair C R).graph (completedNearPair C R).roots a s := by
  intro hgood
  apply hC.2.2
  exact completion_observation_induced R.left R.right C.roots hrooted hs hrigid hgood

/-- The explicit strict first mass of that completed pair is the displayed
subtraction in the strict-order case of the paper. -/
lemma completedNearPair_first_mass {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C) (R : Separation C.graph) (hR : R.Nontrivial)
    (hrooted : C.roots ⊆ R.left) (horder : R.order < C.roots.card) :
    (massCoefficient m a s : ℝ) * (completedNearPair C R).rootsᶜ.card <
      (rho (completedNearPair C R).graph (completedNearPair C R).rootsᶜ : ℝ) := by
  exact R.first_mass_near_roots C.roots hrooted (massCoefficient m a s : ℝ) hC.2.1.1
    (hC.2.1.2 R hR hrooted horder) (le_cliqueCompletion C.graph R.separator)

/-- Minimality produces the literal violating split in the completed near
pair, with a good induced far side. No structural conclusion is assumed. -/
theorem completedNearPair_good_far_violation {m a s : ℕ} (C : FiniteRootedGraph.{u})
    (hC : MassedCounterexample m a s C)
    (hmin : ∀ D : FiniteRootedGraph.{u}, MassedCounterexample m a s D → C.order ≤ D.order)
    (hs : 1 ≤ s) (R : Separation C.graph) (hR : R.Nontrivial)
    (hrooted : C.roots ⊆ R.left) (horder : R.order < C.roots.card) (hrigid : Rigid R a s) :
    ∃ T : Separation (completedNearPair C R).graph,
      ViolatesMass (completedNearPair C R).graph (completedNearPair C R).roots
        (massCoefficient m a s : ℝ) T ∧
      Good ((completedNearPair C R).graph.induce (T.right : Set (completedNearPair C R).Vertex))
        (T.separator.subtype (fun v => v ∈ (T.right : Set (completedNearPair C R).Vertex))) a s := by
  let D := completedNearPair C R
  have hDsize : D.roots.card ≤ m := by
    rw [completedNearPair_roots_card C R hrooted]
    exact hC.1
  have hDsmall : D.order < C.order := by
    rw [completedNearPair_order]
    exact R.flip.right_card_lt ⟨hR.2, hR.1⟩
  obtain ⟨T, hT, hTmin⟩ := exists_minimal_mass_violation D.roots (massCoefficient m a s : ℝ)
    (violation_of_smaller_bad_pair C hmin D hDsize hDsmall
      (completedNearPair_not_good C hC hs R hrooted hrigid)
      (completedNearPair_first_mass C hC R hR hrooted horder))
  exact ⟨T, hT, good_far_side_of_minimal_violation C hmin D hDsize hDsmall.le T hT hTmin⟩

/-- Far vertices outside the completed separator see exactly their original
edges, and no such incident edge escapes the original near side. -/
theorem rho_completedNearPair_away_separator (C : FiniteRootedGraph.{u}) (R : Separation C.graph)
    (Y : Finset (completedNearPair C R).Vertex)
    (hY : ∀ x ∈ Y, x.val ∉ R.separator) :
    rho (completedNearPair C R).graph Y = rho C.graph (Y.image Subtype.val) := by
  let H := cliqueCompletion C.graph R.separator
  have hclosed : ∀ x ∈ Y, ∀ w, H.Adj x.val w → w ∈ (R.left : Set C.Vertex) := by
    intro x hx w hxw
    have hadj : C.graph.Adj x.val w := cliqueCompletion_original_of_outside R.separator (hY x hx) hxw
    by_contra hw
    have hwR : w ∈ R.right := (R.mem_left_or_right w).resolve_left hw
    have hxR : x.val ∉ R.right := fun h => hY x hx (Finset.mem_inter.mpr ⟨x.property, h⟩)
    exact R.no_cross x.val x.property hxR w hwR hw hadj
  have hrestrict : rho (completedNearPair C R).graph Y = rho H (Y.image Subtype.val) :=
    rho_induce_closed H Y hclosed
  have hdisjoint : Disjoint (Y.image Subtype.val) R.separator := by
    apply Finset.disjoint_left.mpr
    intro v hv hvX
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact hY x hx hvX
  have hadded : ∀ v w, H.Adj v w → C.graph.Adj v w ∨ v ∈ R.separator ∧ w ∈ R.separator := by
    intro v w h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2.1, h.2.2⟩
  have hrho : rho C.graph (Y.image Subtype.val) = rho H (Y.image Subtype.val) :=
    rho_eq_of_root_addition R.separator (Y.image Subtype.val) hdisjoint
      (le_cliqueCompletion C.graph R.separator) hadded
  exact hrestrict.trans hrho.symm

end HadwigerConstant.Knitting
