import HadwigerConstant.Graph.Massed
import HadwigerConstant.Graph.MinorModel

/-!
# Partial rooted targets and the clique-plus-matching graph

Lemmas8.7--8.8 ask for a model of F[pi(X)] for every injection pi from
an actual root set X. The comap graph below is exactly that induced
image graph, with its vertices renamed back to the original roots.
This retains the precise root names without choosing an inverse image.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u v
variable {V : Type u} {W : Type v}

/-- A partial rooted F-model for the specified injection of actual roots. -/
def RootedTargetModel [DecidableEq V] (G : SimpleGraph V) (X : Finset V)
    (F : SimpleGraph W) (pi : X ↪ W) : Prop :=
  ∃ M : MinorModel G (F.comap pi), M.RootedAt Subtype.val

/-- Comap by an injection is the original graph induced on its image,
with exactly the original root-index names. -/
noncomputable def injectionComapIso (F : SimpleGraph W) {X : Type*} (pi : X ↪ W) :
    F.comap pi ≃g F.induce (Set.range pi) where
  toEquiv := Equiv.ofInjective pi pi.injective
  map_rel_iff' := by intro x y; rfl

/-- The exact universal rooted-target premise in8.7. This definition does
not assert the premise for any graph F or mass lambda. -/
def MassedRootedTargetStatement (F : SimpleGraph W) (h : ℕ) (mass : ℝ) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (X : Finset V),
    X.card ≤ h → Massed G X mass → ∀ pi : X ↪ W, RootedTargetModel G X F pi

/-- The branch labels of the disjoint union K_s+ell K_2. -/
abbrev CliqueMatchingLabels (s ell : ℕ) := Fin s ⊕ (Fin ell × Bool)

/-- The exact clique-and-matching target used in8.7--8.8. -/
def cliqueMatchingTarget (s ell : ℕ) : SimpleGraph (CliqueMatchingLabels s ell) where
  Adj x y := match x, y with
    | .inl i, .inl j => i ≠ j
    | .inr (i, b), .inr (j, c) => i = j ∧ b ≠ c
    | _, _ => False
  symm := ⟨by
    intro x y h
    cases x with
    | inl i => cases y with
      | inl j => exact Ne.symm h
      | inr j => exact h.elim
    | inr i => cases y with
      | inl j => exact h.elim
      | inr j => exact ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

lemma cliqueMatchingLabels_card (s ell : ℕ) :
    Fintype.card (CliqueMatchingLabels s ell) = s + 2 * ell := by
  simp [CliqueMatchingLabels, Nat.mul_comm]

@[simp] lemma cliqueMatchingTarget_clique_adj {s ell : ℕ} (i j : Fin s) :
    (cliqueMatchingTarget s ell).Adj (.inl i) (.inl j) ↔ i ≠ j := Iff.rfl

@[simp] lemma cliqueMatchingTarget_pair_adj {s ell : ℕ} (i j : Fin ell) (b c : Bool) :
    (cliqueMatchingTarget s ell).Adj (.inr (i, b)) (.inr (j, c)) ↔ i = j ∧ b ≠ c := Iff.rfl

end HadwigerConstant.Graph
