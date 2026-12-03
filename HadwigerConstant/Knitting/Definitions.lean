import HadwigerConstant.Graph.MinorModel
import Mathlib.Order.Partition.Finpartition

/-!
# The bounded-part knitting definitions

These definitions follow Section 4 preceding `next:partition-knitting`.
A realisation uses connected disjoint vertex sets containing the terminal
parts. Admissibility counts non-singleton parts and bounds each part size.
Goodness and universality use actual finite partitions.
-/

set_option autoImplicit false

namespace HadwigerConstant.Knitting

open Graph
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V}

/-- A terminal realisation is an edgeless model on the group labels with the
prescribed terminals contained in the corresponding connected branches. -/
structure TerminalRealisation (G : SimpleGraph V) (groups : I → Finset V) where
  model : MinorModel G (⊥ : SimpleGraph I)
  contains : ∀ i, (groups i : Set V) ⊆ model.branch i

namespace TerminalRealisation

/-- Restrict a realisation to an injectively indexed selection of groups. -/
def reindex {J : Type*} {groups : I → Finset V} (R : TerminalRealisation G groups)
    (f : J ↪ I) : TerminalRealisation G (groups ∘ f) where
  model :=
    { branch j := R.model.branch (f j)
      connected j := R.model.connected (f j)
      disjoint := fun _ _ h => R.model.disjoint (fun heq => h (f.injective heq))
      adjacent := by intro i j h; exact h.elim }
  contains j := R.contains (f j)

/-- Shrinking the terminal groups preserves the realising connected sets. -/
def shrink {groups smaller : I → Finset V} (R : TerminalRealisation G groups)
    (h : ∀ i, smaller i ⊆ groups i) : TerminalRealisation G smaller where
  model := R.model
  contains i _ hv := R.contains i (h i hv)

/-- Lifting a realisation through a model uses precisely the branch unions
of Section 3.1. The hypothesis explicitly tracks every original terminal. -/
def lift {W : Type*} {H : SimpleGraph W} {groups : I → Finset W}
    (R : TerminalRealisation H groups) (M : MinorModel G H) (target : I → Finset V)
    (hterminal : ∀ i v, v ∈ target i → ∃ w ∈ groups i, v ∈ M.branch w) :
    TerminalRealisation G target where
  model := M.comp R.model
  contains := by
    intro i v hv
    obtain ⟨w, hw, hvw⟩ := hterminal i v hv
    exact ⟨w, R.contains i hw, hvw⟩

/-- Terminal groups remain pairwise disjoint in every realisation. -/
lemma terminals_disjoint {groups : I → Finset V} (R : TerminalRealisation G groups) :
    Pairwise fun i j => Disjoint (groups i : Set V) (groups j : Set V) := by
  intro i j hij
  exact (R.model.disjoint hij).mono (R.contains i) (R.contains j)

end TerminalRealisation

/-- Admissibility on an actual finite partition in Section 4. -/
def Admissible [DecidableEq V] {S : Finset V} (P : Finpartition S) (a s : ℕ) : Prop :=
  (∀ p ∈ P.parts, p.card ≤ s) ∧ (P.parts.filter fun p => 2 ≤ p.card).card ≤ a

/-- A partition is realised by the paper's connected branch convention. -/
def Realises [DecidableEq V] {S : Finset V} (G : SimpleGraph V) (P : Finpartition S) : Prop :=
  Nonempty (TerminalRealisation G (fun p : P.parts => p.val))

/-- Section 4 goodness, before imposing the surrounding terminal-count bound. -/
def Good [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (a s : ℕ) : Prop :=
  ∀ P : Finpartition S, Admissible P a s → Realises G P

/-- Section 4 universality includes the lower bound on graph order. -/
def Universal [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m a s : ℕ) : Prop :=
  m ≤ Fintype.card V ∧ ∀ S : Finset V, S.card ≤ m → Good G S a s

/-- The unrestricted m-knitted property recalled in Section 3.1. -/
def Knitted [Fintype V] [DecidableEq V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  m ≤ Fintype.card V ∧ ∀ S : Finset V, S.card = m → ∀ P : Finpartition S, Realises G P

/-- Weaken the two admissibility budgets while retaining the same partition. -/
lemma Admissible.mono [DecidableEq V] {S : Finset V} {P : Finpartition S}
    {a b s t : ℕ} (h : Admissible P a s) (hab : a ≤ b) (hst : s ≤ t) :
    Admissible P b t := ⟨fun p hp => (h.1 p hp).trans hst, h.2.trans hab⟩

/-- A stronger admissibility class asks for realisations of more partitions. -/
lemma Good.mono [DecidableEq V] {S : Finset V} {a b s t : ℕ}
    (h : Good G S b t) (hab : a ≤ b) (hst : s ≤ t) : Good G S a s :=
  fun P hP => h P (hP.mono hab hst)

/-- Every partition of the empty set has no parts, so goodness is automatic. -/
lemma good_empty [DecidableEq V] (G : SimpleGraph V) (a s : ℕ) : Good G ∅ a s := by
  intro P _
  have hparts : P.parts = ∅ := P.parts_eq_empty_iff.mpr rfl
  letI : IsEmpty P.parts := ⟨fun i => by simpa [hparts] using i.property⟩
  exact ⟨
    { model :=
        { branch := fun i => isEmptyElim i
          connected := fun i => isEmptyElim i
          disjoint := by intro i; exact isEmptyElim i
          adjacent := by intro i; exact isEmptyElim i }
      contains := fun i => isEmptyElim i }⟩

end HadwigerConstant.Knitting
