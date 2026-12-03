import Mathlib

/-!
# Clique models and the finite Hadwiger number

This file implements the definitions in the introduction and Section 3.1 of
`paper/main.tex`. Branch sets are nonempty connected vertex sets, pairwise
disjoint, with an edge between every two different branch sets. This is the
model formulation used throughout the paper, rather than a replacement proof.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u
variable {V : Type u} (G : SimpleGraph V)

/-- A `K_n` model, in precisely the branch-set convention of the paper. -/
structure CliqueModel (n : ℕ) where
  branch : Fin n → Set V
  connected : ∀ i, (G.induce (branch i)).Connected
  disjoint : Pairwise fun i j => Disjoint (branch i) (branch j)
  adjacent : ∀ i j, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y

/-- Existence of the complete minor in the branch-set formulation. -/
def HasCliqueMinor (n : ℕ) : Prop := Nonempty (CliqueModel G n)

namespace CliqueModel

variable {G} {n k : ℕ}

/-- A connected branch set has a vertex, including under mathlib's
nonempty convention for connectedness. -/
noncomputable def representative (M : CliqueModel G n) (i : Fin n) : V :=
  (Classical.choice (M.connected i).nonempty).val

lemma representative_mem (M : CliqueModel G n) (i : Fin n) :
    M.representative i ∈ M.branch i :=
  (Classical.choice (M.connected i).nonempty).property

lemma representative_injective (M : CliqueModel G n) :
    Function.Injective M.representative := by
  intro i j hij
  by_contra hne
  have hi := M.representative_mem i
  have hj := M.representative_mem j
  rw [← hij] at hj
  exact Set.disjoint_left.mp (M.disjoint hne) hi hj

/-- A clique model cannot have more branch sets than the graph has vertices. -/
theorem order_le_card [Fintype V] (M : CliqueModel G n) : n ≤ Fintype.card V := by
  simpa using Fintype.card_le_of_injective M.representative M.representative_injective

/-- Restrict a model to an injectively indexed subfamily of branch sets. -/
def reindex (M : CliqueModel G n) (f : Fin k ↪ Fin n) : CliqueModel G k where
  branch i := M.branch (f i)
  connected i := M.connected (f i)
  disjoint := by
    intro i j hij
    exact M.disjoint fun h => hij (f.injective h)
  adjacent := by
    intro i j hij
    exact M.adjacent (f i) (f j) fun h => hij (f.injective h)

end CliqueModel

/-- The null complete graph has the empty model in every graph. -/
def emptyCliqueModel : CliqueModel G 0 where
  branch i := Fin.elim0 i
  connected i := Fin.elim0 i
  disjoint := by intro i; exact Fin.elim0 i
  adjacent := by intro i; exact Fin.elim0 i

lemma hasCliqueMinor_zero : HasCliqueMinor G 0 := ⟨emptyCliqueModel G⟩

/-- A one-vertex branch gives a `K_1` model. -/
def singletonCliqueModel (v : V) : CliqueModel G 1 where
  branch _ := {v}
  connected _ := {
    preconnected := by
      intro x y
      have hx : x.val = v := Set.mem_singleton_iff.mp x.property
      have hy : y.val = v := Set.mem_singleton_iff.mp y.property
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst y
      exact SimpleGraph.Reachable.refl x
    nonempty := ⟨⟨v, by simp⟩⟩ }
  disjoint := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  adjacent := by
    intro i j hij
    exact (hij (Subsingleton.elim _ _)).elim

lemma hasCliqueMinor_one (v : V) : HasCliqueMinor G 1 := ⟨singletonCliqueModel G v⟩

lemma hasCliqueMinor_mono {n k : ℕ} (hkn : k ≤ n)
    (h : HasCliqueMinor G n) : HasCliqueMinor G k := by
  rcases h with ⟨M⟩
  let f : Fin k ↪ Fin n := ⟨Fin.castLE hkn, by
    intro i j hij
    apply Fin.ext
    exact congrArg (fun z : Fin n => z.val) hij⟩
  exact ⟨M.reindex f⟩

/-- The largest complete-minor order, with zero for the null graph.
The finite search is bounded by the vertex count, as justified above. -/
noncomputable def hadwigerNumber [Fintype V] : ℕ := by
  classical
  exact Nat.findGreatest (HasCliqueMinor G) (Fintype.card V)

lemma hadwigerNumber_le_card [Fintype V] : hadwigerNumber G ≤ Fintype.card V := by
  classical
  exact Nat.findGreatest_le _

lemma hasCliqueMinor_hadwigerNumber [Fintype V] :
    HasCliqueMinor G (hadwigerNumber G) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) (hasCliqueMinor_zero G)

lemma le_hadwigerNumber_of_model [Fintype V] {n : ℕ}
    (h : HasCliqueMinor G n) : n ≤ hadwigerNumber G := by
  classical
  exact Nat.le_findGreatest (h.some.order_le_card) h

/-- The defining maximum property of the Hadwiger number. -/
theorem hasCliqueMinor_iff_le_hadwigerNumber [Fintype V] {n : ℕ} :
    HasCliqueMinor G n ↔ n ≤ hadwigerNumber G := by
  constructor
  · exact le_hadwigerNumber_of_model G
  · intro h
    exact hasCliqueMinor_mono G h (hasCliqueMinor_hadwigerNumber G)

/-- This is the exact `t = had(G)+1` conversion used in Section 12. -/
theorem noCliqueMinor_iff_hadwigerNumber_lt [Fintype V] {t : ℕ} :
    ¬ HasCliqueMinor G t ↔ hadwigerNumber G < t := by
  rw [hasCliqueMinor_iff_le_hadwigerNumber]
  omega

lemma noCliqueMinor_succ_hadwigerNumber [Fintype V] :
    ¬ HasCliqueMinor G (hadwigerNumber G + 1) := by
  rw [noCliqueMinor_iff_hadwigerNumber_lt]
  omega

@[simp] theorem hadwigerNumber_of_isEmpty [Fintype V] [IsEmpty V] :
    hadwigerNumber G = 0 := by
  have h := hadwigerNumber_le_card G
  simpa using h

lemma one_le_hadwigerNumber [Fintype V] [Nonempty V] : 1 ≤ hadwigerNumber G :=
  le_hadwigerNumber_of_model G (hasCliqueMinor_one G (Classical.choice inferInstance))

end HadwigerConstant.Graph
