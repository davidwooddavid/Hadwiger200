import HadwigerConstant.Graph.MinorModel

/-!
# Models of induced subgraphs and injective graph maps

The elementary minor monotonicity statements in Section 3.1 apply also to
induced subgraphs. This file supplies their singleton-branch models and
proves transport without identifying distinct vertices or changing roots.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Section 3.1: an injective graph homomorphism gives singleton branches. -/
def MinorModel.ofInjectiveHom (f : H →g G) (hf : Function.Injective f) :
    MinorModel G H where
  branch i := {f i}
  connected i := (singletonCliqueModel G (f i)).connected 0
  disjoint := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hij
    exact hf ((Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hy))
  adjacent := by
    intro i j hij
    exact ⟨f i, Set.mem_singleton _, f j, Set.mem_singleton _, f.map_adj hij⟩

/-- Every induced subgraph is a minor via its unchanged singleton vertices. -/
def inducedMinorModel (G : SimpleGraph V) (S : Set V) : MinorModel G (G.induce S) :=
  MinorModel.ofInjectiveHom
    { toFun := Subtype.val, map_rel' := fun h => h }
    Subtype.val_injective

/-- The model of an induced subgraph retains each named vertex as its root. -/
lemma inducedMinorModel_rootedAt (G : SimpleGraph V) (S : Set V) :
    (inducedMinorModel G S).RootedAt Subtype.val := fun _ => Set.mem_singleton _

/-- Lift a complete minor from an induced subgraph, as used throughout the paper. -/
lemma hasCliqueMinor_of_induce (G : SimpleGraph V) (S : Set V) {n : ℕ}
    (h : HasCliqueMinor (G.induce S) n) : HasCliqueMinor G n :=
  (inducedMinorModel G S).hasCliqueMinor h

lemma noCliqueMinor_induce (G : SimpleGraph V) (S : Set V) {n : ℕ}
    (h : ¬ HasCliqueMinor G n) : ¬ HasCliqueMinor (G.induce S) n :=
  fun hS => h (hasCliqueMinor_of_induce G S hS)

/-- The finite Hadwiger-number form of induced-subgraph monotonicity. -/
lemma hadwigerNumber_induce_le [Fintype V] (G : SimpleGraph V) (S : Set V)
    [Fintype S] : hadwigerNumber (G.induce S) ≤ hadwigerNumber G :=
  (inducedMinorModel G S).hadwigerNumber_le

end HadwigerConstant.Graph
