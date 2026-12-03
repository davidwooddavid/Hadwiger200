import HadwigerConstant.Graph.CliqueModel

/-!
# Minor models and lifting through a model

This file follows the model definition in Section 3.1. Composition replaces
each branch of the second model by the union of the corresponding branches
of the first model. The connectivity proof lifts a walk one edge at a time.
This is also the rooted lifting operation used in Section 10.2.
-/

set_option autoImplicit false

namespace HadwigerConstant.Graph

universe u v w
variable {V : Type u} {W : Type v} {U : Type w}
variable {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- Section 3.1: a model of `H` in `G`. Connectedness includes nonemptiness. -/
structure MinorModel (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : W → Set V
  connected : ∀ i, (G.induce (branch i)).Connected
  disjoint : Pairwise fun i j => Disjoint (branch i) (branch j)
  adjacent : ∀ i j, H.Adj i j → ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y

namespace MinorModel

variable (M : MinorModel G H)

/-- Root assignments in Section 3.1. Injectivity follows from the model. -/
def RootedAt (r : W → V) : Prop := ∀ i, r i ∈ M.branch i

lemma rootedAt_injective {r : W → V} (hr : M.RootedAt r) : Function.Injective r := by
  intro i j heq
  by_contra hne
  exact Set.disjoint_left.mp (M.disjoint hne) (hr i) (heq ▸ hr j)

/-- The branch union used to lift a vertex set through a model. -/
def expand (S : Set W) : Set V := {x | ∃ i ∈ S, x ∈ M.branch i}

lemma branch_subset_expand {S : Set W} {i : W} (hi : i ∈ S) :
    M.branch i ⊆ M.expand S := fun _ hx => ⟨i, hi, hx⟩

/-- Inclusion of a branch into its expanded union, as a mathlib graph homomorphism. -/
def branchHom {S : Set W} {i : W} (hi : i ∈ S) :
    G.induce (M.branch i) →g G.induce (M.expand S) where
  toFun x := ⟨x.val, M.branch_subset_expand hi x.property⟩
  map_rel' h := h

/-- Lift reachability inside one branch to the branch union. -/
lemma reachable_same_branch {S : Set W} {i : W} (hi : i ∈ S)
    {x y : V} (hx : x ∈ M.branch i) (hy : y ∈ M.branch i) :
    (G.induce (M.expand S)).Reachable
      ⟨x, M.branch_subset_expand hi hx⟩ ⟨y, M.branch_subset_expand hi hy⟩ := by
  exact ((M.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩).map (M.branchHom hi)

/-- An edge in the minor lifts to reachability between any vertices in its branches. -/
lemma reachable_of_edge {S : Set W} {i j : W} (hi : i ∈ S) (hj : j ∈ S)
    (hij : H.Adj i j) {x y : V} (hx : x ∈ M.branch i) (hy : y ∈ M.branch j) :
    (G.induce (M.expand S)).Reachable
      ⟨x, M.branch_subset_expand hi hx⟩ ⟨y, M.branch_subset_expand hj hy⟩ := by
  obtain ⟨a, ha, b, hb, hab⟩ := M.adjacent i j hij
  have hleft := M.reachable_same_branch hi hx ha
  have hright := M.reachable_same_branch hj hb hy
  have hedge : (G.induce (M.expand S)).Adj
      ⟨a, M.branch_subset_expand hi ha⟩ ⟨b, M.branch_subset_expand hj hb⟩ := hab
  exact hleft.trans (hedge.reachable.trans hright)

/-- Lift a walk by expanding its vertices into connected branch sets. -/
lemma reachable_of_walk {S : Set W} {i j : S} (p : (H.induce S).Walk i j)
    {x y : V} (hx : x ∈ M.branch i.val) (hy : y ∈ M.branch j.val) :
    (G.induce (M.expand S)).Reachable
      ⟨x, M.branch_subset_expand i.property hx⟩
      ⟨y, M.branch_subset_expand j.property hy⟩ := by
  induction p generalizing x with
  | @nil i => exact M.reachable_same_branch i.property hx hy
  | @cons i j k hij p ih =>
      obtain ⟨b⟩ := (M.connected j.val).nonempty
      exact (M.reachable_of_edge i.property j.property hij hx b.property).trans
        (ih b.property hy)

/-- Section 3.1: expanding a nonempty connected set through a model preserves connectivity. -/
theorem connected_expand {S : Set W} (hS : (H.induce S).Connected) :
    (G.induce (M.expand S)).Connected := by
  refine { preconnected := ?_, nonempty := ?_ }
  · intro x y
    obtain ⟨i, hi, hxi⟩ := x.property
    obtain ⟨j, hj, hyj⟩ := y.property
    obtain ⟨p⟩ := hS.preconnected ⟨i, hi⟩ ⟨j, hj⟩
    exact M.reachable_of_walk p hxi hyj
  · obtain ⟨i⟩ := hS.nonempty
    obtain ⟨x⟩ := (M.connected i.val).nonempty
    exact ⟨⟨x.val, i.val, i.property, x.property⟩⟩

/-- Disjoint sets of minor vertices expand to disjoint sets of host vertices. -/
theorem disjoint_expand {S T : Set W} (hST : Disjoint S T) :
    Disjoint (M.expand S) (M.expand T) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨i, hi, hxi⟩ ⟨j, hj, hxj⟩
  by_cases heq : i = j
  · subst j
    exact Set.disjoint_left.mp hST hi hj
  · exact Set.disjoint_left.mp (M.disjoint heq) hxi hxj

/-- Section 3.1: transitivity of models, using unions of branch sets. -/
def comp (N : MinorModel H K) : MinorModel G K where
  branch i := M.expand (N.branch i)
  connected i := M.connected_expand (N.connected i)
  disjoint := fun _ _ h => M.disjoint_expand (N.disjoint h)
  adjacent := by
    intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := N.adjacent i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent a b hab
    exact ⟨x, ⟨a, ha, hx⟩, y, ⟨b, hb, hy⟩, hxy⟩

/-- Section 10.2: a rooted model lifts through a model preserving its assigned roots. -/
lemma comp_rootedAt (N : MinorModel H K) {r : U → W} {s : U → V}
    (hr : N.RootedAt r) (hs : ∀ i, s i ∈ M.branch (r i)) :
    (M.comp N).RootedAt s := fun i => ⟨r i, hr i, hs i⟩

end MinorModel

/-- A clique model is a model of the complete graph on its labels. -/
def CliqueModel.toMinorModel {n : ℕ} (M : CliqueModel G n) :
    MinorModel G (⊤ : SimpleGraph (Fin n)) where
  branch := M.branch
  connected := M.connected
  disjoint := M.disjoint
  adjacent := fun i j hij => M.adjacent i j (by simpa using hij)

/-- The converse uses the same branch sets and the same adjacency witnesses. -/
def MinorModel.toCliqueModel {n : ℕ} (M : MinorModel G (⊤ : SimpleGraph (Fin n))) :
    CliqueModel G n where
  branch := M.branch
  connected := M.connected
  disjoint := M.disjoint
  adjacent := fun i j hij => M.adjacent i j (by simpa using hij)

/-- A clique model in a minor lifts to a clique model in the host. -/
theorem MinorModel.hasCliqueMinor (M : MinorModel G H) {n : ℕ}
    (h : HasCliqueMinor H n) : HasCliqueMinor G n := by
  obtain ⟨N⟩ := h
  exact ⟨(M.comp N.toMinorModel).toCliqueModel⟩

/-- The Hadwiger number cannot increase on taking a minor, as used in Section 3.1. -/
theorem MinorModel.hadwigerNumber_le [Fintype V] [Fintype W] (M : MinorModel G H) :
    hadwigerNumber H ≤ hadwigerNumber G := by
  exact le_hadwigerNumber_of_model G (M.hasCliqueMinor (hasCliqueMinor_hadwigerNumber H))

end HadwigerConstant.Graph
