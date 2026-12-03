import HadwigerConstant.Knitting.Contained

/-!
# Preserving knitted realisations when adding graph edges

Section4 rules out universal subgraphs, including subgraphs that need not
be induced. A realisation in such a subgraph remains valid after adding
the other edges on the same vertices. Its branch sets and roots are unchanged.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

universe u v
variable {V : Type u} {I : Type v} {G H : SimpleGraph V} {F : SimpleGraph I}

/-- Adding host edges preserves the same actual minor branches. -/
def MinorModel.mono_host (M : MinorModel G F) (hGH : G ≤ H) : MinorModel H F where
  branch := M.branch
  connected i := by
    let f : G.induce (M.branch i) →g H.induce (M.branch i) :=
      { toFun := id, map_rel' := fun h => hGH h }
    exact (M.connected i).map f Function.surjective_id
  disjoint := M.disjoint
  adjacent := by
    intro i j hij
    obtain ⟨v, hv, w, hw, hvw⟩ := M.adjacent i j hij
    exact ⟨v, hv, w, hw, hGH hvw⟩

end HadwigerConstant.Graph

namespace HadwigerConstant.Knitting

universe u v
variable {V : Type u} {I : Type v} {G H : SimpleGraph V}

/-- The identical terminal branches remain a realisation after edge addition. -/
def TerminalRealisation.mono_edges {groups : I → Finset V}
    (R : TerminalRealisation G groups) (hGH : G ≤ H) : TerminalRealisation H groups where
  model := R.model.mono_host hGH
  contains := R.contains

/-- The side bound on branches also survives edge addition. -/
def ContainedRealisation.mono_edges {allowed : Set V} {groups : I → Finset V}
    (R : ContainedRealisation G allowed groups) (hGH : G ≤ H) :
    ContainedRealisation H allowed groups where
  toTerminalRealisation := R.toTerminalRealisation.mono_edges hGH
  within := R.within

lemma Good.mono_edges [DecidableEq V] {roots : Finset V} {a s : ℕ}
    (h : Good G roots a s) (hGH : G ≤ H) : Good H roots a s := by
  intro P hP
  obtain ⟨R⟩ := h P hP
  exact ⟨R.mono_edges hGH⟩

lemma GoodWithin.mono_edges [DecidableEq V] {allowed : Set V} {roots : Finset V} {a s : ℕ}
    (h : GoodWithin G allowed roots a s) (hGH : G ≤ H) : GoodWithin H allowed roots a s := by
  intro P hP
  obtain ⟨R⟩ := h P hP
  exact ⟨R.mono_edges hGH⟩

lemma Universal.mono_edges [Fintype V] [DecidableEq V] {m a s : ℕ}
    (h : Universal G m a s) (hGH : G ≤ H) : Universal H m a s :=
  ⟨h.1, fun S hS => (h.2 S hS).mono_edges hGH⟩

end HadwigerConstant.Knitting
