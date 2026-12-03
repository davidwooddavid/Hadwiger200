import HadwigerConstant.Graph.Groups
import HadwigerConstant.Graph.ConnectedUnions
import HadwigerConstant.Knitting.Definitions

/-!
# Attaching a rooted clique to the realised junction groups

The final step of Lemma10.5 joins each designated group's connected
junction-and-path set to its prescribed rooted branch inside F.
All possible intersections with F are attachment roots. The proof below
checks connectedness, cross-disjointness and the inherited clique edges.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open Knitting
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]
variable {G : SimpleGraph V} {T : TerminalGroups V I} {A : Finset I}

/-- A junction realisation can meet the clique host only at the named
attachment roots. The rooted model then supplies the designated edges. -/
def attach_rooted_clique (F : Set V) (R : TerminalRealisation G T.terminals)
    (N : MinorModel G (⊤ : SimpleGraph A)) (hNwithin : ∀ i, N.branch i ⊆ F)
    (anchor : A → V) (hNroot : N.RootedAt anchor)
    (hRroot : ∀ i : A, anchor i ∈ R.model.branch i.val)
    (hintersection : ∀ i x, x ∈ R.model.branch i → x ∈ F → ∃ j : A, x = anchor j) :
    GroupRealisation G T A := by
  let branch (i : I) : Set V := R.model.branch i ∪ {x | ∃ h : i ∈ A, x ∈ N.branch ⟨i, h⟩}
  have hcross (i : I) (j : A) (hij : i ≠ j.val) : Disjoint (R.model.branch i) (N.branch j) := by
    apply Set.disjoint_left.mpr
    intro x hxR hxN
    obtain ⟨k, heq⟩ := hintersection i x hxR (hNwithin j hxN)
    by_cases hik : i = k.val
    · have hkj : k ≠ j := fun h => hij (hik.trans (congrArg Subtype.val h))
      exact Set.disjoint_left.mp (N.disjoint hkj) (hNroot k) (heq ▸ hxN)
    · exact Set.disjoint_left.mp (R.model.disjoint hik) hxR (heq.symm ▸ hRroot k)
  refine { branch := branch
           contains := fun i x hx => Or.inl (R.contains i hx)
           connected := ?_
           disjoint := ?_
           adjacent := ?_ }
  · intro i
    by_cases hi : i ∈ A
    · have heq : branch i = R.model.branch i ∪ N.branch ⟨i, hi⟩ := by
        ext x
        simp only [branch, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · rintro (h | ⟨_, h⟩)
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr ⟨hi, h⟩
      rw [heq]
      exact SimpleGraph.induce_union_connected (R.model.connected i).preconnected
        (N.connected ⟨i, hi⟩).preconnected ⟨anchor ⟨i, hi⟩, hRroot ⟨i, hi⟩, hNroot ⟨i, hi⟩⟩
    · have heq : branch i = R.model.branch i := by
        ext x
        simp [branch, hi]
      rw [heq]
      exact R.model.connected i
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    rcases hxi with hxi | ⟨hi, hxi⟩
    · rcases hxj with hxj | ⟨hj, hxj⟩
      · exact Set.disjoint_left.mp (R.model.disjoint hij) hxi hxj
      · exact Set.disjoint_left.mp (hcross i ⟨j, hj⟩ hij) hxi hxj
    · rcases hxj with hxj | ⟨hj, hxj⟩
      · exact Set.disjoint_left.mp (hcross j ⟨i, hi⟩ hij.symm) hxj hxi
      · have hne : (⟨i, hi⟩ : A) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
        exact Set.disjoint_left.mp (N.disjoint hne) hxi hxj
  · intro i hi j hj hij
    have hne : (⟨i, hi⟩ : A) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Subtype.val h)
    obtain ⟨x, hx, y, hy, hxy⟩ := N.adjacent ⟨i, hi⟩ ⟨j, hj⟩ (by simpa using hne)
    exact ⟨x, Or.inr ⟨hi, hx⟩, y, Or.inr ⟨hj, hy⟩, hxy⟩

end HadwigerConstant.Graph
