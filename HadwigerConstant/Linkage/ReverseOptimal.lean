import HadwigerConstant.Linkage.ReversePairing
import HadwigerConstant.Linkage.OptimalLinkedSubgraph

/-! # Reversing the source's optimal S/T orientation -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

lemma reverseWith_sideMinimum (L : Partial G ends bound) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) (i : Fin k) :
    (L.reverseWith ends' h0 h1).sideMinimum i = L.sideMinimum i := by
  unfold sideMinimum
  rw [reverseWith_side, reverseWith_side]
  exact Nat.min_comm _ _

lemma IsOptimal.reverseWith (hL : L.IsOptimal i) (ends' : Fin k → Bool → V)
    (h0 : ∀ j, ends' j false = ends j true) (h1 : ∀ j, ends' j true = ends j false) :
    (L.reverseWith ends' h0 h1).IsOptimal i := by
  refine ⟨hL.minimum.reverseWith ends' h0 h1, reverseWith_unresolved L ends' h0 h1 i hL.unresolved, ?_, ?_⟩
  · rw [reverseWith_sideMinimum]
    exact hL.positive
  · intro K j hK hj hpos
    let J := K.reverseWith ends (fun l => (h1 l).symm) (fun l => (h0 l).symm)
    have hJ : J.IsMinimum := hK.reverseWith ends (fun l => (h1 l).symm) (fun l => (h0 l).symm)
    have hjJ : J.route j = none := reverseWith_unresolved K ends _ _ j hj
    have hposJ : 0 < J.sideMinimum j := by
      rw [reverseWith_sideMinimum]
      exact hpos
    have hh := hL.least J j hJ hjJ hposJ
    rw [reverseWith_sideMinimum] at hh
    rw [reverseWith_sideMinimum]
    exact hh

omit [Fintype V] [DecidableEq V] in
lemma reversed_ends_injective (hinj : Function.Injective (Function.uncurry ends)) :
    Function.Injective (Function.uncurry (fun j b => ends j (!b))) := by
  rintro ⟨j, b⟩ ⟨l, c⟩ h
  have he : (j, !b) = (l, !c) := @hinj (j, !b) (l, !c) h
  have hjl : j = l := congrArg (fun x : Fin k × Bool => x.1) he
  have hbc : (!b) = (!c) := congrArg (fun x : Fin k × Bool => x.2) he
  apply Prod.ext hjl
  cases b <;> cases c <;> simp_all

/-- The optimal-linkage conclusion with the source's S/T orientation
choice fully discharged by reversing the actual recorded paths. -/
theorem IsOptimal.exists_linked_induced_unoriented (hL : L.IsOptimal i)
    (hcriterion : DegreeLinkedStatement.{u}) (hk : 2 ≤ k)
    (hupper : bound ≤ 5) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    ∃ A : Finset V, Linked (G.induce (A : Set V)) k := by
  by_cases hsmall : (L.side i false).card ≤ (L.side i true).card
  · exact hL.exists_linked_induced hcriterion hk hsmall hupper hbound hinj horder hdegree
  · let ends' : Fin k → Bool → V := fun j b => ends j (!b)
    let K := L.reverseWith ends' (fun _ => rfl) (fun _ => rfl)
    have hK : K.IsOptimal i := hL.reverseWith ends' (fun _ => rfl) (fun _ => rfl)
    have hsmallK : (K.side i false).card ≤ (K.side i true).card := by
      rw [reverseWith_side, reverseWith_side]
      exact le_of_lt (Nat.lt_of_not_ge hsmall)
    exact hK.exists_linked_induced hcriterion hk hsmallK hupper hbound (reversed_ends_injective hinj) horder hdegree

end HadwigerConstant.Linkage.ThomasWollan.Partial
