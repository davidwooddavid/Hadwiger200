import HadwigerConstant.Wollan.StrictRigid
import HadwigerConstant.Wollan.EqualOrderRigid

/-!
# No small rigid separation in Wollan's minimum bad pair

Choose a rooted rigid split with least near side. The strict-order
and equal-order arguments each construct a smaller such split, giving
the exact rigidity exclusion needed by real-mass contraction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Knitting
open scoped Classical
universe u v
variable {W : Type v} [Fintype W] {F : SimpleGraph W} {mass : ℝ}

theorem no_small_rigid_separation (C : FiniteRootedGraph.{u}) (h : IsMinimal F mass C) :
    ∀ R : Separation C.graph, R.Nontrivial → C.roots ⊆ R.left → R.order ≤ C.roots.card →
      ¬ Rigid F R := by
  intro R₀ hR₀ hroot₀ horder₀ hrigid₀
  let P (R : Separation C.graph) : Prop :=
    R.Nontrivial ∧ C.roots ⊆ R.left ∧ R.order ≤ C.roots.card ∧ Rigid F R
  have hex : ∃ n, ∃ R : Separation C.graph, P R ∧ R.left.card = n :=
    ⟨R₀.left.card, R₀, ⟨hR₀, hroot₀, horder₀, hrigid₀⟩, rfl⟩
  obtain ⟨R, hR, hcardR⟩ := Nat.find_spec hex
  have hleast : ∀ L : Separation C.graph, P L → R.left.card ≤ L.left.card := by
    intro L hL
    rw [hcardR]
    exact Nat.find_min' hex ⟨L, hL, rfl⟩
  rcases hR with ⟨hRnontrivial, hrooted, horder, hrigid⟩
  have hsmaller : ∃ L : Separation C.graph, L.Nontrivial ∧ C.roots ⊆ L.left ∧
      L.order < C.roots.card ∧ Rigid F L ∧ L.left.card < R.left.card := by
    by_cases hstrict : R.order < C.roots.card
    · exact strict_order_rigid_reduction C h R hRnontrivial hrooted hstrict hrigid
    · have heq : R.order = C.roots.card := by omega
      exact smaller_rigid_separation_of_equal_order C.roots h.1.1 h.1.2.2 R
        hRnontrivial hrooted heq hrigid
  obtain ⟨L, hLnontrivial, hLrooted, hLorder, hLrigid, hlt⟩ := hsmaller
  exact not_lt_of_ge (hleast L ⟨hLnontrivial, hLrooted, hLorder.le, hLrigid⟩) hlt

end HadwigerConstant.Wollan
