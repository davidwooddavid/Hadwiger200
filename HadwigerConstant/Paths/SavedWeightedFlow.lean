import HadwigerConstant.Paths.WeightedFlowOptimality

/-!
# The paper's zero-cost initial saved flow

Strict saved W--T paths are only reindexed by their prescribed W starts.
No path is replaced or shortened. The resulting zero-extra-source system
is routed in the same final-capacity network. Its used vertices and fixed
supplies are exactly those of the saved paths.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows

universe u
variable {V : Type u} {G : SimpleGraph V} {W C T : Finset V}

theorem exists_zero_system (Q : PathSystem G (W : Set V) (T : Set V) W.card)
    (hQ : Menger.IsABSystem Q) (havoid : ∀ v ∈ Q.vertices, v ∉ C) :
    ∃ P₀ : MixedSystem G W C T 0, P₀.vertices = Q.vertices := by
  let start : Fin W.card → W := fun i => ⟨(Q.path i).start, Q.start_mem i⟩
  have hinj : Function.Injective start := by
    intro i j hij
    exact Menger.starts_injective Q (congrArg Subtype.val hij)
  have hsurj : Function.Surjective start := by
    let e : W ≃ Fin W.card := Fintype.equivOfCardEq (by simp)
    have hself := Finite.surjective_of_injective (hinj.comp e.injective)
    intro w
    obtain ⟨v, hv⟩ := hself w
    exact ⟨e v, hv⟩
  let e : Fin W.card ≃ W := Equiv.ofBijective start ⟨hinj, hsurj⟩
  let P₀ : MixedSystem G W C T 0 := {
    path := fun i => i.elim (fun w => Q.path (e.symm w)) Fin.elim0
    start_Z := by
      intro w
      exact congrArg Subtype.val (e.apply_symm_apply w)
    start_C := fun k => Fin.elim0 k
    finish_T := by
      intro i
      cases i with
      | inl w => exact Q.finish_mem (e.symm w)
      | inr k => exact Fin.elim0 k
    disjoint := by
      intro i j hij
      cases i with
      | inl w =>
          cases j with
          | inl z =>
              apply Q.disjoint
              intro h
              exact hij (congrArg Sum.inl (e.symm.injective h))
          | inr k => exact Fin.elim0 k
      | inr k => exact Fin.elim0 k
    Z_only_start := by
      intro i v hv hW
      cases i with
      | inl w => exact (hQ (e.symm w)).2.2.1 v hv hW
      | inr k => exact Fin.elim0 k
    C_only_start := by
      intro i v hv hC
      cases i with
      | inl w => exact False.elim (havoid v ⟨e.symm w, hv⟩ hC)
      | inr k => exact Fin.elim0 k
    T_only_finish := by
      intro i v hv hT
      cases i with
      | inl w => exact (hQ (e.symm w)).2.2.2 v hv hT
      | inr k => exact Fin.elim0 k }
  refine ⟨P₀, ?_⟩
  ext v
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | inl w => exact ⟨e.symm w, hi⟩
    | inr k => exact Fin.elim0 k
  · rintro ⟨i, hi⟩
    exact ⟨.inl (e i), by simpa [P₀] using hi⟩

variable [Fintype V]

omit [Fintype V] in
theorem zero_flow_capacity (K : Finset V) (P₀ : MixedSystem G W C T 0) (a : ℕ) :
    (network G W C T K a).InCapacity (flow K P₀) := by
  intro e
  have h := flow_capacity K P₀ e
  cases e with
  | vertex v => exact h
  | graph u v =>
      by_cases hp : G.Adj u v ∧ u ∉ T ∧ v ∉ W ∪ C
      · simp only [if_pos hp] at h ⊢; omega
      · simpa only [if_neg hp] using h
  | gate v =>
      by_cases hp : v ∈ C
      · simp only [if_pos hp] at h ⊢; omega
      · simpa only [if_neg hp] using h
  | sink v =>
      by_cases hp : v ∈ T
      · simp only [if_pos hp] at h ⊢; omega
      · simpa only [if_neg hp] using h

theorem zero_flow_divergence (K : Finset V) (P₀ : MixedSystem G W C T 0) (a : ℕ) (x : Node V) :
    (network G W C T K a).divergence (flow K P₀) x =
      (∑ w : W, if Node.minus w.val = x then (1 : ℤ) else 0) -
        (if Node.sink = x then W.card else 0) := by
  have h := flow_divergence K P₀ x
  simpa only [Network.divergence, add_zero, Nat.cast_zero, ite_self, zero_sub] using h

theorem zero_flow_cost (K : Finset V) (P₀ : MixedSystem G W C T 0) (a : ℕ)
    (hK : P₀.vertices ⊆ (K : Set V)) : (network G W C T K a).totalCost (flow K P₀) = 0 := by
  have hweight : P₀.weight K = 0 := by
    rw [MixedSystem.weight, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvP, hvK⟩ := Finset.mem_sdiff.mp hv
    exact hvK (hK ((P₀.mem_vertexSet v).mp hvP))
  have h := flow_cost K P₀
  simpa only [Network.totalCost, hweight, Nat.cast_zero] using h

assert_no_sorry exists_zero_system
assert_no_sorry zero_flow_cost
#print axioms exists_zero_system

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
