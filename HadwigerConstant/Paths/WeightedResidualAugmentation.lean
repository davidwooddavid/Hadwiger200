import HadwigerConstant.Paths.SavedWeightedFlow

/-!
# The actual signed saved-to-final residual augmentation

All reversed saved arcs are retained with their labels. The initial flow
has cost zero, common flow is cancelled arc by arc, every fixed W supply
cancels, and the remaining gate/sink imbalance is exactly a. The proved
final-flow certificate certifies this augmentation as a genuine minimum
in the literal initial residual network.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T K : Finset V} {a : ℕ}

noncomputable abbrev initialResidual (K : Finset V) (P₀ : MixedSystem G W C T 0) (a : ℕ) :=
  (network G W C T K a).residual (flow K P₀)

noncomputable def augmentation (K : Finset V) (P₀ : MixedSystem G W C T 0)
    (P : MixedSystem G W C T a) : (Arc V × Bool) → ℕ :=
  (network G W C T K a).difference (flow K P₀) (flow K P)

omit [Fintype V] in
theorem augmentation_cancellation (P₀ : MixedSystem G W C T 0) (P : MixedSystem G W C T a)
    (e : Arc V) : flow K P₀ e + augmentation K P₀ P (e, true) -
      augmentation K P₀ P (e, false) = flow K P e :=
  (network G W C T K a).difference_cancellation _ _ e

omit [Fintype V] in
theorem augmentation_capacity (P₀ : MixedSystem G W C T 0) (P : MixedSystem G W C T a) :
    (initialResidual K P₀ a).InCapacity (augmentation K P₀ P) :=
  (network G W C T K a).difference_capacity _ _ (zero_flow_capacity K P₀ a) (flow_capacity K P)

/-- Every fixed W supply cancels, including supplies on saved paths that were rerouted. -/
theorem augmentation_divergence (P₀ : MixedSystem G W C T 0) (P : MixedSystem G W C T a)
    (x : Node V) : (initialResidual K P₀ a).divergence (augmentation K P₀ P) x =
      (if x = Node.gate then (a : ℤ) else 0) - (if x = Node.sink then a else 0) := by
  unfold augmentation
  rw [Network.difference_divergence, flow_divergence, zero_flow_divergence]
  by_cases hg : x = Node.gate <;> by_cases hs : x = Node.sink <;>
    simp [hg, hs, eq_comm, Nat.cast_add]

theorem augmentation_cost (P₀ : MixedSystem G W C T 0) (P : MixedSystem G W C T a)
    (hK : P₀.vertices ⊆ (K : Set V)) :
    (initialResidual K P₀ a).totalCost (augmentation K P₀ P) = (P.weight K : ℝ) := by
  unfold augmentation
  rw [Network.difference_cost, zero_flow_cost K P₀ a hK, sub_zero, flow_cost]

omit [Fintype V] in
/-- The initial residual network has only zero or one costs on its actual arcs. -/
theorem initial_residual_cost_zero_or_one (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (e : Arc V × Bool)
    (he : 0 < (initialResidual K P₀ a).capacity e) :
    (initialResidual K P₀ a).cost e = 0 ∨ (initialResidual K P₀ a).cost e = 1 := by
  rcases e with ⟨e, direction⟩
  cases direction
  · cases e with
    | vertex v =>
        have hv : v ∈ P₀.vertices := by
          by_contra hv
          simp only [Network.residual, Bool.false_eq_true, ↓reduceIte, flow_vertex, if_neg hv] at he
          omega
        have hvK := hK hv
        change v ∈ K at hvK
        left
        simp [Network.residual, outsideWeight, hvK]
    | graph u v => exact Or.inl (by simp [Network.residual])
    | gate v => exact Or.inl (by simp [Network.residual])
    | sink v => exact Or.inl (by simp [Network.residual])
  · cases e with
    | vertex v =>
        by_cases hv : v ∈ K
        · exact Or.inl (by simp [Network.residual, outsideWeight, hv])
        · exact Or.inr (by simp [Network.residual, outsideWeight, hv])
    | graph u v => exact Or.inl (by simp [Network.residual])
    | gate v => exact Or.inl (by simp [Network.residual])
    | sink v => exact Or.inl (by simp [Network.residual])

omit [Fintype V] in
theorem augmentation_used_cost_nonneg (P₀ : MixedSystem G W C T 0) (P : MixedSystem G W C T a)
    (hK : P₀.vertices ⊆ (K : Set V)) (e : Arc V × Bool)
    (he : 0 < augmentation K P₀ P e) : 0 ≤ (initialResidual K P₀ a).cost e := by
  have hcap : 0 < (initialResidual K P₀ a).capacity e :=
    he.trans_le (augmentation_capacity P₀ P e)
  rcases initial_residual_cost_zero_or_one P₀ hK e hcap with h | h
  all_goals rw [h]
  all_goals norm_num

noncomputable def Certificate.augmentationCertificate {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0) :
    (initialResidual K P₀ a).ResidualPotential (augmentation K P₀ P) :=
  C₀.flowCertificate.difference (network G W C T K a) (flow K P₀)
    (zero_flow_capacity K P₀ a) (flow_capacity K P)

/-- Minimum is over every literal feasible residual augmentation, without a path-system restriction. -/
theorem Certificate.augmentation_minimum {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0) (g : Arc V × Bool → ℕ)
    (hg : (initialResidual K P₀ a).InCapacity g)
    (hb : ∀ x, (initialResidual K P₀ a).divergence (augmentation K P₀ P) x =
      (initialResidual K P₀ a).divergence g x) :
    (initialResidual K P₀ a).totalCost (augmentation K P₀ P) ≤ (initialResidual K P₀ a).totalCost g :=
  (C₀.augmentationCertificate P₀).minimum _ g hg hb

theorem Certificate.augmentation_crossing_bound {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (r : ℝ) :
    ((C₀.augmentationCertificate P₀).crossing (initialResidual K P₀ a) r).card ≤ a :=
  (C₀.augmentationCertificate P₀).crossing_card_le_supply _
    (augmentation_used_cost_nonneg P₀ P hK) Node.gate Node.sink a (by
      intro x
      have h := augmentation_divergence (K := K) P₀ P x
      by_cases hg : x = Node.gate <;> by_cases hs : x = Node.sink <;> simpa [hg, hs] using h) r

assert_no_sorry augmentation_divergence
assert_no_sorry augmentation_cost
assert_no_sorry Certificate.augmentation_minimum
assert_no_sorry Certificate.augmentation_crossing_bound
#print axioms Certificate.augmentation_minimum

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
