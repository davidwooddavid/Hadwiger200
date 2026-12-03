import HadwigerConstant.Paths.WeightedResidualAugmentation

/-!
# Zero-cost cycle cancellation in the actual weighted augmentation

Every integral support circulation, hence every directed support cycle,
has cost zero. Deleting it preserves all supplies and the minimum cost.
It cannot delete a positive-cost vertex arc outside K. This makes the
paper's cycle-removal step explicit even when the subsequent interval
count is obtained directly from cut conservation.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T K : Finset V} {a : ℕ}

theorem Certificate.augmentation_circulation_zero_cost {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (c : Arc V × Bool → ℕ)
    (hle : ∀ e, c e ≤ augmentation K P₀ P e)
    (hb : ∀ x, (initialResidual K P₀ a).divergence c x = 0) :
    (initialResidual K P₀ a).totalCost c = 0 :=
  (C₀.augmentationCertificate P₀).supported_circulation_zero_cost _
    (augmentation_used_cost_nonneg P₀ P hK) c hle hb

theorem Certificate.cancel_augmentation_circulation {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (c : Arc V × Bool → ℕ)
    (hle : ∀ e, c e ≤ augmentation K P₀ P e)
    (hb : ∀ x, (initialResidual K P₀ a).divergence c x = 0) :
    (initialResidual K P₀ a).InCapacity (fun e => augmentation K P₀ P e - c e) ∧
      (∀ x, (initialResidual K P₀ a).divergence (fun e => augmentation K P₀ P e - c e) x =
        (initialResidual K P₀ a).divergence (augmentation K P₀ P) x) ∧
      (initialResidual K P₀ a).totalCost (fun e => augmentation K P₀ P e - c e) =
        (initialResidual K P₀ a).totalCost (augmentation K P₀ P) := by
  refine ⟨Network.delete_circulation_capacity _ c (augmentation_capacity P₀ P), ?_, ?_⟩
  · exact Network.delete_circulation_divergence _ c hle hb
  · exact (C₀.augmentationCertificate P₀).delete_circulation_cost _
      (augmentation_used_cost_nonneg P₀ P hK) c hle hb

/-- Zero-cost support cycles cannot change the positive outside-K vertex usage. -/
theorem Certificate.circulation_avoids_positive_vertices {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (c : Arc V × Bool → ℕ)
    (hle : ∀ e, c e ≤ augmentation K P₀ P e)
    (hb : ∀ x, (initialResidual K P₀ a).divergence c x = 0)
    (v : V) (hvK : v ∉ K) : c (.vertex v, true) = 0 := by
  have hcost := C₀.augmentation_circulation_zero_cost P₀ hK c hle hb
  have hnonneg (e : Arc V × Bool) : 0 ≤ (initialResidual K P₀ a).cost e * (c e : ℝ) := by
    by_cases he : c e = 0
    · simp [he]
    · apply mul_nonneg _ (Nat.cast_nonneg _)
      exact augmentation_used_cost_nonneg P₀ P hK e (by have h := hle e; omega)
  have h := Finset.single_le_sum (s := Finset.univ) (fun e _ => hnonneg e)
    (Finset.mem_univ (Arc.vertex v, true))
  change (initialResidual K P₀ a).cost (Arc.vertex v, true) * (c (Arc.vertex v, true) : ℝ) ≤
    (initialResidual K P₀ a).totalCost c at h
  rw [hcost] at h
  have hc : (c (Arc.vertex v, true) : ℝ) ≤ 0 := by
    simpa [Network.residual, outsideWeight, hvK] using h
  exact_mod_cast Nat.eq_zero_of_le_zero (show c (Arc.vertex v, true) ≤ 0 by exact_mod_cast hc)

assert_no_sorry Certificate.cancel_augmentation_circulation
assert_no_sorry Certificate.circulation_avoids_positive_vertices
#print axioms Certificate.circulation_avoids_positive_vertices

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
