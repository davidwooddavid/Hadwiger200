import HadwigerConstant.Paths.WeightedResidualAugmentation
import HadwigerConstant.Paths.LevelIntervalDensity

/-!
# Positive vertex intervals induced by the actual augmentation

Each used vertex outside K is precisely a unit positive-cost forward
vertex arc in the saved residual augmentation. Injecting such vertices
into its level-crossing arcs derives the interval overlap bound from the
proved literal conservation law.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit

open scoped Classical
open Flows

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {W C T K : Finset V} {a : ℕ}

omit [Fintype V] in
theorem augmentation_positive_vertex (P₀ : MixedSystem G W C T 0) (P : MixedSystem G W C T a)
    (hK : P₀.vertices ⊆ (K : Set V)) (v : V) (hvK : v ∉ K) :
    augmentation K P₀ P (.vertex v, true) = if v ∈ P.vertices then 1 else 0 := by
  have hv₀ : v ∉ P₀.vertices := fun hv => hvK (hK hv)
  simp [augmentation, Network.difference, flow_vertex, hv₀]

omit [Fintype V] in
theorem Certificate.positive_length {P : MixedSystem G W C T a} (C₀ : Certificate K P)
    (v : V) (hvP : v ∈ P.vertices) (hvK : v ∉ K) : C₀.minus v + 1 ≤ C₀.plus v := by
  simpa [outsideWeight, hvK] using C₀.vertex_reverse v hvP

noncomputable def Certificate.positiveCrossing {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (r : ℝ) : Finset V :=
  Finset.univ.filter (fun v => v ∈ P.vertices ∧ v ∉ K ∧ C₀.minus v < r ∧ r ≤ C₀.plus v)

theorem Certificate.positive_crossing_arc {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (r : ℝ) (v : V)
    (hvP : v ∈ P.vertices) (hvK : v ∉ K) (hl : C₀.minus v < r) (hr : r ≤ C₀.plus v) :
    (Arc.vertex v, true) ∈
      (C₀.augmentationCertificate P₀).crossing (initialResidual K P₀ a) r := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
  · exact hl
  · exact hr
  · rw [augmentation_positive_vertex P₀ P hK v hvK, if_pos hvP]
    norm_num

/-- This is the actual augmentation's cut bound, not an assumed interval representation. -/
theorem Certificate.positive_crossing_bound {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (r : ℝ) : (C₀.positiveCrossing r).card ≤ a := by
  let label : V → Arc V × Bool := fun v => (.vertex v, true)
  have hinj : Function.Injective label := by intro v w h; cases h; rfl
  have hsub : (C₀.positiveCrossing r).image label ⊆
      (C₀.augmentationCertificate P₀).crossing (initialResidual K P₀ a) r := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, hvP, hvK, hl, hr⟩ := Finset.mem_filter.mp hv
    exact C₀.positive_crossing_arc P₀ hK r v hvP hvK hl hr
  have hc := (Finset.card_le_card hsub).trans (C₀.augmentation_crossing_bound P₀ hK r)
  rwa [Finset.card_image_iff.mpr hinj.injOn] at hc

/-- No positive vertex interval begins below the gate potential. -/
theorem Certificate.positive_left_ge_gate {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (v : V) (hvP : v ∈ P.vertices) (hvK : v ∉ K) :
    C₀.gate ≤ C₀.minus v := by
  by_contra h
  have hlt : C₀.minus v < C₀.gate := lt_of_not_ge h
  let r := min C₀.gate (C₀.plus v)
  have hl : C₀.minus v < r := lt_min hlt (by linarith [C₀.positive_length v hvP hvK])
  have hm := C₀.positive_crossing_arc P₀ hK r v hvP hvK hl (min_le_right _ _)
  have he := (C₀.augmentationCertificate P₀).crossing_eq_empty_below_source (initialResidual K P₀ a)
    (augmentation_used_cost_nonneg P₀ P hK) Node.gate Node.sink a (by
      intro x
      have hx := augmentation_divergence (K := K) P₀ P x
      by_cases hg : x = Node.gate <;> by_cases hs : x = Node.sink <;> simpa [hg, hs] using hx)
    r (min_le_left _ _)
  rw [he] at hm
  exact Finset.notMem_empty _ hm

omit [Fintype V] in
theorem extra_starts_injective (P : MixedSystem G W C T a) :
    Function.Injective (fun k : Fin a => (P.path (.inr k)).start) := by
  intro k l hkl
  change (P.path (.inr k)).start = (P.path (.inr l)).start at hkl
  by_contra hne
  have hij : (Sum.inr k : W ⊕ Fin a) ≠ .inr l := fun h => hne (Sum.inr.inj h)
  have hd := P.disjoint hij
  have hl : (P.path (.inr k)).start ∈ (P.path (.inr l)).vertices := by
    rw [hkl]
    exact (P.path (.inr l)).start_mem
  exact Set.disjoint_left.mp hd (P.path (.inr k)).start_mem hl

noncomputable def extraStarts (P : MixedSystem G W C T a) : Finset V :=
  Finset.univ.image (fun k : Fin a => (P.path (.inr k)).start)

omit [Fintype V] in
theorem extraStarts_card (P : MixedSystem G W C T a) : (extraStarts P).card = a := by
  rw [extraStarts, Finset.card_image_iff.mpr (extra_starts_injective P).injOn]
  simp

omit [Fintype V] in
theorem extraStarts_subset (P : MixedSystem G W C T a) : extraStarts P ⊆ C := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  exact P.start_C k

theorem Certificate.extra_starts_cross {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (hCK : Disjoint C K) (r : ℝ) (hl : C₀.gate < r) (hr : r ≤ C₀.gate + 1) :
    extraStarts P ⊆ C₀.positiveCrossing r := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  have hvK : (P.path (.inr k)).start ∉ K :=
    fun hv => Finset.disjoint_left.mp hCK (P.start_C k) hv
  have hm : C₀.minus (P.path (.inr k)).start = C₀.gate :=
    le_antisymm (C₀.gate_forward _ (P.start_C k)) (C₀.gate_reverse k)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨.inr k, (P.path (.inr k)).start_mem⟩,
    hvK, by simpa [hm] using hl, by linarith [C₀.positive_length _ ⟨.inr k, (P.path (.inr k)).start_mem⟩ hvK]⟩

/-- The selected C vertex arcs exhaust every level immediately above the gate. -/
theorem Certificate.nonC_positive_left {P : MixedSystem G W C T a}
    (C₀ : Certificate K P) (P₀ : MixedSystem G W C T 0)
    (hK : P₀.vertices ⊆ (K : Set V)) (hCK : Disjoint C K)
    (v : V) (hvP : v ∈ P.vertices) (hvK : v ∉ K) (hvC : v ∉ C) :
    C₀.gate + 1 ≤ C₀.minus v := by
  by_contra h
  have hlt : C₀.minus v < C₀.gate + 1 := lt_of_not_ge h
  let r := min (C₀.gate + 1) (C₀.plus v)
  have hl : C₀.minus v < r := lt_min hlt (by linarith [C₀.positive_length v hvP hvK])
  have hrg : C₀.gate < r := lt_of_le_of_lt (C₀.positive_left_ge_gate P₀ hK v hvP hvK) hl
  have hsub : insert v (extraStarts P) ⊆ C₀.positiveCrossing r := by
    apply Finset.insert_subset
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvP, hvK, hl, min_le_right _ _⟩
    · exact C₀.extra_starts_cross hCK r hrg (min_le_left _ _)
  have hv : v ∉ extraStarts P := fun hv => hvC (extraStarts_subset P hv)
  have hc := (Finset.card_le_card hsub).trans (C₀.positive_crossing_bound P₀ hK r)
  rw [Finset.card_insert_of_notMem hv, extraStarts_card] at hc
  omega

assert_no_sorry Certificate.positive_crossing_bound
assert_no_sorry Certificate.nonC_positive_left
#print axioms Certificate.nonC_positive_left

end HadwigerConstant.Paths.RelativeAugmentation.WeightedSplit
