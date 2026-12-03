import HadwigerConstant.Graph.IndependentSetKernel
import HadwigerConstant.Combinatorics.BoundedPartition

/-!
# Splitting independent-set mass into bounded parts

This implements the splitting step of paper Lemma `sg:sampling`. Every actual
nonempty partition part receives the original sampled-set mass. An empty sampled
set retains its mass at the empty set. Exact vertex marginals are preserved,
and finite double counting controls the total mass before final normalization.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Unit mass on every part of an independent-set partition, as in `sg:sampling`. -/
def partitionIndependentWeights (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (P : Finpartition I) : IndependentSetWeights G where
  weight J := if J ∈ P.parts then 1 else 0
  nonneg J := by split_ifs <;> norm_num
  off_independent J hJ := by
    by_cases hJP : J ∈ P.parts
    · exact False.elim (hJ (hI.mono (by intro x hx; exact P.le hJP hx)))
    · simp [hJP]

/-- Splitting an independent set into parts gives one unit per part in `sg:sampling`. -/
theorem partitionIndependentWeights_total (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (P : Finpartition I) : (partitionIndependentWeights I hI P).total = P.parts.card := by
  simp [IndependentSetWeights.total, partitionIndependentWeights]

/-- Every vertex belongs to exactly one partition part in `sg:sampling`. -/
theorem partitionIndependentWeights_marginal (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (P : Finpartition I) (x : V) :
    (partitionIndependentWeights I hI P).marginal x = if x ∈ I then 1 else 0 := by
  by_cases hxI : x ∈ I
  · rw [if_pos hxI]
    change (∑ J : Finset V, if x ∈ J then (if J ∈ P.parts then (1 : ℝ) else 0) else 0) = 1
    obtain ⟨J, hJP, hxJ⟩ := P.exists_mem hxI
    rw [Finset.sum_eq_single J]
    · simp [hxJ, hJP]
    · intro L _ hLJ
      by_cases hLP : L ∈ P.parts
      · have hxL : x ∉ L := by
          intro hxL
          exact hLJ (P.eq_of_mem_parts hLP hJP hxL hxJ)
        simp [hxL]
      · simp [hLP]
    · simp
  · rw [if_neg hxI]
    apply Finset.sum_eq_zero
    intro J _
    by_cases hJP : J ∈ P.parts
    · have hxJ : x ∉ J := fun hxJ => hxI (P.le hJP hxJ)
      simp [hxJ]
    · simp [partitionIndependentWeights, hJP]

omit [Fintype V] in
/-- A bound on every partition part gives the exact support bound in `sg:sampling`. -/
theorem partitionIndependentWeights_off_large (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (P : Finpartition I) (σ : ℕ) (hP : ∀ J ∈ P.parts, J.card ≤ σ)
    (J : Finset V) (hJ : σ < J.card) : (partitionIndependentWeights I hI P).weight J = 0 := by
  have hnot : J ∉ P.parts := fun hJP => (hP J hJP).not_gt hJ
  simp [partitionIndependentWeights, hnot]

/-- A point mass on the empty set respects every natural support-size bound in `sg:sampling`. -/
private theorem empty_weights_off_large (σ : ℕ) (J : Finset V) (hJ : σ < J.card) :
    (IndependentSetDistribution.pure G ∅ (by simp [SimpleGraph.IsIndepSet])).weights.weight J = 0 := by
  have hne : J ≠ ∅ := by intro h; subst J; simp at hJ
  simp [IndependentSetDistribution.pure, IndependentSetWeights.single, hne]

/-- The bounded-part splitting kernel of `sg:sampling`, retaining the empty input mass. -/
def boundedPartitionKernel (G : SimpleGraph V) (σ : ℕ) (hσ : 0 < σ) (I : Finset V) :
    IndependentSetWeights G :=
  if hI : G.IsIndepSet (I : Set V) then
    if hempty : I = ∅ then
      (IndependentSetDistribution.pure G ∅ (by simp [SimpleGraph.IsIndepSet])).weights
    else
      partitionIndependentWeights I hI
        (HadwigerConstant.Combinatorics.exists_bounded_finpartition I
          (Finset.nonempty_iff_ne_empty.mpr hempty) σ hσ).choose
  else (IndependentSetDistribution.pure G ∅ (by simp [SimpleGraph.IsIndepSet])).weights

/-- Exact vertex incidence is retained by the splitting kernel in `sg:sampling`. -/
theorem boundedPartitionKernel_marginal (σ : ℕ) (hσ : 0 < σ) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (x : V) :
    (boundedPartitionKernel G σ hσ I).marginal x = if x ∈ I then 1 else 0 := by
  simp only [boundedPartitionKernel, dif_pos hI]
  by_cases hempty : I = ∅
  · rw [dif_pos hempty]
    simpa [hempty, IndependentSetDistribution.marginal] using
      (IndependentSetDistribution.pure_marginal (G := G) ∅ (by simp [SimpleGraph.IsIndepSet]) x)
  · rw [dif_neg hempty]
    exact partitionIndependentWeights_marginal I hI _ x

/-- The splitting kernel in `sg:sampling` has total mass at most `1+|I|/σ`. -/
theorem boundedPartitionKernel_total_le (σ : ℕ) (hσ : 0 < σ) (I : Finset V) :
    (boundedPartitionKernel G σ hσ I).total ≤ 1 + (I.card : ℝ) / (σ : ℝ) := by
  by_cases hI : G.IsIndepSet (I : Set V)
  · simp only [boundedPartitionKernel, dif_pos hI]
    by_cases hempty : I = ∅
    · rw [dif_pos hempty]
      simp [hempty, IndependentSetDistribution.pure, IndependentSetWeights.total_single]
    · rw [dif_neg hempty, partitionIndependentWeights_total]
      exact (HadwigerConstant.Combinatorics.exists_bounded_finpartition I
        (Finset.nonempty_iff_ne_empty.mpr hempty) σ hσ).choose_spec.2
  · rw [boundedPartitionKernel, dif_neg hI]
    have hnon : 0 ≤ (I.card : ℝ) / (σ : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hnorm := (IndependentSetDistribution.pure G ∅ (by simp [SimpleGraph.IsIndepSet])).normalized
    rw [hnorm]
    linarith

/-- All splitting-kernel mass is on sets of the promised size in `sg:sampling`. -/
theorem boundedPartitionKernel_off_large (σ : ℕ) (hσ : 0 < σ) (I J : Finset V)
    (hJ : σ < J.card) : (boundedPartitionKernel G σ hσ I).weight J = 0 := by
  by_cases hI : G.IsIndepSet (I : Set V)
  · simp only [boundedPartitionKernel, dif_pos hI]
    by_cases hempty : I = ∅
    · rw [dif_pos hempty]
      exact empty_weights_off_large σ J hJ
    · rw [dif_neg hempty]
      exact partitionIndependentWeights_off_large I hI _ σ
        (HadwigerConstant.Combinatorics.exists_bounded_finpartition I
          (Finset.nonempty_iff_ne_empty.mpr hempty) σ hσ).choose_spec.1 J hJ
  · rw [boundedPartitionKernel, dif_neg hI]
    exact empty_weights_off_large σ J hJ

/-- The unnormalized split law of paper `sg:sampling`. Coincident parts have
their masses added by the weighted kernel operation. -/
def IndependentSetDistribution.splitBounded (p : IndependentSetDistribution G)
    (σ : ℕ) (hσ : 0 < σ) : IndependentSetWeights G :=
  p.weights.bind (boundedPartitionKernel G σ hσ)

/-- Splitting preserves every vertex marginal in paper `sg:sampling`. -/
theorem IndependentSetDistribution.splitBounded_marginal (p : IndependentSetDistribution G)
    (σ : ℕ) (hσ : 0 < σ) (x : V) :
    (p.splitBounded σ hσ).marginal x = p.marginal x := by
  rw [IndependentSetDistribution.splitBounded, IndependentSetWeights.marginal_bind]
  change (∑ I, p.weights.weight I * (boundedPartitionKernel G σ hσ I).marginal x) =
    ∑ I, if x ∈ I then p.weights.weight I else 0
  apply Finset.sum_congr rfl
  intro I _
  by_cases hI : G.IsIndepSet (I : Set V)
  · rw [boundedPartitionKernel_marginal σ hσ I hI]
    by_cases hx : x ∈ I <;> simp [hx]
  · rw [p.weights.off_independent I hI]
    simp

/-- The split law has no mass on a set larger than the promised bound in `sg:sampling`. -/
theorem IndependentSetDistribution.splitBounded_off_large (p : IndependentSetDistribution G)
    (σ : ℕ) (hσ : 0 < σ) (J : Finset V) (hJ : σ < J.card) :
    (p.splitBounded σ hσ).weight J = 0 :=
  p.weights.bind_off_large (boundedPartitionKernel G σ hσ) σ
    (boundedPartitionKernel_off_large σ hσ) J hJ

/-- The split law has total mass at most one plus expected size divided by the
part-size bound, exactly as in paper `sg:sampling`. -/
theorem IndependentSetDistribution.splitBounded_total_le (p : IndependentSetDistribution G)
    (σ : ℕ) (hσ : 0 < σ) :
    (p.splitBounded σ hσ).total ≤
      1 + (∑ I : Finset V, (I.card : ℝ) * p.weights.weight I) / (σ : ℝ) := by
  rw [IndependentSetDistribution.splitBounded, IndependentSetWeights.total_bind]
  calc
    _ ≤ ∑ I : Finset V, p.weights.weight I * (1 + (I.card : ℝ) / (σ : ℝ)) :=
      Finset.sum_le_sum (fun I _ => mul_le_mul_of_nonneg_left
        (boundedPartitionKernel_total_le σ hσ I) (p.weights.nonneg I))
    _ = p.weights.total +
        (∑ I : Finset V, (I.card : ℝ) * p.weights.weight I) / (σ : ℝ) := by
      change _ = (∑ I : Finset V, p.weights.weight I) + _
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro I _
      ring
    _ = _ := by rw [p.normalized]

/-- Exact equal marginals give the expected-size identity in paper `sg:sampling`. -/
theorem IndependentSetDistribution.sum_card_eq_of_marginals (p : IndependentSetDistribution G)
    (a : ℝ) (hp : ∀ x, p.marginal x = a) :
    (∑ I : Finset V, (I.card : ℝ) * p.weights.weight I) = (Fintype.card V : ℝ) * a := by
  calc
    _ = ∑ x, p.marginal x := p.weights.sum_marginal_eq_sum_card.symm
    _ = _ := by simp [hp]

end

end HadwigerConstant.Graph
