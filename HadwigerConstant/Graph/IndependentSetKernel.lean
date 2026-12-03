import HadwigerConstant.Graph.FractionalColoring

/-!
# Finite independent-set kernels

These finite weighted kernels implement the successive thinning and splitting
steps of paper Lemma `sg:sampling`. They sum every source mass times its target
kernel mass. The total and exact membership marginals are proved by finite
double counting. No concentration estimate or independence assumption is used
as an unproved input.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u v

variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph W}

namespace IndependentSetWeights

/-- The weighted-kernel operation for the thinning and splitting in `sg:sampling`. -/
def bind (w : IndependentSetWeights G) (K : Finset V → IndependentSetWeights H) :
    IndependentSetWeights H where
  weight J := ∑ I, w.weight I * (K I).weight J
  nonneg J := Finset.sum_nonneg (fun I _ => mul_nonneg (w.nonneg I) ((K I).nonneg J))
  off_independent J hJ := by
    apply Finset.sum_eq_zero
    intro I _
    rw [(K I).off_independent J hJ, mul_zero]

/-- The finite change-of-summation identity for the kernels in `sg:sampling`. -/
theorem sum_test_bind (w : IndependentSetWeights G) (K : Finset V → IndependentSetWeights H)
    (test : Finset W → ℝ) :
    (∑ J, test J * (w.bind K).weight J) =
      ∑ I, w.weight I * ∑ J, test J * (K I).weight J := by
  simp only [bind, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  ring

/-- Total mass after the kernel step of `sg:sampling`. -/
theorem total_bind (w : IndependentSetWeights G) (K : Finset V → IndependentSetWeights H) :
    (w.bind K).total = ∑ I, w.weight I * (K I).total := by
  simpa only [total, one_mul] using w.sum_test_bind K (fun _ => 1)

/-- Exact membership marginals after the kernel step of `sg:sampling`. -/
theorem marginal_bind (w : IndependentSetWeights G) (K : Finset V → IndependentSetWeights H)
    (x : W) : (w.bind K).marginal x = ∑ I, w.weight I * (K I).marginal x := by
  simpa only [marginal, ite_mul, one_mul, zero_mul] using
    w.sum_test_bind K (fun J => if x ∈ J then 1 else 0)

omit [Fintype W] in
/-- A bound on every kernel support is retained in the splitting step of `sg:sampling`. -/
theorem bind_off_large (w : IndependentSetWeights G) (K : Finset V → IndependentSetWeights H)
    (σ : ℕ) (hK : ∀ I J, σ < J.card → (K I).weight J = 0)
    (J : Finset W) (hJ : σ < J.card) : (w.bind K).weight J = 0 := by
  apply Finset.sum_eq_zero
  intro I _
  rw [hK I J hJ, mul_zero]

omit [Fintype W] in
/-- The expected-size identity used in `sg:sampling`, before normalization. -/
theorem sum_marginal_eq_sum_card (w : IndependentSetWeights G) :
    (∑ x, w.marginal x) = ∑ I : Finset V, (I.card : ℝ) * w.weight I := by
  simp only [marginal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  simp

end IndependentSetWeights

/-- Compose genuine independent-set distributions by the finite kernels of `sg:sampling`. -/
def IndependentSetDistribution.bind (p : IndependentSetDistribution G)
    (K : Finset V → IndependentSetDistribution H) : IndependentSetDistribution H where
  weights := p.weights.bind (fun I => (K I).weights)
  normalized := by
    rw [IndependentSetWeights.total_bind]
    simp only [(K _).normalized, mul_one]
    exact p.normalized

/-- Exact probability marginals of successive kernels in `sg:sampling`. -/
theorem IndependentSetDistribution.marginal_bind (p : IndependentSetDistribution G)
    (K : Finset V → IndependentSetDistribution H) (x : W) :
    (p.bind K).marginal x = ∑ I, p.weights.weight I * (K I).marginal x :=
  p.weights.marginal_bind (fun I => (K I).weights) x

/-- The point-mass independent-set distributions used by the kernels in `sg:sampling`. -/
def IndependentSetDistribution.pure (G : SimpleGraph V) (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) : IndependentSetDistribution G where
  weights := IndependentSetWeights.single G I hI 1 zero_le_one
  normalized := IndependentSetWeights.total_single I hI 1 zero_le_one

omit [Fintype W] in
/-- Exact membership probabilities of the point mass used in `sg:sampling`. -/
theorem IndependentSetDistribution.pure_marginal (I : Finset V)
    (hI : G.IsIndepSet (I : Set V)) (x : V) :
    (IndependentSetDistribution.pure G I hI).marginal x = if x ∈ I then 1 else 0 :=
  IndependentSetWeights.marginal_single I hI 1 zero_le_one x

/-- The two-outcome mixtures used for independent vertex thinning in `sg:sampling`. -/
def IndependentSetDistribution.mix (p q : IndependentSetDistribution G) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : IndependentSetDistribution G where
  weights := (p.weights.scale a ha).add (q.weights.scale b hb)
  normalized := by
    rw [IndependentSetWeights.total_add, IndependentSetWeights.total_scale,
      IndependentSetWeights.total_scale]
    simpa only [p.normalized, q.normalized, mul_one] using hab

omit [Fintype W] in
/-- Exact membership probabilities of the mixtures used in `sg:sampling`. -/
theorem IndependentSetDistribution.mix_marginal (p q : IndependentSetDistribution G)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : V) :
    (p.mix q a b ha hb hab).marginal x = a * p.marginal x + b * q.marginal x := by
  change ((p.weights.scale a ha).add (q.weights.scale b hb)).marginal x = _
  rw [IndependentSetWeights.marginal_add, IndependentSetWeights.marginal_scale,
    IndependentSetWeights.marginal_scale]
  rfl

end

end HadwigerConstant.Graph
