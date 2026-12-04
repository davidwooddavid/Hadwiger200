import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Tactic

/-!
# Feasible fractional colourings and independent-set distributions

The definitions follow the fractional-colouring paragraph of paper
`sec:preliminaries`. We index weights by all finite vertex sets and require
weight zero on every set that is not independent. Thus each independent set
has one weight, and coincident sets in a transformed family have their weights
added. No optimum, attainment, rationality or linear-programming duality is
assumed here.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Paper `sec:preliminaries`: nonnegative weights supported on independent sets. -/
structure IndependentSetWeights (G : SimpleGraph V) where
  weight : Finset V → ℝ
  nonneg : ∀ I : Finset V, 0 ≤ weight I
  off_independent : ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → weight I = 0

namespace IndependentSetWeights

/-- Elementary algebra for `sec:preliminaries`: place one weight on one independent set. -/
def single (G : SimpleGraph V) (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (a : ℝ) (ha : 0 ≤ a) : IndependentSetWeights G where
  weight J := if J = I then a else 0
  nonneg J := by split_ifs <;> positivity
  off_independent J hJ := by
    by_cases hJI : J = I
    · exact False.elim (hJ (hJI.symm ▸ hI))
    · simp [hJI]

/-- Elementary algebra for `sec:preliminaries`: add weights on coincident independent sets. -/
def add (w z : IndependentSetWeights G) : IndependentSetWeights G where
  weight I := w.weight I + z.weight I
  nonneg I := add_nonneg (w.nonneg I) (z.nonneg I)
  off_independent I hI := by rw [w.off_independent I hI, z.off_independent I hI, zero_add]

/-- Elementary algebra for `sec:preliminaries`: scale all weights by a nonnegative scalar. -/
def scale (w : IndependentSetWeights G) (a : ℝ) (ha : 0 ≤ a) : IndependentSetWeights G where
  weight I := a * w.weight I
  nonneg I := mul_nonneg ha (w.nonneg I)
  off_independent I hI := by rw [w.off_independent I hI, mul_zero]

variable [Fintype V]

/-- Paper `sec:preliminaries`: total weight of an independent-set weighting. -/
def total (w : IndependentSetWeights G) : ℝ := ∑ I, w.weight I

/-- Paper `sec:preliminaries`: total weight of the sets containing one vertex. -/
def marginal (w : IndependentSetWeights G) (x : V) : ℝ :=
  ∑ I, if x ∈ I then w.weight I else 0

/-- Elementary finite-sum fact for the weights in `sec:preliminaries`. -/
theorem total_nonneg (w : IndependentSetWeights G) : 0 ≤ w.total :=
  Finset.sum_nonneg (fun I _ => w.nonneg I)

/-- Elementary finite-sum fact for the marginals in `sec:preliminaries`. -/
theorem marginal_nonneg (w : IndependentSetWeights G) (x : V) : 0 ≤ w.marginal x := by
  apply Finset.sum_nonneg
  intro I _
  by_cases hx : x ∈ I
  · simpa [hx] using w.nonneg I
  · simp [hx]

/-- Elementary finite-sum fact for `sec:preliminaries`: one marginal is at most the total. -/
theorem marginal_le_total (w : IndependentSetWeights G) (x : V) : w.marginal x ≤ w.total := by
  apply Finset.sum_le_sum
  intro I _
  split_ifs
  · exact le_rfl
  · exact w.nonneg I

/-- Elementary finite-sum fact for `sec:preliminaries`: the total of a single weight. -/
theorem total_single (I : Finset V) (hI : G.IsIndepSet (I : Set V)) (a : ℝ) (ha : 0 ≤ a) :
    (single G I hI a ha).total = a := by
  simp [total, single]

/-- Elementary finite-sum fact for `sec:preliminaries`: the marginal of a single weight. -/
theorem marginal_single (I : Finset V) (hI : G.IsIndepSet (I : Set V))
    (a : ℝ) (ha : 0 ≤ a) (x : V) :
    (single G I hI a ha).marginal x = if x ∈ I then a else 0 := by
  calc
    (single G I hI a ha).marginal x =
        ∑ J : Finset V, if J = I then (if x ∈ I then a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      by_cases hJI : J = I <;> simp [single, hJI]
    _ = if x ∈ I then a else 0 := by simp

/-- Elementary finite-sum fact for `sec:preliminaries`: totals add. -/
theorem total_add (w z : IndependentSetWeights G) : (w.add z).total = w.total + z.total := by
  simp [total, add, Finset.sum_add_distrib]

/-- Elementary finite-sum fact for `sec:preliminaries`: marginals add. -/
theorem marginal_add (w z : IndependentSetWeights G) (x : V) :
    (w.add z).marginal x = w.marginal x + z.marginal x := by
  simp only [marginal, add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hx : x ∈ I <;> simp [hx]

/-- Elementary finite-sum fact for `sec:preliminaries`: totals scale. -/
theorem total_scale (w : IndependentSetWeights G) (a : ℝ) (ha : 0 ≤ a) :
    (w.scale a ha).total = a * w.total := by
  simp [total, scale, Finset.mul_sum]

/-- Elementary finite-sum fact for `sec:preliminaries`: marginals scale. -/
theorem marginal_scale (w : IndependentSetWeights G) (a : ℝ) (ha : 0 ≤ a) (x : V) :
    (w.scale a ha).marginal x = a * w.marginal x := by
  simp only [marginal, scale]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hx : x ∈ I <;> simp [hx]

/-- Elementary transport for `sec:preliminaries`: map independent sets and add
weights whenever several sets have the same image. -/
def map (w : IndependentSetWeights G) (f : Finset V → Finset W)
    (hf : ∀ I : Finset V, G.IsIndepSet (I : Set V) → H.IsIndepSet (f I : Set W)) :
    IndependentSetWeights H where
  weight J := ∑ I, if f I = J then w.weight I else 0
  nonneg J := by
    apply Finset.sum_nonneg
    intro I _
    by_cases hIJ : f I = J
    · simpa [hIJ] using w.nonneg I
    · simp [hIJ]
  off_independent J hJ := by
    apply Finset.sum_eq_zero
    intro I _
    by_cases hIJ : f I = J
    · rw [if_pos hIJ]
      apply w.off_independent I
      intro hI
      exact hJ (hIJ ▸ hf I hI)
    · simp [hIJ]

/-- Elementary finite-sum transport for `sec:preliminaries`: evaluate a function
after pushing weights forward, including every coincident preimage. -/
theorem sum_test_map [Fintype W] (w : IndependentSetWeights G) (f : Finset V → Finset W)
    (hf : ∀ I : Finset V, G.IsIndepSet (I : Set V) → H.IsIndepSet (f I : Set W))
    (test : Finset W → ℝ) :
    (∑ J, test J * (w.map f hf).weight J) = ∑ I, test (f I) * w.weight I := by
  simp only [map, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  calc
    (∑ J, test J * (if f I = J then w.weight I else 0)) =
        ∑ J, if f I = J then test (f I) * w.weight I else 0 := by
      apply Finset.sum_congr rfl
      intro J _
      by_cases hIJ : f I = J <;> simp [hIJ]
    _ = test (f I) * w.weight I := by simp

/-- Elementary transport for `sec:preliminaries`: mapping sets preserves total weight. -/
theorem total_map [Fintype W] (w : IndependentSetWeights G) (f : Finset V → Finset W)
    (hf : ∀ I : Finset V, G.IsIndepSet (I : Set V) → H.IsIndepSet (f I : Set W)) :
    (w.map f hf).total = w.total := by
  simpa only [total, one_mul] using w.sum_test_map f hf (fun _ => 1)

/-- Elementary transport for `sec:preliminaries`: membership marginals are
computed from the preimages of the mapped sets. -/
theorem marginal_map [Fintype W] (w : IndependentSetWeights G) (f : Finset V → Finset W)
    (hf : ∀ I : Finset V, G.IsIndepSet (I : Set V) → H.IsIndepSet (f I : Set W)) (x : W) :
    (w.map f hf).marginal x = ∑ I, if x ∈ f I then w.weight I else 0 := by
  simpa only [marginal, ite_mul, one_mul, zero_mul] using
    w.sum_test_map f hf (fun J => if x ∈ J then 1 else 0)

/-- Paper `sec:preliminaries`: restrict independent-set weights to an induced graph. -/
def induce (w : IndependentSetWeights G) (S : Set V) : IndependentSetWeights (G.induce S) :=
  w.map (fun I => I.subtype (· ∈ S)) (by
    intro I hI x hx y hy hne hxy
    exact hI (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
      (fun heq => hne (Subtype.ext heq)) hxy)

/-- Paper `sec:preliminaries`: restricting sets and adding coincident weights preserves the total. -/
theorem induce_total (w : IndependentSetWeights G) (S : Set V) :
    (w.induce S).total = w.total := by
  unfold induce
  exact w.total_map _ _

/-- Paper `sec:preliminaries`: restricting independent sets preserves each retained marginal. -/
theorem induce_marginal (w : IndependentSetWeights G) (S : Set V) (x : S) :
    (w.induce S).marginal x = w.marginal x.val := by
  unfold induce
  rw [marginal_map]
  simp only [Finset.mem_subtype, marginal]

/-- Paper `sec:preliminaries`: view weights on an induced graph as weights on
the original graph, with zero marginal outside its vertex set. -/
def embedInduce (S : Set V) (w : IndependentSetWeights (G.induce S)) : IndependentSetWeights G :=
  w.map (fun I => I.map (Function.Embedding.subtype (· ∈ S))) (by
    intro I hI x hx y hy hne hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    exact hI hx' hy' (fun heq => hne (congrArg Subtype.val heq)) hxy)

/-- Paper `sec:preliminaries`: embedding the old independent sets preserves total weight. -/
theorem embedInduce_total (S : Set V) (w : IndependentSetWeights (G.induce S)) :
    (w.embedInduce S).total = w.total := by
  unfold embedInduce
  exact w.total_map _ _

/-- Paper `sec:preliminaries`: embedding the old independent sets preserves retained marginals. -/
theorem embedInduce_marginal (S : Set V) (w : IndependentSetWeights (G.induce S)) (x : S) :
    (w.embedInduce S).marginal x.val = w.marginal x := by
  unfold embedInduce
  rw [marginal_map]
  apply Finset.sum_congr rfl
  intro I _
  have hmem : x.val ∈ I.map (Function.Embedding.subtype (· ∈ S)) ↔ x ∈ I := by
    constructor
    · intro hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_map.mp hx
      exact (Subtype.ext heq) ▸ hy
    · intro hx
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
  by_cases hx : x ∈ I <;> simp only [hmem, hx, if_true, if_false]

/-- Paper `sec:preliminaries`: old independent sets have zero marginal at a new vertex. -/
theorem embedInduce_marginal_of_notMem (S : Set V) (w : IndependentSetWeights (G.induce S))
    (x : V) (hx : x ∉ S) : (w.embedInduce S).marginal x = 0 := by
  unfold embedInduce
  rw [marginal_map]
  apply Finset.sum_eq_zero
  intro I _
  have hnot : x ∉ I.map (Function.Embedding.subtype (· ∈ S)) := by
    intro hxI
    obtain ⟨y, _, heq⟩ := Finset.mem_map.mp hxI
    exact hx (heq ▸ y.property)
  simp only [hnot, if_false]

end IndependentSetWeights

variable [Fintype V]

/-- Paper `sec:preliminaries`: a feasible fractional colouring, without an optimum claim. -/
structure FractionalColoring (G : SimpleGraph V) where
  weights : IndependentSetWeights G
  cover : ∀ x, 1 ≤ weights.marginal x

/-- Paper `sec:preliminaries`: a probability distribution on independent sets,
represented by its nonnegative real masses with total one. -/
structure IndependentSetDistribution (G : SimpleGraph V) where
  weights : IndependentSetWeights G
  normalized : weights.total = 1

/-- Paper `sec:preliminaries`: the total weight of a feasible fractional colouring. -/
def FractionalColoring.total (c : FractionalColoring G) : ℝ := c.weights.total

/-- Paper `sec:preliminaries`: the probability that the sampled independent set contains a vertex. -/
def IndependentSetDistribution.marginal (p : IndependentSetDistribution G) (x : V) : ℝ :=
  p.weights.marginal x

/-- Paper `sec:preliminaries`: normalise a feasible colouring by dividing by `r`
and putting the missing mass on the empty independent set. -/
def FractionalColoring.toDistribution (c : FractionalColoring G) (r : ℝ) (hr : 0 < r)
    (hbound : c.total ≤ r) : IndependentSetDistribution G := by
  have hrem : 0 ≤ 1 - c.total / r := sub_nonneg.mpr ((div_le_one hr).mpr hbound)
  refine ⟨(c.weights.scale (1 / r) (by positivity)).add
    (IndependentSetWeights.single G ∅ (by simp [SimpleGraph.IsIndepSet])
      (1 - c.total / r) hrem), ?_⟩
  rw [IndependentSetWeights.total_add, IndependentSetWeights.total_scale,
    IndependentSetWeights.total_single]
  change (1 / r) * c.total + (1 - c.total / r) = 1
  ring

/-- Paper `sec:preliminaries`: the normalisation has the exact claimed vertex marginals. -/
theorem FractionalColoring.toDistribution_marginal (c : FractionalColoring G)
    (r : ℝ) (hr : 0 < r) (hbound : c.total ≤ r) (x : V) :
    (c.toDistribution r hr hbound).marginal x = c.weights.marginal x / r := by
  simp only [FractionalColoring.toDistribution, IndependentSetDistribution.marginal,
    IndependentSetWeights.marginal_add, IndependentSetWeights.marginal_scale,
    IndependentSetWeights.marginal_single, Finset.notMem_empty, if_false, add_zero]
  ring

/-- Paper `sec:preliminaries`: fractional coverage gives the probability lower bound `1/r`. -/
theorem FractionalColoring.toDistribution_marginal_ge (c : FractionalColoring G)
    (r : ℝ) (hr : 0 < r) (hbound : c.total ≤ r) (x : V) :
    1 / r ≤ (c.toDistribution r hr hbound).marginal x := by
  rw [FractionalColoring.toDistribution_marginal]
  exact div_le_div_of_nonneg_right (c.cover x) hr.le

/-- Paper `sec:preliminaries`: scale an independent-set probability distribution
by `r` to obtain a feasible fractional colouring. -/
def IndependentSetDistribution.toFractionalColoring (p : IndependentSetDistribution G)
    (r : ℝ) (hr : 0 < r) (hcover : ∀ x, 1 / r ≤ p.marginal x) : FractionalColoring G where
  weights := p.weights.scale r hr.le
  cover x := by
    rw [IndependentSetWeights.marginal_scale]
    have h := (div_le_iff₀ hr).mp (hcover x)
    simpa only [IndependentSetDistribution.marginal, mul_comm] using h

/-- Paper `sec:preliminaries`: the colouring obtained from probabilities has total exactly `r`. -/
theorem IndependentSetDistribution.toFractionalColoring_total (p : IndependentSetDistribution G)
    (r : ℝ) (hr : 0 < r) (hcover : ∀ x, 1 / r ≤ p.marginal x) :
    (p.toFractionalColoring r hr hcover).total = r := by
  simp only [FractionalColoring.total, IndependentSetDistribution.toFractionalColoring,
    IndependentSetWeights.total_scale, p.normalized, mul_one]

/-- Paper `sec:preliminaries`: the probabilistic formulation for feasible total
weight at most `r`. This statement makes no assertion that an optimum is attained. -/
theorem exists_fractionalColoring_total_le_iff_distribution (r : ℝ) (hr : 0 < r) :
    (∃ c : FractionalColoring G, c.total ≤ r) ↔
      ∃ p : IndependentSetDistribution G, ∀ x, 1 / r ≤ p.marginal x := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.toDistribution r hr hc, c.toDistribution_marginal_ge r hr hc⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.toFractionalColoring r hr hp, (p.toFractionalColoring_total r hr hp).le⟩

/-- Finite-probability interface for `sec:preliminaries`: convert a nonnegative
real marginal to the corresponding finite sum in `ℝ≥0∞`. -/
theorem IndependentSetWeights.ofReal_marginal (w : IndependentSetWeights G) (x : V) :
    ENNReal.ofReal (w.marginal x) =
      ∑ I, if x ∈ I then ENNReal.ofReal (w.weight I) else 0 := by
  have hn : ∀ I ∈ (Finset.univ : Finset (Finset V)),
      0 ≤ (if x ∈ I then w.weight I else 0) := by
    intro I _
    by_cases hx : x ∈ I
    · simpa [hx] using w.nonneg I
    · simp [hx]
  rw [IndependentSetWeights.marginal, ENNReal.ofReal_sum_of_nonneg hn]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hx : x ∈ I <;> simp [hx]

/-- Paper `sec:preliminaries`: the finite real distribution defines a genuine mathlib PMF. -/
def IndependentSetDistribution.toPMF (p : IndependentSetDistribution G) : PMF (Finset V) :=
  PMF.ofFintype (fun I => ENNReal.ofReal (p.weights.weight I)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun I _ => p.weights.nonneg I)]
    change ENNReal.ofReal p.weights.total = 1
    rw [p.normalized]
    simp)

/-- PMF fidelity for `sec:preliminaries`: every point mass is exactly the prescribed mass. -/
theorem IndependentSetDistribution.toPMF_apply (p : IndependentSetDistribution G) (I : Finset V) :
    p.toPMF I = ENNReal.ofReal (p.weights.weight I) := rfl

/-- PMF fidelity for `sec:preliminaries`: converting a point mass back to a real is exact. -/
theorem IndependentSetDistribution.toPMF_apply_toReal (p : IndependentSetDistribution G)
    (I : Finset V) : (p.toPMF I).toReal = p.weights.weight I := by
  rw [IndependentSetDistribution.toPMF_apply, ENNReal.toReal_ofReal (p.weights.nonneg I)]

/-- PMF fidelity for `sec:preliminaries`: non-independent sets have probability zero. -/
theorem IndependentSetDistribution.toPMF_off_independent (p : IndependentSetDistribution G)
    (I : Finset V) (hI : ¬ G.IsIndepSet (I : Set V)) : p.toPMF I = 0 := by
  rw [IndependentSetDistribution.toPMF_apply, p.weights.off_independent I hI]
  simp

/-- PMF fidelity for `sec:preliminaries`: the membership-event probability equals
the prescribed vertex marginal, with no measurability assumptions needed for the outer measure. -/
theorem IndependentSetDistribution.toPMF_membership (p : IndependentSetDistribution G) (x : V) :
    p.toPMF.toOuterMeasure {I : Finset V | x ∈ I} = ENNReal.ofReal (p.marginal x) := by
  rw [PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_setOf_eq, IndependentSetDistribution.toPMF_apply]
  exact (IndependentSetWeights.ofReal_marginal p.weights x).symm

/-- PMF fidelity for `sec:preliminaries`: the real probability of containing a vertex
is exactly its real marginal. -/
theorem IndependentSetDistribution.toPMF_membership_toReal (p : IndependentSetDistribution G)
    (x : V) : (p.toPMF.toOuterMeasure {I : Finset V | x ∈ I}).toReal = p.marginal x := by
  rw [IndependentSetDistribution.toPMF_membership]
  exact ENNReal.toReal_ofReal (p.weights.marginal_nonneg x)

/-- PMF fidelity for `sec:preliminaries`: every mathlib PMF supported on independent
sets gives a finite real distribution, without an additional probability assumption. -/
def IndependentSetDistribution.ofPMF (p : PMF (Finset V))
    (hindependent : ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → p I = 0) :
    IndependentSetDistribution G where
  weights :=
    { weight I := (p I).toReal
      nonneg I := ENNReal.toReal_nonneg
      off_independent I hI := by simp [hindependent I hI] }
  normalized := by
    change (∑ I, (p I).toReal) = 1
    rw [← ENNReal.toReal_sum (fun I _ => p.apply_ne_top I)]
    have hsum : (∑ I, p I) = 1 := by simpa only [tsum_fintype] using p.tsum_coe
    rw [hsum]
    simp

/-- PMF fidelity for `sec:preliminaries`: converting a supported PMF to real masses
and back recovers the original law. -/
theorem IndependentSetDistribution.toPMF_ofPMF (p : PMF (Finset V))
    (hindependent : ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → p I = 0) :
    (IndependentSetDistribution.ofPMF p hindependent).toPMF = p := by
  apply PMF.ext
  intro I
  rw [IndependentSetDistribution.toPMF_apply]
  change ENNReal.ofReal (p I).toReal = p I
  exact ENNReal.ofReal_toReal (p.apply_ne_top I)

/-- PMF fidelity for `sec:preliminaries`: the inverse adapter preserves exact real marginals. -/
theorem IndependentSetDistribution.ofPMF_marginal (p : PMF (Finset V))
    (hindependent : ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → p I = 0) (x : V) :
    (IndependentSetDistribution.ofPMF p hindependent).marginal x =
      (p.toOuterMeasure {I : Finset V | x ∈ I}).toReal := by
  have h := (IndependentSetDistribution.ofPMF p hindependent).toPMF_membership_toReal x
  rw [IndependentSetDistribution.toPMF_ofPMF] at h
  exact h.symm

/-- Paper `sec:preliminaries`: the feasible fractional-colouring formulation is
equivalent to a genuine mathlib PMF with the specified independent support and marginals. -/
theorem exists_fractionalColoring_total_le_iff_pmf (r : ℝ) (hr : 0 < r) :
    (∃ c : FractionalColoring G, c.total ≤ r) ↔
      ∃ p : PMF (Finset V),
        (∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → p I = 0) ∧
        ∀ x, 1 / r ≤ (p.toOuterMeasure {I : Finset V | x ∈ I}).toReal := by
  rw [exists_fractionalColoring_total_le_iff_distribution r hr]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.toPMF, p.toPMF_off_independent, ?_⟩
    intro x
    rw [p.toPMF_membership_toReal]
    exact hp x
  · rintro ⟨p, hindependent, hp⟩
    refine ⟨IndependentSetDistribution.ofPMF p hindependent, ?_⟩
    intro x
    rw [IndependentSetDistribution.ofPMF_marginal]
    exact hp x

/-- Paper `sec:preliminaries`: restricting every weighted independent set gives
a feasible fractional colouring of every induced subgraph. -/
def FractionalColoring.induce (c : FractionalColoring G) (S : Set V) :
    FractionalColoring (G.induce S) where
  weights := c.weights.induce S
  cover x := by
    rw [IndependentSetWeights.induce_marginal]
    exact c.cover x.val

/-- Paper `sec:preliminaries`: the feasible induced colouring preserves total weight. -/
theorem FractionalColoring.induce_total (c : FractionalColoring G) (S : Set V) :
    (c.induce S).total = c.total :=
  c.weights.induce_total S

/-- Paper `sec:preliminaries`: an upper bound on feasible fractional weight
passes to induced subgraphs without assuming an attained minimum. -/
theorem exists_fractionalColoring_induce (S : Set V) (r : ℝ)
    (h : ∃ c : FractionalColoring G, c.total ≤ r) :
    ∃ c : FractionalColoring (G.induce S), c.total ≤ r := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.induce S, (c.induce_total S).trans_le hc⟩

/-- Paper `sec:preliminaries`: add a vertex by retaining the old independent-set
weights and giving its singleton weight one. -/
def FractionalColoring.extendVertex (a : V)
    (c : FractionalColoring (G.induce ({a}ᶜ : Set V))) : FractionalColoring G where
  weights := (c.weights.embedInduce ({a}ᶜ : Set V)).add
    (IndependentSetWeights.single G {a} (by simp [SimpleGraph.IsIndepSet]) 1 zero_le_one)
  cover x := by
    rw [IndependentSetWeights.marginal_add, IndependentSetWeights.marginal_single]
    by_cases hxa : x = a
    · subst x
      rw [IndependentSetWeights.embedInduce_marginal_of_notMem _ _ a (by simp)]
      simp
    · have hx : x ∈ ({a}ᶜ : Set V) := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff]
        using hxa
      rw [IndependentSetWeights.embedInduce_marginal _ _ ⟨x, hx⟩]
      simp only [Finset.mem_singleton, hxa, if_false, add_zero]
      convert c.cover ⟨x, hx⟩ using 1
      congr 1
      exact Subsingleton.elim _ _

/-- Paper `sec:preliminaries`: the explicit add-vertex construction increases
feasible total weight by exactly one. -/
theorem FractionalColoring.extendVertex_total (a : V)
    (c : FractionalColoring (G.induce ({a}ᶜ : Set V))) :
    (c.extendVertex a).total = c.total + 1 := by
  simp only [FractionalColoring.total, FractionalColoring.extendVertex,
    IndependentSetWeights.total_add, IndependentSetWeights.embedInduce_total,
    IndependentSetWeights.total_single]
  congr 2
  exact Subsingleton.elim _ _

/-- Paper `sec:preliminaries`: adding one vertex increases an available feasible
fractional-weight bound by at most one, without using an optimum. -/
theorem exists_fractionalColoring_extendVertex (a : V) (r : ℝ)
    (h : ∃ c : FractionalColoring (G.induce ({a}ᶜ : Set V)), c.total ≤ r) :
    ∃ c : FractionalColoring G, c.total ≤ r + 1 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.extendVertex a, ?_⟩
  rw [FractionalColoring.extendVertex_total]
  exact add_le_add hc le_rfl

end

end HadwigerConstant.Graph
