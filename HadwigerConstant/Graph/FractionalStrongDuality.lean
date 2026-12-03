import HadwigerConstant.Graph.FractionalDualBound
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Strong fractional-colouring duality

The target is equation `pre:fractionaldual`. The proof separates a constant
vector from the compact convex hull of independent-set incidence vectors.
Positive parts of the separating functional's coordinate coefficients give
nonnegative dual weights. This file assumes no packaged linear-programming
duality theorem or rational optimum.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Incidence vectors of independent sets in the primal programme `pre:fractionaldual`. -/
def independentIncidence (I : Finset V) (x : V) : ℝ := if x ∈ I then 1 else 0

/-- The incidence-vector generators of the finite convex hull used for `pre:fractionaldual`. -/
def independentIncidenceSet : Set (V → ℝ) :=
  independentIncidence '' {I : Finset V | G.IsIndepSet (I : Set V)}

/-- The possible probability marginal vectors used in the proof of `pre:fractionaldual`. -/
def independentMarginalSet : Set (V → ℝ) :=
  {z | ∃ p : IndependentSetDistribution G, ∀ x, p.marginal x = z x}

/-- The marginal set for `pre:fractionaldual` is convex by mixing probability distributions. -/
theorem independentMarginalSet_convex : Convex ℝ (independentMarginalSet G) := by
  rintro x ⟨p, hp⟩ y ⟨q, hq⟩ a b ha hb hab
  let m : IndependentSetDistribution G :=
    { weights := (p.weights.scale a ha).add (q.weights.scale b hb)
      normalized := by
        rw [IndependentSetWeights.total_add, IndependentSetWeights.total_scale,
          IndependentSetWeights.total_scale]
        simpa only [p.normalized, q.normalized, mul_one] using hab }
  refine ⟨m, ?_⟩
  intro v
  change ((p.weights.scale a ha).add (q.weights.scale b hb)).marginal v = (a • x + b • y) v
  rw [IndependentSetWeights.marginal_add, IndependentSetWeights.marginal_scale,
    IndependentSetWeights.marginal_scale]
  change a * p.marginal v + b * q.marginal v = (a • x + b • y) v
  rw [hp v, hq v]
  rfl

/-- Each independent incidence vector in `pre:fractionaldual` is a genuine probability marginal. -/
theorem independentIncidenceSet_subset_marginalSet :
    independentIncidenceSet G ⊆ independentMarginalSet G := by
  rintro z ⟨I, hI, rfl⟩
  let p : IndependentSetDistribution G :=
    { weights := IndependentSetWeights.single G I hI 1 zero_le_one
      normalized := IndependentSetWeights.total_single I hI 1 zero_le_one }
  refine ⟨p, ?_⟩
  intro x
  exact IndependentSetWeights.marginal_single I hI 1 zero_le_one x

/-- Convex combinations of the incidence vectors in `pre:fractionaldual`
remain actual probability marginal vectors. -/
theorem independentIncidenceHull_subset_marginalSet :
    convexHull ℝ (independentIncidenceSet G) ⊆ independentMarginalSet G :=
  convexHull_min (independentIncidenceSet_subset_marginalSet G)
    (independentMarginalSet_convex G)

/-- The incidence hull for `pre:fractionaldual` is compact because its generator set is finite. -/
theorem independentIncidenceHull_isCompact :
    IsCompact (convexHull ℝ (independentIncidenceSet G)) := by
  apply Set.Finite.isCompact_convexHull
  exact (Set.toFinite {I : Finset V | G.IsIndepSet (I : Set V)}).image independentIncidence

omit [Fintype V] in
/-- Every independent set supplies a point of the convex hull used for `pre:fractionaldual`. -/
theorem independentIncidence_mem_hull (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    independentIncidence I ∈ convexHull ℝ (independentIncidenceSet G) :=
  subset_convexHull ℝ _ ⟨I, hI, rfl⟩

omit [Fintype V] in
/-- The empty independent set supplies the zero vector in the hull for `pre:fractionaldual`. -/
theorem zero_mem_independentIncidenceHull :
    (0 : V → ℝ) ∈ convexHull ℝ (independentIncidenceSet G) := by
  have hzero : independentIncidence (∅ : Finset V) = (0 : V → ℝ) := by
    ext x
    simp [independentIncidence]
  rw [← hzero]
  exact independentIncidence_mem_hull G ∅ (by simp [SimpleGraph.IsIndepSet])

/-- Finite-coordinate representation of a separating functional for `pre:fractionaldual`. -/
theorem functional_coordinate_expansion (f : (V → ℝ) →L[ℝ] ℝ) (z : V → ℝ) :
    f z = ∑ x, z x * f (Pi.single x 1) := by
  have hz : (∑ x, z x • (Pi.single x 1 : V → ℝ)) = z := by
    ext x
    simp [Pi.single_apply]
  calc
    f z = f (∑ x, z x • (Pi.single x 1 : V → ℝ)) := congrArg f hz.symm
    _ = ∑ x, z x * f (Pi.single x 1) := by simp [map_sum]

/-- A separating functional on an incidence vector is its coordinate sum in `pre:fractionaldual`. -/
theorem functional_independentIncidence (f : (V → ℝ) →L[ℝ] ℝ) (I : Finset V) :
    f (independentIncidence I) = ∑ x ∈ I, f (Pi.single x 1) := by
  rw [functional_coordinate_expansion]
  simp [independentIncidence]

/-- A separating functional on a constant vector is the constant times its total coefficient sum. -/
theorem functional_constant (f : (V → ℝ) →L[ℝ] ℝ) (a : ℝ) :
    f (fun _ : V => a) = a * ∑ x, f (Pi.single x 1) := by
  rw [functional_coordinate_expansion, Finset.mul_sum]

omit [Fintype V] in
/-- Positive parts in `pre:fractionaldual` sum the original coefficients on the nonnegative subset. -/
theorem sum_positivePart_eq_filter (a : V → ℝ) (I : Finset V) :
    (∑ x ∈ I, max (a x) 0) = ∑ x ∈ I.filter (fun x => 0 ≤ a x), a x := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : 0 ≤ a x
  · simp only [hx, if_true, max_eq_left hx]
  · simp only [hx, if_false, max_eq_right (lt_of_not_ge hx).le]

/-- If `r` is below the fractional optimum, the constant marginal `1/r` lies
outside the hull in the separation proof of `pre:fractionaldual`. -/
theorem constant_not_mem_independentIncidenceHull (r : ℝ) (hr : 0 < r)
    (hχ : r < fractionalChromaticNumber G) :
    (fun _ : V => 1 / r) ∉ convexHull ℝ (independentIncidenceSet G) := by
  intro hmem
  obtain ⟨p, hp⟩ := independentIncidenceHull_subset_marginalSet G hmem
  have hbound : fractionalChromaticNumber G ≤ r :=
    (fractionalChromaticNumber_le_iff_distribution G r hr).mpr ⟨p, fun x => (hp x).ge⟩
  exact hχ.not_ge hbound

/-- Strong separation for `pre:fractionaldual`: every positive number below the
primal minimum is exceeded by the total of a feasible nonnegative vertex-dual weighting. -/
theorem exists_fractionalDualWeights_above_of_lt (r : ℝ) (hr : 0 < r)
    (hχ : r < fractionalChromaticNumber G) :
    ∃ d : FractionalDualWeights G, r < d.total := by
  obtain ⟨f, u, hf, hpoint⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (independentIncidenceSet G))
    (independentIncidenceHull_isCompact G).isClosed
    (constant_not_mem_independentIncidenceHull G r hr hχ)
  have hu : 0 < u := by
    simpa only [map_zero] using hf 0 (zero_mem_independentIncidenceHull G)
  let a : V → ℝ := fun x => f (Pi.single x 1)
  have hclip (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
      (∑ x ∈ I, max (a x) 0) < u := by
    let J := I.filter (fun x => 0 ≤ a x)
    have hJ : G.IsIndepSet (J : Set V) := by
      intro x hx y hy hxy
      exact hI (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
    calc
      (∑ x ∈ I, max (a x) 0) = ∑ x ∈ J, a x := sum_positivePart_eq_filter a I
      _ = f (independentIncidence J) := (functional_independentIncidence f J).symm
      _ < u := hf _ (independentIncidence_mem_hull G J hJ)
  let d : FractionalDualWeights G :=
    { weight x := max (a x) 0 / u
      nonneg x := div_nonneg (le_max_right _ _) hu.le
      independent_sum_le I hI := by
        rw [← Finset.sum_div]
        exact (div_le_one hu).mpr (hclip I hI).le }
  have hpoint' : u < (∑ x, a x) / r := by
    calc
      u < f (fun _ : V => 1 / r) := hpoint
      _ = (∑ x, a x) / r := by rw [functional_constant]; dsimp [a]; ring
  have hru : r * u < ∑ x, a x := by
    simpa only [mul_comm] using (lt_div_iff₀ hr).mp hpoint'
  refine ⟨d, ?_⟩
  change r < ∑ x, max (a x) 0 / u
  rw [← Finset.sum_div]
  apply (lt_div_iff₀ hu).mpr
  exact hru.trans_le (Finset.sum_le_sum (fun x _ => le_max_left (a x) 0))

/-- Strong duality in paper `pre:fractionaldual`: some feasible vertex weighting
has total exactly the attained fractional chromatic minimum. -/
theorem exists_optimal_fractionalDualWeights :
    ∃ d : FractionalDualWeights G, d.total = fractionalChromaticNumber G := by
  obtain ⟨d, hd⟩ := exists_maximal_fractionalDualWeights G
  refine ⟨d, le_antisymm d.total_le_fractionalChromaticNumber ?_⟩
  by_contra h
  have hgap : d.total < fractionalChromaticNumber G := lt_of_not_ge h
  let r : ℝ := (d.total + fractionalChromaticNumber G) / 2
  have hr : 0 < r := by
    have hn := d.total_nonneg
    dsimp [r]
    linarith
  have hdr : d.total < r := by dsimp [r]; linarith
  have hrχ : r < fractionalChromaticNumber G := by dsimp [r]; linarith
  obtain ⟨e, he⟩ := exists_fractionalDualWeights_above_of_lt G r hr hrχ
  have hmax := hd e
  linarith

/-- Paper `pre:fractionaldual`, with its maximum represented by `IsGreatest`:
the actual fractional chromatic number is the greatest feasible dual total. -/
theorem fractionalChromaticNumber_isGreatest_dualTotal :
    IsGreatest {r : ℝ | ∃ d : FractionalDualWeights G, d.total = r}
      (fractionalChromaticNumber G) := by
  refine ⟨exists_optimal_fractionalDualWeights G, ?_⟩
  rintro r ⟨d, rfl⟩
  exact d.total_le_fractionalChromaticNumber

/-- Every attained dual maximum has the value asserted in paper `pre:fractionaldual`. -/
theorem fractionalChromaticNumber_eq_dualMaximum (d : FractionalDualWeights G)
    (hd : ∀ e : FractionalDualWeights G, e.total ≤ d.total) :
    fractionalChromaticNumber G = d.total := by
  apply le_antisymm
  · obtain ⟨e, he⟩ := exists_optimal_fractionalDualWeights G
    rw [← he]
    exact hd e
  · exact d.total_le_fractionalChromaticNumber

/-- Numerical upper bounds in `pre:fractionaldual` are exactly the bounds on
all feasible dual vertex weightings. -/
theorem fractionalChromaticNumber_le_iff_dual_totals (r : ℝ) :
    fractionalChromaticNumber G ≤ r ↔ ∀ d : FractionalDualWeights G, d.total ≤ r := by
  constructor
  · intro h d
    exact d.total_le_fractionalChromaticNumber.trans h
  · intro h
    obtain ⟨d, hd⟩ := exists_optimal_fractionalDualWeights G
    rw [← hd]
    exact h d

/-- Strict lower bounds in `pre:fractionaldual` have actual dual witnesses,
including zero and negative thresholds. -/
theorem lt_fractionalChromaticNumber_iff_dual_witness (r : ℝ) :
    r < fractionalChromaticNumber G ↔ ∃ d : FractionalDualWeights G, r < d.total := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := exists_optimal_fractionalDualWeights G
    exact ⟨d, hd ▸ h⟩
  · rintro ⟨d, hd⟩
    exact hd.trans_le d.total_le_fractionalChromaticNumber

end

end HadwigerConstant.Graph
