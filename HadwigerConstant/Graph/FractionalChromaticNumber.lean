import HadwigerConstant.Graph.FractionalColoring
import Mathlib.Topology.Order.Compact

/-!
# The attained fractional chromatic number

This file implements the minimum in paper `sec:preliminaries` by compactness
of a finite-dimensional feasible sublevel. Singleton independent sets give a
feasible total equal to the graph order. Nonnegative weights in that sublevel
lie in a compact coordinate box. The continuous total therefore has a minimum.
No linear-programming duality or rational optimality is assumed.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Paper `sec:preliminaries`: give each singleton independent set weight one,
written as a finite sum to retain every vertex's contribution. -/
def singletonFractionalWeights : IndependentSetWeights G where
  weight I := ∑ x : V, if I = {x} then 1 else 0
  nonneg I := Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  off_independent I hI := by
    apply Finset.sum_eq_zero
    intro x _
    by_cases hIx : I = {x}
    · exact False.elim (hI (by simp [hIx, SimpleGraph.IsIndepSet]))
    · simp [hIx]

/-- Paper `sec:preliminaries`: singleton weights give a feasible fractional colouring. -/
def FractionalColoring.singletons : FractionalColoring G where
  weights := singletonFractionalWeights G
  cover x := by
    have hweight : 1 ≤ (singletonFractionalWeights G).weight {x} := by
      change (1 : ℝ) ≤ ∑ y : V, if ({x} : Finset V) = {y} then 1 else 0
      simp only [Finset.singleton_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact le_rfl
    have hmarginal : (singletonFractionalWeights G).weight {x} ≤
        (singletonFractionalWeights G).marginal x := by
      have h := Finset.single_le_sum
        (s := (Finset.univ : Finset (Finset V))) (a := {x})
        (f := fun I => if x ∈ I then (singletonFractionalWeights G).weight I else 0)
        (fun I _ => by
          by_cases hx : x ∈ I
          · simpa [hx] using (singletonFractionalWeights G).nonneg I
          · simp [hx]) (Finset.mem_univ {x})
      simpa [IndependentSetWeights.marginal] using h
    exact hweight.trans hmarginal

/-- Paper `sec:preliminaries`: the singleton colouring has total exactly the finite order. -/
theorem FractionalColoring.singletons_total :
    (FractionalColoring.singletons G).total = Fintype.card V := by
  change (∑ I : Finset V, ∑ x : V, if I = {x} then (1 : ℝ) else 0) = Fintype.card V
  rw [Finset.sum_comm]
  simp

/-- Raw finite objective for the minimum defined in paper `sec:preliminaries`. -/
private def weightTotal (w : Finset V → ℝ) : ℝ := ∑ I, w I

/-- Raw vertex constraint for the fractional minimum in paper `sec:preliminaries`. -/
private def weightMarginal (w : Finset V → ℝ) (x : V) : ℝ :=
  ∑ I, if x ∈ I then w I else 0

/-- The feasible region of the fractional-colouring minimum in `sec:preliminaries`. -/
private def feasibleWeights (w : Finset V → ℝ) : Prop :=
  (∀ I : Finset V, 0 ≤ w I) ∧
  (∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → w I = 0) ∧
  ∀ x : V, 1 ≤ weightMarginal w x

/-- Bundle a feasible vector as the colouring used in paper `sec:preliminaries`. -/
private def colouringOfFeasible {w : Finset V → ℝ} (h : feasibleWeights G w) :
    FractionalColoring G :=
  ⟨⟨w, h.1, h.2.1⟩, h.2.2⟩

/-- Every checked fractional colouring lies in the raw feasible region of `sec:preliminaries`. -/
private theorem colouring_feasible (c : FractionalColoring G) :
    feasibleWeights G c.weights.weight :=
  ⟨c.weights.nonneg, c.weights.off_independent, c.cover⟩

/-- Continuity of the finite objective defining the minimum in `sec:preliminaries`. -/
private theorem continuous_weightTotal : Continuous (weightTotal (V := V)) := by
  apply continuous_finsetSum
  intro I _
  exact continuous_apply I

/-- Continuity of each finite coverage constraint in `sec:preliminaries`. -/
private theorem continuous_weightMarginal (x : V) :
    Continuous (fun w : Finset V → ℝ => weightMarginal w x) := by
  apply continuous_finsetSum
  intro I _
  by_cases hx : x ∈ I
  · simpa only [if_pos hx] using (continuous_apply I : Continuous (fun w : Finset V → ℝ => w I))
  · simpa only [if_neg hx] using (continuous_const : Continuous (fun _ : Finset V → ℝ => (0 : ℝ)))

/-- The fractional feasible region in `sec:preliminaries` is an intersection of closed constraints. -/
private theorem isClosed_feasibleWeights : IsClosed {w : Finset V → ℝ | feasibleWeights G w} := by
  have hn : IsClosed {w : Finset V → ℝ | ∀ I : Finset V, 0 ≤ w I} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter (fun I => isClosed_le continuous_const (continuous_apply I))
  have hz : IsClosed {w : Finset V → ℝ |
      ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → w I = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter (fun I => isClosed_iInter
      (fun _ => isClosed_eq (continuous_apply I) continuous_const))
  have hc : IsClosed {w : Finset V → ℝ | ∀ x : V, 1 ≤ weightMarginal w x} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter (fun x => isClosed_le continuous_const (continuous_weightMarginal x))
  exact hn.inter (hz.inter hc)

/-- A bounded feasible sublevel for the minimum in `sec:preliminaries` is compact. -/
private theorem isCompact_fractionalSublevel (N : ℝ) :
    IsCompact {w : Finset V → ℝ | feasibleWeights G w ∧ weightTotal w ≤ N} := by
  have hclosed : IsClosed {w : Finset V → ℝ | feasibleWeights G w ∧ weightTotal w ≤ N} :=
    (isClosed_feasibleWeights G).inter (isClosed_le continuous_weightTotal continuous_const)
  apply (isCompact_Icc : IsCompact (Set.Icc (0 : Finset V → ℝ) (fun _ => N))).of_isClosed_subset hclosed
  intro w hw
  refine ⟨hw.1.1, ?_⟩
  intro I
  exact (Finset.single_le_sum (fun J _ => hw.1.1 J) (Finset.mem_univ I)).trans hw.2

/-- Paper `sec:preliminaries`: a feasible fractional colouring of globally least
total exists, by the extreme value theorem on a compact feasible sublevel. -/
theorem exists_minimum_fractionalColoring :
    ∃ c : FractionalColoring G, ∀ d : FractionalColoring G, c.total ≤ d.total := by
  let N : ℝ := Fintype.card V
  have hne : {w : Finset V → ℝ | feasibleWeights G w ∧ weightTotal w ≤ N}.Nonempty := by
    refine ⟨(FractionalColoring.singletons G).weights.weight,
      colouring_feasible G (FractionalColoring.singletons G), ?_⟩
    change (FractionalColoring.singletons G).total ≤ N
    exact (FractionalColoring.singletons_total G).le
  obtain ⟨w, hw, hmin⟩ := (isCompact_fractionalSublevel G N).exists_isMinOn hne
    continuous_weightTotal.continuousOn
  refine ⟨colouringOfFeasible G hw.1, ?_⟩
  intro d
  change weightTotal w ≤ d.total
  by_cases hd : d.total ≤ N
  · exact hmin ⟨colouring_feasible G d, hd⟩
  · exact hw.2.trans (lt_of_not_ge hd).le

/-- An attained minimum colouring for the definition of `χ_f` in `sec:preliminaries`. -/
def minimumFractionalColoring : FractionalColoring G :=
  (exists_minimum_fractionalColoring G).choose

/-- Paper `sec:preliminaries`: the fractional chromatic number is the attained
minimum total of a nonnegative fractional colouring by independent sets. -/
def fractionalChromaticNumber : ℝ := (minimumFractionalColoring G).total

/-- Paper `sec:preliminaries`: the minimum is a lower bound for every feasible total. -/
theorem fractionalChromaticNumber_le_total (c : FractionalColoring G) :
    fractionalChromaticNumber G ≤ c.total :=
  (exists_minimum_fractionalColoring G).choose_spec c

/-- Paper `sec:preliminaries`: the fractional chromatic minimum is attained exactly. -/
theorem fractionalChromaticNumber_attained :
    ∃ c : FractionalColoring G, c.total = fractionalChromaticNumber G :=
  ⟨minimumFractionalColoring G, rfl⟩

/-- Paper `sec:preliminaries`: numerical upper bounds are equivalent to feasible
fractional colourings of at most that total, using the proved attainment theorem. -/
theorem fractionalChromaticNumber_le_iff_feasible (r : ℝ) :
    fractionalChromaticNumber G ≤ r ↔ ∃ c : FractionalColoring G, c.total ≤ r := by
  constructor
  · exact fun h => ⟨minimumFractionalColoring G, h⟩
  · rintro ⟨c, hc⟩
    exact (fractionalChromaticNumber_le_total G c).trans hc

/-- Paper `sec:preliminaries`: the fractional chromatic number is nonnegative. -/
theorem fractionalChromaticNumber_nonneg : 0 ≤ fractionalChromaticNumber G :=
  (minimumFractionalColoring G).weights.total_nonneg

/-- Paper `sec:preliminaries`: singleton independent sets bound the minimum by the graph order. -/
theorem fractionalChromaticNumber_le_card : fractionalChromaticNumber G ≤ Fintype.card V := by
  calc
    fractionalChromaticNumber G ≤ (FractionalColoring.singletons G).total :=
      fractionalChromaticNumber_le_total G _
    _ = Fintype.card V := FractionalColoring.singletons_total G

/-- Paper `sec:preliminaries`: every existing vertex forces fractional chromatic number at least one. -/
theorem one_le_fractionalChromaticNumber_of_vertex (x : V) : 1 ≤ fractionalChromaticNumber G :=
  ((minimumFractionalColoring G).cover x).trans
    ((minimumFractionalColoring G).weights.marginal_le_total x)

/-- Paper `sec:preliminaries`: a non-null graph has fractional chromatic number at least one. -/
theorem one_le_fractionalChromaticNumber [Nonempty V] : 1 ≤ fractionalChromaticNumber G :=
  one_le_fractionalChromaticNumber_of_vertex G (Classical.choice inferInstance)

/-- Paper `sec:preliminaries`: the null graph has fractional chromatic number zero. -/
theorem fractionalChromaticNumber_zero [IsEmpty V] : fractionalChromaticNumber G = 0 := by
  apply le_antisymm
  · simpa using fractionalChromaticNumber_le_card G
  · exact fractionalChromaticNumber_nonneg G

/-- Paper `sec:preliminaries`: fractional chromatic number zero characterises the null graph. -/
theorem fractionalChromaticNumber_zero_iff : fractionalChromaticNumber G = 0 ↔ IsEmpty V := by
  constructor
  · intro hzero
    refine ⟨fun x => ?_⟩
    have h := one_le_fractionalChromaticNumber_of_vertex G x
    rw [hzero] at h
    norm_num at h
  · intro h
    letI := h
    exact fractionalChromaticNumber_zero G

/-- Paper `sec:preliminaries`: the probabilistic formulation with finite real masses,
now for the attained fractional chromatic number itself. -/
theorem fractionalChromaticNumber_le_iff_distribution (r : ℝ) (hr : 0 < r) :
    fractionalChromaticNumber G ≤ r ↔
      ∃ p : IndependentSetDistribution G, ∀ x, 1 / r ≤ p.marginal x :=
  (fractionalChromaticNumber_le_iff_feasible G r).trans
    (exists_fractionalColoring_total_le_iff_distribution r hr)

/-- Paper `sec:preliminaries`: the exact probabilistic formulation of `χ_f ≤ r`
using a genuine mathlib PMF, with no unproved minimum-attainment assumption. -/
theorem fractionalChromaticNumber_le_iff_pmf (r : ℝ) (hr : 0 < r) :
    fractionalChromaticNumber G ≤ r ↔
      ∃ p : PMF (Finset V),
        (∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → p I = 0) ∧
        ∀ x, 1 / r ≤ (p.toOuterMeasure {I : Finset V | x ∈ I}).toReal :=
  (fractionalChromaticNumber_le_iff_feasible G r).trans
    (exists_fractionalColoring_total_le_iff_pmf r hr)

/-- Paper `sec:preliminaries`: taking an induced subgraph cannot increase `χ_f`. -/
theorem fractionalChromaticNumber_induce_le (S : Set V) :
    fractionalChromaticNumber (G.induce S) ≤ fractionalChromaticNumber G := by
  calc
    fractionalChromaticNumber (G.induce S) ≤ ((minimumFractionalColoring G).induce S).total :=
      fractionalChromaticNumber_le_total (G.induce S) _
    _ = fractionalChromaticNumber G := (minimumFractionalColoring G).induce_total S

/-- Paper `sec:preliminaries`: adding one vertex increases `χ_f` by at most one. -/
theorem fractionalChromaticNumber_le_delete_vertex_add_one (a : V) :
    fractionalChromaticNumber G ≤ fractionalChromaticNumber (G.induce ({a}ᶜ : Set V)) + 1 := by
  let c := minimumFractionalColoring (G.induce ({a}ᶜ : Set V))
  calc
    fractionalChromaticNumber G ≤ (c.extendVertex a).total :=
      fractionalChromaticNumber_le_total G _
    _ = c.total + 1 := c.extendVertex_total a
    _ = fractionalChromaticNumber (G.induce ({a}ᶜ : Set V)) + 1 := rfl

end

end HadwigerConstant.Graph
