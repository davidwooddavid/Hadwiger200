import HadwigerConstant.Graph.FractionalChromaticNumber
import HadwigerConstant.Graph.RationalPolyhedron

/-!
# Rational optimal fractional colourings

The fractional programme of paper `pre:fractionaldual` has rational coefficients.
This file writes its nonnegativity, support, coverage and total constraints as
a finite rational polyhedron. The checked rational-polyhedron minimizer theorem
supplies exact optimal rational weights. The actual fractional chromatic number
is consequently rational.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical Matrix

noncomputable section

universe u

variable {V : Type u} [Fintype V] (G : SimpleGraph V)

/-- Rational vertex coverage commutes with the real embedding in `pre:fractionaldual`. -/
private theorem cast_fractionalMarginal (w : Finset V → ℚ) (x : V) :
    (Rat.castHom ℝ) (∑ I, if x ∈ I then w I else 0) =
      ∑ I, if x ∈ I then (w I : ℝ) else 0 := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hx : x ∈ I <;> simp [hx]

/-- Rational feasible weights for the fractional programme in `pre:fractionaldual`. -/
structure RationalFractionalColoring (G : SimpleGraph V) where
  weight : Finset V → ℚ
  nonneg : ∀ I : Finset V, 0 ≤ weight I
  off_independent : ∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → weight I = 0
  cover : ∀ x : V, 1 ≤ ∑ I, if x ∈ I then weight I else 0

/-- The total rational weight in the programme `pre:fractionaldual`. -/
def RationalFractionalColoring.total (c : RationalFractionalColoring G) : ℚ := ∑ I, c.weight I

/-- Rational feasibility in `pre:fractionaldual` gives an actual real fractional colouring. -/
def RationalFractionalColoring.toFractionalColoring (c : RationalFractionalColoring G) :
    FractionalColoring G where
  weights :=
    { weight I := (c.weight I : ℝ)
      nonneg I := by exact_mod_cast c.nonneg I
      off_independent I hI := by rw [c.off_independent I hI]; norm_num }
  cover x := by
    change (1 : ℝ) ≤ ∑ I, if x ∈ I then (c.weight I : ℝ) else 0
    have h : (Rat.castHom ℝ) (1 : ℚ) ≤
        (Rat.castHom ℝ) (∑ I, if x ∈ I then c.weight I else 0) := Rat.cast_le.mpr (c.cover x)
    simpa only [map_one, cast_fractionalMarginal] using h

/-- Embedding a rational fractional colouring in the reals preserves its total in `pre:fractionaldual`. -/
theorem RationalFractionalColoring.toFractionalColoring_total (c : RationalFractionalColoring G) :
    c.toFractionalColoring.total = (c.total : ℝ) := by
  change (∑ I, (c.weight I : ℝ)) = (Rat.castHom ℝ) (∑ I, c.weight I)
  rw [map_sum]
  simp only [Rat.coe_castHom]

/-- The four finite row families of the rational programme in `pre:fractionaldual`. -/
private abbrev FractionalConstraint (V : Type u) :=
  (Finset V ⊕ Finset V) ⊕ (V ⊕ Unit)

/-- Rational coefficients for nonnegativity, independent support, coverage and total in `pre:fractionaldual`. -/
private def fractionalConstraintMatrix : Matrix (FractionalConstraint V) (Finset V) ℚ :=
  fun row J => match row with
    | Sum.inl (Sum.inl I) => if I = J then -1 else 0
    | Sum.inl (Sum.inr I) => if G.IsIndepSet (I : Set V) then 0 else if I = J then 1 else 0
    | Sum.inr (Sum.inl x) => if x ∈ J then -1 else 0
    | Sum.inr (Sum.inr _) => 1

/-- Rational right-hand sides, with the integer singleton total bound, in `pre:fractionaldual`. -/
private def fractionalConstraintBounds : FractionalConstraint V → ℚ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => -1
  | Sum.inr (Sum.inr _) => Fintype.card V

/-- The nonnegativity row of the rational programme `pre:fractionaldual`. -/
private theorem fractionalRow_nonneg (w : Finset V → ℝ) (I : Finset V) :
    ((fractionalConstraintMatrix G).map (Rat.castHom ℝ) *ᵥ w) (Sum.inl (Sum.inl I)) = -w I := by
  simp [fractionalConstraintMatrix, Matrix.mulVec, dotProduct, apply_ite, ite_mul]

/-- The independent-support row of the rational programme `pre:fractionaldual`. -/
private theorem fractionalRow_support (w : Finset V → ℝ) (I : Finset V) :
    ((fractionalConstraintMatrix G).map (Rat.castHom ℝ) *ᵥ w) (Sum.inl (Sum.inr I)) =
      if G.IsIndepSet (I : Set V) then 0 else w I := by
  by_cases hI : G.IsIndepSet (I : Set V) <;>
    simp [fractionalConstraintMatrix, Matrix.mulVec, dotProduct, hI, apply_ite, ite_mul]

/-- The coverage row of the rational programme `pre:fractionaldual`. -/
private theorem fractionalRow_cover (w : Finset V → ℝ) (x : V) :
    ((fractionalConstraintMatrix G).map (Rat.castHom ℝ) *ᵥ w) (Sum.inr (Sum.inl x)) =
      -(∑ I, if x ∈ I then w I else 0) := by
  change (∑ I : Finset V, ((if x ∈ I then (-1 : ℚ) else 0 : ℚ) : ℝ) * w I) =
    -(∑ I, if x ∈ I then w I else 0)
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro I _
  by_cases hx : x ∈ I <;> simp [hx]

/-- The total row of the rational programme `pre:fractionaldual`. -/
private theorem fractionalRow_total (w : Finset V → ℝ) :
    ((fractionalConstraintMatrix G).map (Rat.castHom ℝ) *ᵥ w) (Sum.inr (Sum.inr ())) = ∑ I, w I := by
  simp [fractionalConstraintMatrix, Matrix.mulVec, dotProduct]

/-- The literal finite rational feasible polyhedron for `pre:fractionaldual`. -/
private def fractionalPolyhedron : Set (Finset V → ℝ) :=
  rationalPolyhedron (fractionalConstraintMatrix G) (fractionalConstraintBounds (V := V))

/-- The rational row encoding is exactly the nonnegative supported fractional
programme of `pre:fractionaldual`, restricted by the integer singleton bound. -/
private theorem mem_fractionalPolyhedron_iff (w : Finset V → ℝ) :
    w ∈ fractionalPolyhedron G ↔
      (∀ I : Finset V, 0 ≤ w I) ∧
      (∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → w I = 0) ∧
      (∀ x : V, 1 ≤ ∑ I, if x ∈ I then w I else 0) ∧
      (∑ I, w I) ≤ (Fintype.card V : ℝ) := by
  constructor
  · intro h
    change ∀ row, ((fractionalConstraintMatrix G).map (Rat.castHom ℝ) *ᵥ w) row ≤
      (fractionalConstraintBounds row : ℝ) at h
    have hn (I : Finset V) : 0 ≤ w I := by
      have hi := h (Sum.inl (Sum.inl I))
      rw [fractionalRow_nonneg] at hi
      simpa [fractionalConstraintBounds] using hi
    refine ⟨hn, ?_, ?_, ?_⟩
    · intro I hI
      have hi := h (Sum.inl (Sum.inr I))
      rw [fractionalRow_support] at hi
      have hlo : w I ≤ 0 := by simpa [fractionalConstraintBounds, hI] using hi
      exact le_antisymm hlo (hn I)
    · intro x
      have hx := h (Sum.inr (Sum.inl x))
      rw [fractionalRow_cover] at hx
      simpa [fractionalConstraintBounds] using hx
    · have ht := h (Sum.inr (Sum.inr ()))
      rw [fractionalRow_total] at ht
      simpa [fractionalConstraintBounds] using ht
  · rintro ⟨hn, hz, hc, ht⟩
    change ∀ row, ((fractionalConstraintMatrix G).map (Rat.castHom ℝ) *ᵥ w) row ≤
      (fractionalConstraintBounds row : ℝ)
    intro row
    rcases row with (I | I) | (x | u)
    · rw [fractionalRow_nonneg]
      simpa [fractionalConstraintBounds] using neg_nonpos.mpr (hn I)
    · rw [fractionalRow_support]
      by_cases hI : G.IsIndepSet (I : Set V)
      · simp [fractionalConstraintBounds, hI]
      · simp [fractionalConstraintBounds, hI, hz I hI]
    · rw [fractionalRow_cover]
      simpa [fractionalConstraintBounds] using neg_le_neg (hc x)
    · cases u
      rw [fractionalRow_total]
      simpa [fractionalConstraintBounds] using ht

/-- The feasible fractional polyhedron of `pre:fractionaldual` is compact. -/
private theorem fractionalPolyhedron_isCompact : IsCompact (fractionalPolyhedron G) := by
  have hclosed : IsClosed (fractionalPolyhedron G) :=
    realPolyhedron_isClosed _ _
  apply (isCompact_Icc : IsCompact
    (Set.Icc (0 : Finset V → ℝ) (fun _ => (Fintype.card V : ℝ)))).of_isClosed_subset hclosed
  intro w hw
  obtain ⟨hn, _, _, ht⟩ := (mem_fractionalPolyhedron_iff G w).mp hw
  refine ⟨hn, ?_⟩
  intro I
  exact (Finset.single_le_sum (fun J _ => hn J) (Finset.mem_univ I)).trans ht

/-- Every colouring below the singleton bound belongs to the rational polyhedron
used to prove rational optimality in `pre:fractionaldual`. -/
private theorem colouring_mem_fractionalPolyhedron (c : FractionalColoring G)
    (hc : c.total ≤ (Fintype.card V : ℝ)) : c.weights.weight ∈ fractionalPolyhedron G :=
  (mem_fractionalPolyhedron_iff G _).mpr
    ⟨c.weights.nonneg, c.weights.off_independent, c.cover, hc⟩

/-- The total-weight continuous linear objective of the rational programme `pre:fractionaldual`. -/
private def fractionalTotalObjective : (Finset V → ℝ) →L[ℝ] ℝ :=
  ∑ I, ContinuousLinearMap.proj I

/-- The objective in `pre:fractionaldual` is the literal sum of its coordinates. -/
private theorem fractionalTotalObjective_apply (w : Finset V → ℝ) :
    fractionalTotalObjective w = ∑ I, w I := by
  simp [fractionalTotalObjective]

/-- Rational optimality for paper `pre:fractionaldual`: the fractional minimum
is attained by nonnegative rational weights on independent sets. -/
theorem exists_optimal_rationalFractionalColoring :
    ∃ c : RationalFractionalColoring G, (c.total : ℝ) = fractionalChromaticNumber G := by
  have hne : (fractionalPolyhedron G).Nonempty :=
    ⟨(FractionalColoring.singletons G).weights.weight,
      colouring_mem_fractionalPolyhedron G (FractionalColoring.singletons G)
        (FractionalColoring.singletons_total G).le⟩
  obtain ⟨q, hq, hqmin⟩ := rationalPolyhedron_exists_rational_minimizer
    (fractionalConstraintMatrix G) (fractionalConstraintBounds (V := V))
    (fractionalPolyhedron_isCompact G) hne (fractionalTotalObjective (V := V))
  obtain ⟨hn, hz, hc, _⟩ := (mem_fractionalPolyhedron_iff G (fun I => (q I : ℝ))).mp hq
  let c : RationalFractionalColoring G :=
    { weight := q
      nonneg I := by exact_mod_cast hn I
      off_independent I hI := by exact_mod_cast hz I hI
      cover x := by
        apply (Rat.cast_le (K := ℝ)).mp
        change (Rat.castHom ℝ) (1 : ℚ) ≤ (Rat.castHom ℝ) (∑ I, if x ∈ I then q I else 0)
        rw [map_one, cast_fractionalMarginal]
        exact hc x }
  have hupper : c.toFractionalColoring.total ≤ fractionalChromaticNumber G := by
    have h := hqmin (minimumFractionalColoring G).weights.weight
      (colouring_mem_fractionalPolyhedron G (minimumFractionalColoring G)
        (fractionalChromaticNumber_le_card G))
    rw [fractionalTotalObjective_apply, fractionalTotalObjective_apply] at h
    exact h
  have hopt : c.toFractionalColoring.total = fractionalChromaticNumber G :=
    le_antisymm hupper (fractionalChromaticNumber_le_total G c.toFractionalColoring)
  exact ⟨c, c.toFractionalColoring_total.symm.trans hopt⟩

/-- The attained fractional chromatic number in `pre:fractionaldual` is rational. -/
theorem fractionalChromaticNumber_rational :
    ∃ q : ℚ, (q : ℝ) = fractionalChromaticNumber G := by
  obtain ⟨c, hc⟩ := exists_optimal_rationalFractionalColoring G
  exact ⟨c.total, hc⟩

/-- The real weighting interface of `pre:fractionaldual` has an optimum whose
entire finite weight function is the image of a rational function. -/
theorem exists_optimal_fractionalColoring_rational_weights :
    ∃ (c : FractionalColoring G) (q : Finset V → ℚ),
      c.total = fractionalChromaticNumber G ∧ ∀ I, (q I : ℝ) = c.weights.weight I := by
  obtain ⟨c, hc⟩ := exists_optimal_rationalFractionalColoring G
  exact ⟨c.toFractionalColoring, c.weight, c.toFractionalColoring_total.trans hc, fun _ => rfl⟩

end

end HadwigerConstant.Graph
