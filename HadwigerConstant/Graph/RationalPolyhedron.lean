import HadwigerConstant.Graph.RationalLinearSystem
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Rational points of finite polyhedra

This file supplies the finite-polyhedron step for rational optimal weights in
paper `pre:fractionaldual`. At an extreme point the active constraint rows have
trivial kernel, because a nonzero common-kernel direction gives two nearby
feasible points with the original point as their midpoint. Rational recovery
then uses the separately proved linear-system theorem.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical Matrix Topology

noncomputable section

universe u v

variable {m : Type u} {n : Type v} [Fintype m] [Fintype n]

/-- Finite real linear inequalities used for rationality in `pre:fractionaldual`. -/
def realPolyhedron (A : Matrix m n ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  {x | ∀ i, (A *ᵥ x) i ≤ b i}

omit [Fintype m] in
/-- Linear behaviour of a constraint along a perturbation in `pre:fractionaldual`. -/
theorem polyhedron_row_add_smul (A : Matrix m n ℝ) (x d : n → ℝ) (t : ℝ) (i : m) :
    (A *ᵥ (x + t • d)) i = (A *ᵥ x) i + t * (A *ᵥ d) i := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- At an extreme point of the finite inequality set for `pre:fractionaldual`,
the active constraint rows have trivial common kernel. -/
theorem realPolyhedron_extreme_active_kernel (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) (hextreme : x ∈ (realPolyhedron A b).extremePoints ℝ)
    (d : n → ℝ) (hd : ∀ i, (A *ᵥ x) i = b i → (A *ᵥ d) i = 0) : d = 0 := by
  have hx : x ∈ realPolyhedron A b := hextreme.1
  have each (i : m) : ∀ᶠ t : ℝ in 𝓝 0, (A *ᵥ (x + t • d)) i ≤ b i := by
    by_cases hi : (A *ᵥ x) i = b i
    · exact Filter.Eventually.of_forall (fun t => by
        rw [polyhedron_row_add_smul, hi, hd i hi]
        simp)
    · have hstrict : (A *ᵥ x) i < b i := lt_of_le_of_ne (hx i) hi
      have hcontinuous : Continuous (fun t : ℝ => (A *ᵥ x) i + t * (A *ᵥ d) i) := by fun_prop
      have hopen : Set.Iio (b i) ∈ 𝓝 ((A *ᵥ x) i + (0 : ℝ) * (A *ᵥ d) i) :=
        isOpen_Iio.mem_nhds (by simpa using hstrict)
      have hsmall := hcontinuous.continuousAt.eventually hopen
      exact hsmall.mono (fun t ht => by
        rw [polyhedron_row_add_smul]
        exact ht.le)
  have hall : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ realPolyhedron A b :=
    Filter.eventually_all.mpr each
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hall
  have ht : 0 < ε / 2 := by linarith
  have htε : ε / 2 < ε := by linarith
  have hplus : x + (ε / 2) • d ∈ realPolyhedron A b :=
    hnear (by simpa only [Real.dist_eq, sub_zero, abs_of_pos ht] using htε)
  have hminus : x + (-(ε / 2)) • d ∈ realPolyhedron A b :=
    hnear (by simpa only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht] using htε)
  have hmid : midpoint ℝ (x + (ε / 2) • d) (x + (-(ε / 2)) • d) = x := by
    ext j
    simp only [midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, invOf_eq_inv]
    ring
  have hsegment : x ∈ openSegment ℝ (x + (ε / 2) • d) (x + (-(ε / 2)) • d) := by
    simpa only [hmid] using
      (midpoint_mem_openSegment (𝕜 := ℝ) (x + (ε / 2) • d) (x + (-(ε / 2)) • d))
  have heq : x + (ε / 2) • d = x :=
    ((mem_extremePoints.mp hextreme).2 _ hplus _ hminus hsegment).1
  ext j
  have hcoord := congrFun heq j
  change x j + (ε / 2) * d j = x j at hcoord
  have hmul : (ε / 2) * d j = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt ht)

/-- The finite rational inequality set used for rational optimality in `pre:fractionaldual`. -/
def rationalPolyhedron (A : Matrix m n ℚ) (b : m → ℚ) : Set (n → ℝ) :=
  realPolyhedron (A.map (Rat.castHom ℝ)) (fun i => (b i : ℝ))

/-- Every extreme point of the rational feasible polyhedron in `pre:fractionaldual`
has rational coordinates, by the injective active subsystem. -/
theorem rationalPolyhedron_extreme_rational (A : Matrix m n ℚ) (b : m → ℚ)
    (x : n → ℝ) (hextreme : x ∈ (rationalPolyhedron A b).extremePoints ℝ) :
    ∃ q : n → ℚ, ∀ j, (q j : ℝ) = x j := by
  let active : Type u := {i : m | (A.map (Rat.castHom ℝ) *ᵥ x) i = (b i : ℝ)}
  let C : Matrix active n ℚ := fun i j => A i.val j
  let c : active → ℚ := fun i => b i.val
  have hC : Function.Injective (C.map (Rat.castHom ℝ)).mulVec := by
    intro v w hvw
    apply sub_eq_zero.mp
    refine realPolyhedron_extreme_active_kernel (A.map (Rat.castHom ℝ))
      (fun i => (b i : ℝ)) x hextreme (v - w) ?_
    intro i hi
    have h := congrFun hvw (⟨i, hi⟩ : active)
    change (A.map (Rat.castHom ℝ) *ᵥ v) i = (A.map (Rat.castHom ℝ) *ᵥ w) i at h
    rw [Matrix.mulVec_sub]
    exact sub_eq_zero.mpr h
  have hx : C.map (Rat.castHom ℝ) *ᵥ x = fun i => (c i : ℝ) := by
    ext i
    exact i.property
  exact exists_rational_solution_of_real_injective C c x hC hx

omit [Fintype m] in
/-- The finite inequality set in `pre:fractionaldual` is closed. -/
theorem realPolyhedron_isClosed (A : Matrix m n ℝ) (b : m → ℝ) :
    IsClosed (realPolyhedron A b) := by
  unfold realPolyhedron
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_le _ continuous_const
  change Continuous (fun x : n → ℝ => ∑ j, A i j * x j)
  apply continuous_finsetSum
  intro j _
  exact continuous_const.mul (continuous_apply j)

/-- A compact nonempty rational polyhedron has a rational minimizer for every
continuous linear objective, as needed for rational optimality in `pre:fractionaldual`. -/
theorem rationalPolyhedron_exists_rational_minimizer (A : Matrix m n ℚ) (b : m → ℚ)
    (hcompact : IsCompact (rationalPolyhedron A b)) (hne : (rationalPolyhedron A b).Nonempty)
    (f : (n → ℝ) →L[ℝ] ℝ) :
    ∃ q : n → ℚ, (fun j => (q j : ℝ)) ∈ rationalPolyhedron A b ∧
      ∀ x ∈ rationalPolyhedron A b, f (fun j => (q j : ℝ)) ≤ f x := by
  let E : Set (n → ℝ) :=
    {x ∈ rationalPolyhedron A b | ∀ y ∈ rationalPolyhedron A b, (-f) y ≤ (-f) x}
  have hexposed : IsExposed ℝ (rationalPolyhedron A b) E := fun _ => ⟨-f, rfl⟩
  have hEnonempty : E.Nonempty := by
    obtain ⟨x, hx, hmin⟩ := hcompact.exists_isMinOn hne f.continuous.continuousOn
    refine ⟨x, hx, ?_⟩
    intro y hy
    exact neg_le_neg (hmin hy)
  obtain ⟨x, hx⟩ := (hexposed.isCompact hcompact).extremePoints_nonempty hEnonempty
  have hxp := hexposed.isExtreme.extremePoints_subset_extremePoints hx
  obtain ⟨q, hq⟩ := rationalPolyhedron_extreme_rational A b x hxp
  have heq : (fun j => (q j : ℝ)) = x := funext hq
  refine ⟨q, ?_, ?_⟩
  · rw [heq]
    exact hx.1.1
  · intro y hy
    rw [heq]
    exact neg_le_neg_iff.mp (hx.1.2 y hy)

end

end HadwigerConstant.Graph
