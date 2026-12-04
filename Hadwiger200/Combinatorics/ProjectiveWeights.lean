import Mathlib

/-!
# Weighted projective-plane incidences

This file proves the real-weight identities of Section 3.3, equation
`list:lineweights`, by the paper's double-counting argument. The finite
incidence hypotheses are stated explicitly. No plane construction or
integer rounding theorem is assumed to have been proved here.
-/

set_option autoImplicit false

namespace HadwigerConstant

/-- The finite incidence properties used in Section 3.3. The paper obtains
these properties from a projective plane over a finite field. -/
structure ProjectivePlaneIncidence (Point Line : Type*)
    [Fintype Point] [Fintype Line] [DecidableEq Point] [DecidableEq Line]
    (d : ℕ) where
  linePoints : Line → Finset Point
  line_card : ∀ l, (linePoints l).card = d + 1
  point_degree : ∀ p, (Finset.univ.filter fun l => p ∈ linePoints l).card = d + 1
  point_count : Fintype.card Point = d ^ 2 + d + 1
  line_count : Fintype.card Line = d ^ 2 + d + 1
  unique_common_line : ∀ p q, p ≠ q → ∃! l, p ∈ linePoints l ∧ q ∈ linePoints l

namespace ProjectivePlaneIncidence

variable {Point Line : Type*} [Fintype Point] [Fintype Line]
  [DecidableEq Point] [DecidableEq Line] {d : ℕ}
variable (P : ProjectivePlaneIncidence Point Line d)

/-- Convert mathlib's finite projective plane to the precise finite-incidence
data used in Section 3.3. The cardinality and uniqueness fields are proved
from mathlib's projective-plane axioms. No weighted identity is assumed. -/
noncomputable def ofConfiguration [Membership Point Line]
    [Configuration.ProjectivePlane Point Line] :
    ProjectivePlaneIncidence Point Line (Configuration.ProjectivePlane.order Point Line) := by
  classical
  refine
    { linePoints := fun l => Finset.univ.filter fun p => p ∈ l
      line_card := ?_
      point_degree := ?_
      point_count := Configuration.ProjectivePlane.card_points Point Line
      line_count := Configuration.ProjectivePlane.card_lines Point Line
      unique_common_line := ?_ }
  · intro l
    simpa [Configuration.pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.ProjectivePlane.pointCount_eq Point l
  · intro p
    simpa [Configuration.lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      Configuration.ProjectivePlane.lineCount_eq Line p
  · intro p q hpq
    refine ⟨Configuration.HasLines.mkLine hpq, ?_, ?_⟩
    · simpa using Configuration.HasLines.mkLine_ax hpq
    · intro l hl
      have hl' : p ∈ l ∧ q ∈ l := by simpa using hl
      exact (Configuration.Nondegenerate.eq_or_eq
        hl'.1 hl'.2 (Configuration.HasLines.mkLine_ax hpq).1
          (Configuration.HasLines.mkLine_ax hpq).2).resolve_left hpq

/-- The lines containing a point, as used in the point-load sum following
equation `list:lineweights`. -/
def linesThrough (p : Point) : Finset Line :=
  Finset.univ.filter fun l => p ∈ P.linePoints l

/-- The common lines of two points. The unique-line property will be
converted to a cardinality statement before double counting. -/
def commonLines (p q : Point) : Finset Line :=
  Finset.univ.filter fun l => p ∈ P.linePoints l ∧ q ∈ P.linePoints l

@[simp]
theorem card_linesThrough (p : Point) : (P.linesThrough p).card = d + 1 :=
  P.point_degree p

@[simp]
theorem commonLines_self (p : Point) : P.commonLines p p = P.linesThrough p := by
  ext l
  simp [commonLines, linesThrough]

/-- Distinct points have one common line, in the finite-set form needed
for the double sum in Section 3.3. -/
theorem card_commonLines (p q : Point) (hpq : p ≠ q) :
    (P.commonLines p q).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa [commonLines] using P.unique_common_line p q hpq

/-- Count each point once for every line containing it. This is the
double-counting step used to show that the line weights sum to one. -/
theorem sum_line_sums (u : Point → ℝ) :
    (∑ l, ∑ p ∈ P.linePoints l, u p) = ((d : ℝ) + 1) * ∑ p, u p := by
  classical
  calc
    (∑ l, ∑ p ∈ P.linePoints l, u p) =
        ∑ p, ∑ l ∈ P.linesThrough p, u p := by
      simp only [linesThrough, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ = ∑ p, ((d : ℝ) + 1) * u p := by
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((d : ℝ) + 1) * ∑ p, u p := by rw [Finset.mul_sum]

/-- Double-count incidences with lines through one fixed point. The fixed
point is counted `d + 1` times and every other point once. Writing the
answer as `d * u p + sum u` includes the fixed point's first copy in the
unrestricted sum, exactly as in the paper's point-load calculation. -/
theorem sum_line_sums_through (u : Point → ℝ) (p : Point) :
    (∑ l ∈ P.linesThrough p, ∑ q ∈ P.linePoints l, u q) =
      (d : ℝ) * u p + ∑ q, u q := by
  classical
  have interchange :
      (∑ l ∈ P.linesThrough p, ∑ q ∈ P.linePoints l, u q) =
        ∑ q, ∑ l ∈ P.commonLines p q, u q := by
    calc
      (∑ l ∈ P.linesThrough p, ∑ q ∈ P.linePoints l, u q) =
          ∑ l, ∑ q, if p ∈ P.linePoints l ∧ q ∈ P.linePoints l then u q else 0 := by
        simp only [linesThrough, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hp : p ∈ P.linePoints l
        · simp [hp]
        · simp [hp]
      _ = ∑ q, ∑ l, if p ∈ P.linePoints l ∧ q ∈ P.linePoints l then u q else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ q, ∑ l ∈ P.commonLines p q, u q := by
        simp only [commonLines, Finset.sum_filter]
  rw [interchange]
  have coeff (q : Point) :
      (∑ l ∈ P.commonLines p q, u q) =
        u q + if q = p then (d : ℝ) * u p else 0 := by
    by_cases hqp : q = p
    · subst q
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    · rw [Finset.sum_const, P.card_commonLines p q (Ne.symm hqp)]
      simp [hqp]
  simp_rw [coeff]
  simp [Finset.sum_add_distrib, add_comm]

/-- The real line weight in equation `list:lineweights`. -/
noncomputable def lineWeight (u : Point → ℝ) (l : Line) : ℝ :=
  ((∑ p ∈ P.linePoints l, u p) - 1) / (d : ℝ)

/-- Every line weight is positive when each point load exceeds
`1 / (d + 1)`, as required in equation `list:lineweights`. -/
theorem lineWeight_pos (hd : 0 < d) (u : Point → ℝ)
    (hu : ∀ p, 1 / ((d : ℝ) + 1) < u p) (l : Line) :
    0 < P.lineWeight u l := by
  have hline : (P.linePoints l).Nonempty := by
    apply Finset.card_pos.mp
    rw [P.line_card]
    omega
  have hsum := Finset.sum_lt_sum_of_nonempty hline (fun p _ => hu p)
  have hone : (∑ _p ∈ P.linePoints l, (1 : ℝ) / ((d : ℝ) + 1)) = 1 := by
    rw [Finset.sum_const, P.line_card, nsmul_eq_mul]
    push_cast
    have hden : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hone] at hsum
  exact div_pos (sub_pos.mpr hsum) (Nat.cast_pos.mpr hd)

/-- The line weights sum to one, using point degrees and the exact
number `d² + d + 1` of lines. This is the second assertion following
equation `list:lineweights`. -/
theorem sum_lineWeight (hd : 0 < d) (u : Point → ℝ)
    (hu : ∑ p, u p = (d : ℝ) + 1) :
    ∑ l, P.lineWeight u l = 1 := by
  unfold lineWeight
  rw [← Finset.sum_div, Finset.sum_sub_distrib, P.sum_line_sums, hu]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [P.line_count]
  push_cast
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp
  ring

/-- The weights on the lines through a point recover its prescribed
load. This is the point-load identity following `list:lineweights`. -/
theorem sum_lineWeight_through (hd : 0 < d) (u : Point → ℝ)
    (hu : ∑ p, u p = (d : ℝ) + 1) (p : Point) :
    ∑ l ∈ P.linesThrough p, P.lineWeight u l = u p := by
  unfold lineWeight
  rw [← Finset.sum_div, Finset.sum_sub_distrib, P.sum_line_sums_through, hu]
  simp only [Finset.sum_const, nsmul_eq_mul, P.card_linesThrough, mul_one]
  push_cast
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp
  ring

/-- The three real-weight conclusions used before the integer rounding
step in Section 3.3. The finite-incidence hypotheses are the paper's
geometric properties, not the weighted conclusions themselves. -/
theorem lineWeight_properties (hd : 0 < d) (u : Point → ℝ)
    (hpos : ∀ p, 1 / ((d : ℝ) + 1) < u p)
    (hsum : ∑ p, u p = (d : ℝ) + 1) :
    (∀ l, 0 < P.lineWeight u l) ∧
      (∑ l, P.lineWeight u l) = 1 ∧
      ∀ p, (∑ l ∈ P.linesThrough p, P.lineWeight u l) = u p := by
  exact ⟨P.lineWeight_pos hd u hpos,
    P.sum_lineWeight hd u hsum, P.sum_lineWeight_through hd u hsum⟩

/-- Count each line allocation at every point of that line. This gives
the total-incidence calculation in equation `list:incidenceloads`. -/
theorem sum_point_loads (v : Line → ℝ) :
    (∑ p, ∑ l ∈ P.linesThrough p, v l) =
      ((d : ℝ) + 1) * ∑ l, v l := by
  classical
  calc
    (∑ p, ∑ l ∈ P.linesThrough p, v l) =
        ∑ l, ∑ p ∈ P.linePoints l, v l := by
      simp only [linesThrough, Finset.sum_filter]
      rw [Finset.sum_comm]
      simp
    _ = ∑ l, ((d : ℝ) + 1) * v l := by
      simp [Finset.sum_const, P.line_card, nsmul_eq_mul]
    _ = ((d : ℝ) + 1) * ∑ l, v l := by rw [Finset.mul_sum]

/-- Conditional error estimate in `list:incidenceloads`. Here `v` can
later be the real casts of rounded natural line counts. This theorem
does not assert that rounded counts exist. -/
theorem point_load_error (hd : 0 < d) (u : Point → ℝ)
    (hu : ∑ p, u p = (d : ℝ) + 1) (v : Line → ℝ) (N : ℝ)
    (hround : ∀ l, |v l - P.lineWeight u l * N| < 1) (p : Point) :
    |(∑ l ∈ P.linesThrough p, v l) - u p * N| ≤ (d : ℝ) + 1 := by
  have hscale : (∑ l ∈ P.linesThrough p, P.lineWeight u l * N) = u p * N := by
    rw [← Finset.sum_mul, P.sum_lineWeight_through hd u hu]
  rw [← hscale, ← Finset.sum_sub_distrib]
  calc
    |∑ l ∈ P.linesThrough p, (v l - P.lineWeight u l * N)| ≤
        ∑ l ∈ P.linesThrough p, |v l - P.lineWeight u l * N| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ P.linesThrough p, (1 : ℝ) :=
      Finset.sum_le_sum fun l _ => (hround l).le
    _ = (d : ℝ) + 1 := by simp

/-- The two real-count conclusions of `list:incidenceloads`, conditional
on a line allocation with total `N` and error below one on every line.
Constructing natural counts and actual label sets remains separate. -/
theorem rounded_incidence_properties (hd : 0 < d) (u : Point → ℝ)
    (hu : ∑ p, u p = (d : ℝ) + 1) (v : Line → ℝ) (N : ℝ)
    (htotal : ∑ l, v l = N)
    (hround : ∀ l, |v l - P.lineWeight u l * N| < 1) :
    (∀ p, |(∑ l ∈ P.linesThrough p, v l) - u p * N| ≤ (d : ℝ) + 1) ∧
      (∑ p, ∑ l ∈ P.linesThrough p, v l) = ((d : ℝ) + 1) * N := by
  refine ⟨P.point_load_error hd u hu v N hround, ?_⟩
  rw [P.sum_point_loads, htotal]

end ProjectivePlaneIncidence

end HadwigerConstant
