import HadwigerConstant.Combinatorics.ProjectiveWeights

/-!
# Floor-and-remainder rounding

This file implements the integer-rounding construction between equations
`list:lineweights` and `list:incidenceloads` in Section 3.3 of the paper.
It starts with natural floors and adds one on a set of nonintegral
coordinates whose size is the exact remainder.
-/

set_option autoImplicit false

namespace HadwigerConstant
namespace IntegerRounding

/-- The floor-and-remainder construction in Section 3.3, retaining the
correction set as a witness. Only nonintegral coordinates are increased.
The hypotheses allow `N = 0`, which is also covered by the construction. -/
theorem exists_floor_remainder_counts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (N : ℕ) :
    ∃ (R : Finset ι) (n : ι → ℕ),
      R ⊆ Finset.univ.filter (fun i => (⌊w i * (N : ℝ)⌋₊ : ℝ) ≠ w i * N) ∧
      R.card = N - ∑ i, ⌊w i * (N : ℝ)⌋₊ ∧
      (∀ i, n i = ⌊w i * (N : ℝ)⌋₊ + if i ∈ R then 1 else 0) ∧
      (∑ i, n i) = N ∧
      ∀ i, |(n i : ℝ) - w i * N| < 1 := by
  classical
  let x : ι → ℝ := fun i => w i * N
  let f : ι → ℕ := fun i => ⌊x i⌋₊
  have hx (i : ι) : 0 ≤ x i := mul_nonneg (hw i) (Nat.cast_nonneg N)
  have hsumx : ∑ i, x i = (N : ℝ) := by
    dsimp [x]
    rw [← Finset.sum_mul, hsum, one_mul]
  have hfloor (i : ι) : (f i : ℝ) ≤ x i := Nat.floor_le (hx i)
  have hfloor_sum : (∑ i, f i) ≤ N := by
    have h : (∑ i, (f i : ℝ)) ≤ (N : ℝ) := by
      rw [← hsumx]
      exact Finset.sum_le_sum fun i _ => hfloor i
    exact_mod_cast h
  let r : ℕ := N - ∑ i, f i
  have hr_add : r + ∑ i, f i = N := Nat.sub_add_cancel hfloor_sum
  have hr_fraction : (r : ℝ) = ∑ i, (x i - (f i : ℝ)) := by
    dsimp [r]
    rw [Nat.cast_sub hfloor_sum, Nat.cast_sum, ← hsumx,
      Finset.sum_sub_distrib]
  let S : Finset ι := Finset.univ.filter fun i => (f i : ℝ) ≠ x i
  have hr_nonintegral : (r : ℝ) = ∑ i ∈ S, (x i - (f i : ℝ)) := by
    rw [hr_fraction]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have heq : (f i : ℝ) = x i := by simpa [S] using hi
    rw [heq, sub_self]
  have hr_card_real : (r : ℝ) ≤ (S.card : ℝ) := by
    calc
      (r : ℝ) = ∑ i ∈ S, (x i - (f i : ℝ)) := hr_nonintegral
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Nat.self_sub_floor_lt_one (x i)).le
      _ = (S.card : ℝ) := by simp
  have hr_card : r ≤ S.card := by exact_mod_cast hr_card_real
  obtain ⟨R, hRS, hRcard⟩ := Finset.exists_subset_card_eq hr_card
  let n : ι → ℕ := fun i => f i + if i ∈ R then 1 else 0
  refine ⟨R, n, hRS, hRcard, (fun _ => rfl), ?_, ?_⟩
  · have hindicator : (∑ i, if i ∈ R then (1 : ℕ) else 0) = R.card := by
      simp
    dsimp [n]
    rw [Finset.sum_add_distrib, hindicator, hRcard]
    omega
  · intro i
    change |((f i + if i ∈ R then 1 else 0 : ℕ) : ℝ) - x i| < 1
    have hupper : x i < (f i : ℝ) + 1 := Nat.lt_floor_add_one (x i)
    by_cases hi : i ∈ R
    · have hne : (f i : ℝ) ≠ x i := (Finset.mem_filter.mp (hRS hi)).2
      have hstrict : (f i : ℝ) < x i := lt_of_le_of_ne (hfloor i) hne
      simp only [if_pos hi, Nat.cast_add, Nat.cast_one]
      apply abs_lt.mpr
      constructor <;> linarith
    · simp only [if_neg hi, add_zero]
      apply abs_lt.mpr
      constructor <;> linarith [hfloor i]

/-- The natural-count conclusion used immediately before
`list:incidenceloads`. The proof uses the paper's explicit correction set. -/
theorem exists_counts {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (N : ℕ) :
    ∃ n : ι → ℕ, (∑ i, n i) = N ∧ ∀ i, |(n i : ℝ) - w i * N| < 1 := by
  classical
  obtain ⟨_, n, _, _, _, htotal, herror⟩ :=
    exists_floor_remainder_counts w hw hsum N
  exact ⟨n, htotal, herror⟩

end IntegerRounding

namespace ProjectivePlaneIncidence

/-- Apply the paper's proved integer rounding to `list:lineweights`, then
use the checked point-load calculation in `list:incidenceloads`.
This produces natural line counts. Constructing the actual label sets
with these counts remains a separate finite-allocation step. -/
theorem exists_rounded_line_counts {Point Line : Type*}
    [Fintype Point] [Fintype Line] [DecidableEq Point] [DecidableEq Line]
    {d : ℕ} (P : ProjectivePlaneIncidence Point Line d)
    (hd : 0 < d) (u : Point → ℝ)
    (hpos : ∀ p, 1 / ((d : ℝ) + 1) < u p)
    (hsum : ∑ p, u p = (d : ℝ) + 1) (N : ℕ) :
    ∃ n : Line → ℕ,
      (∑ l, n l) = N ∧
      (∀ l, |(n l : ℝ) - P.lineWeight u l * N| < 1) ∧
      (∀ p, |(∑ l ∈ P.linesThrough p, (n l : ℝ)) - u p * N| ≤ (d : ℝ) + 1) ∧
      (∑ p, ∑ l ∈ P.linesThrough p, (n l : ℝ)) = ((d : ℝ) + 1) * N := by
  obtain ⟨n, htotal, herror⟩ := IntegerRounding.exists_counts
    (P.lineWeight u) (fun l => (P.lineWeight_pos hd u hpos l).le)
    (P.sum_lineWeight hd u hsum) N
  have htotal_real : (∑ l, (n l : ℝ)) = (N : ℝ) := by exact_mod_cast htotal
  obtain ⟨hpoint, hincidence⟩ :=
    P.rounded_incidence_properties hd u hsum (fun l => (n l : ℝ)) N
      htotal_real herror
  exact ⟨n, htotal, herror, hpoint, hincidence⟩

end ProjectivePlaneIncidence
end HadwigerConstant
