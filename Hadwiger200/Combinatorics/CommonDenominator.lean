import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Common denominators for finitely many fractional colourings

Paper `sg:localisation` chooses one arbitrarily large positive integer that
clears all weights of all restricted leaves. These elementary arithmetic
lemmas apply to any finite indexed family, including a dependent sum over
leaves and independent sets. No rational-approximation step is used.
-/

namespace HadwigerConstant.Combinatorics

open scoped BigOperators Classical

universe u

variable {ι : Type u} [Fintype ι]

/-- A common denominator for all finitely many weights in `sg:localisation`. -/
def commonDenominator (q : ι → ℚ) : ℕ := ∏ i, (q i).den

/-- The common denominator used in `sg:localisation` is positive, including an empty family. -/
theorem commonDenominator_pos (q : ι → ℚ) : 0 < commonDenominator q :=
  Finset.prod_pos (fun i _ => (q i).den_pos)

/-- Every individual denominator divides the one common denominator in `sg:localisation`. -/
theorem den_dvd_commonDenominator (q : ι → ℚ) (i : ι) :
    (q i).den ∣ commonDenominator q := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- Clearing the denominator of a nonnegative rational gives a natural multiplicity,
as required by the palettes in paper `sg:localisation`. -/
theorem exists_nat_eq_mul_rat (q : ℚ) (hq : 0 ≤ q) (m : ℕ) (hm : q.den ∣ m) :
    ∃ a : ℕ, (a : ℚ) = (m : ℚ) * q := by
  obtain ⟨k, rfl⟩ := hm
  have hnum : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  refine ⟨q.num.toNat * k, ?_⟩
  rw [Nat.cast_mul, hnum, Nat.cast_mul]
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have heq : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden).mp q.num_div_den
  rw [heq]
  ring

/-- Every multiple of the common denominator clears every nonnegative weight
in the finite family used in `sg:localisation`. -/
theorem commonDenominator_clears (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i)
    (m : ℕ) (hm : commonDenominator q ∣ m) :
    ∀ i, ∃ a : ℕ, (a : ℚ) = (m : ℚ) * q i := by
  intro i
  exact exists_nat_eq_mul_rat (q i) (hq i) m ((den_dvd_commonDenominator q i).trans hm)

/-- The one common denominator in `sg:localisation` has arbitrarily large positive
multiples, and every such selected multiple clears the whole finite family. -/
theorem exists_large_common_multiple (q : ι → ℚ) (hq : ∀ i, 0 ≤ q i) (M : ℕ) :
    ∃ m : ℕ, 0 < m ∧ M ≤ m ∧ commonDenominator q ∣ m ∧
      ∀ i, ∃ a : ℕ, (a : ℚ) = (m : ℚ) * q i := by
  let m := commonDenominator q * (M + 1)
  have hpos : 0 < commonDenominator q := commonDenominator_pos q
  have hm : commonDenominator q ∣ m := dvd_mul_right _ _
  refine ⟨m, Nat.mul_pos hpos (Nat.succ_pos M), ?_, hm,
    commonDenominator_clears q hq m hm⟩
  dsimp [m]
  nlinarith

end HadwigerConstant.Combinatorics
