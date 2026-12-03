import HadwigerConstant.Nguyen.FamilyReduction
import HadwigerConstant.Nguyen.Weights

/-!
# Corrected exact residual-weight budgets

The excess is the nonnegative clamp, so these lemmas never assume the
false signed-excess nonnegativity in the primary source. The exact
remaining-part count and every later bound are retained.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {F : V → Finset ℕ} {P : Finset V} {k : ℕ}

namespace ReducedPiece

def t (R : ReducedPiece F P k) : ℕ := forbiddenWeight F P / k - R.q
def residual (R : ReducedPiece F P k) : Finset V := P \ R.removed
def x (R : ReducedPiece F P k) : ℕ := excess k R.t (forbiddenWeight F R.residual)

theorem q_add_t (R : ReducedPiece F P k) : R.q + R.t = forbiddenWeight F P / k := by
  dsimp [t]
  have h := R.q_le
  omega

theorem weight_split (R : ReducedPiece F P k) :
    forbiddenWeight F R.removed + forbiddenWeight F R.residual = forbiddenWeight F P := by
  have h := Finset.sum_sdiff (f := fun v => (F v).card) R.removed_subset
  change forbiddenWeight F R.residual + forbiddenWeight F R.removed = forbiddenWeight F P at h
  omega

theorem residual_count (R : ReducedPiece F P k) : R.n = R.t + 1 := R.count

theorem x_lt (R : ReducedPiece F P k) (hk : 1 ≤ k) : R.x < k := by
  apply excess_lt_k hk R.weight_bound
  rw [R.weight_split, R.q_add_t]
  simpa only [Nat.mul_comm] using
    (Nat.lt_mul_div_succ (forbiddenWeight F P) (show 0 < k by omega))

theorem residual_weight_le (R : ReducedPiece F P k) :
    forbiddenWeight F R.residual ≤ R.t * k + R.x :=
  residual_le_base_add_excess k R.t (forbiddenWeight F R.residual)

theorem floor_excess_le (R : ReducedPiece F P k) :
    (forbiddenWeight F P / k) * k + R.x ≤ forbiddenWeight F P := by
  have h := floor_add_excess_le_total R.weight_bound
    (show (R.q + R.t) * k ≤ forbiddenWeight F R.removed + forbiddenWeight F R.residual by
      rw [R.q_add_t, R.weight_split]
      exact Nat.div_mul_le_self _ _)
  rw [R.q_add_t, R.weight_split] at h
  exact h

theorem sum_part_weight (R : ReducedPiece F P k) :
    (∑ i, forbiddenWeight F (R.part i)) = forbiddenWeight F R.residual := by
  change (∑ i, forbiddenWeight F (R.part i)) = forbiddenWeight F (P \ R.removed)
  rw [forbiddenWeight, ← R.cover]
  exact (Finset.sum_biUnion (fun i _ j _ hij => R.disjoint hij)).symm

theorem part_subset_residual (R : ReducedPiece F P k) (i : Fin R.n) : R.part i ⊆ R.residual := by
  intro x hx
  rw [residual, ← R.cover]
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩

end ReducedPiece

end
end HadwigerConstant.Nguyen
