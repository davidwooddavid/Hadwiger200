import HadwigerConstant.IntermediateDensity.FamilySelection
import HadwigerConstant.IntermediateDensity.PartitionParameters

/-! # The actual partition has enough vertices for the source ordered blocks -/

namespace HadwigerConstant.IntermediateDensity
open Arithmetic.IntermediateDensity
open scoped Classical
noncomputable section

lemma partition_block_capacity (n t : ℕ) (ht : Real.exp 11 ≤ (t : ℝ))
    (hn : 27*(t : ℝ) ≤ n) :
    blockCount t*rowB (rowOf n t) ≤ partitionSize n ∧
      (108/5 : ℝ)*Real.exp 11 ≤ partitionSize n := by
  have hNlow : (4/5 : ℝ)*n ≤ partitionSize n := Nat.le_ceil _
  have hq := (branch_count_bounds t ht).1
  have hcapacity := row_branch_capacity (rowOf n t) n t (partitionSize n) (blockCount t)
    (Nat.cast_nonneg _) hn hNlow (rowOf_range n t) hq
  have hNat : rowB (rowOf n t)*blockCount t ≤ partitionSize n := by exact_mod_cast hcapacity
  refine ⟨by simpa only [Nat.mul_comm] using hNat, ?_⟩
  have hscale := mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 108/5)
  linarith

end
end HadwigerConstant.IntermediateDensity
