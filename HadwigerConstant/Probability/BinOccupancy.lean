import HadwigerConstant.Probability.UniformChoice
import HadwigerConstant.Probability.BernoulliProduct
import HadwigerConstant.Probability.EventComplement
import HadwigerConstant.Probability.FiniteIndexAzuma

/-!
# Actual independent assignment of colours to bins

For a fixed finite list, this module counts the bins in a batch that receive
at least one list colour. It proves the exact occupancy mean and the coordinate
sensitivity used in the final proof of paper `sg:small`.
-/

namespace HadwigerConstant.Probability

open scoped BigOperators Classical
noncomputable section
universe u v
variable {C : Type u} {B : Type v} [Fintype C] [Fintype B]
variable [DecidableEq C] [DecidableEq B]

/-- The original colour images are mutually independent and uniform. -/
def binAssignmentLaw (hB : 0 < Fintype.card B) : PMF (C → B) :=
  productPMF (fun _ => finiteUniform B hB)

/-- The number of bins in the specified batch that receive a list colour. -/
def occupiedBinCount (L : Finset C) (batch : Finset B) (f : C → B) : ℝ :=
  ((L.image f ∩ batch).card : ℝ)

omit [Fintype C] [Fintype B] [DecidableEq C] in
/-- The literal count is the sum of the hit-bin indicators. -/
theorem occupiedBinCount_eq_sum (L : Finset C) (batch : Finset B) (f : C → B) :
    occupiedBinCount L batch f = ∑ b ∈ batch, if b ∈ L.image f then (1 : ℝ) else 0 := by
  rw [occupiedBinCount]
  simpa only [Finset.filter_mem_eq_inter, Finset.inter_comm] using
    (Finset.sum_boole (R := ℝ) (fun b => b ∈ L.image f) batch).symm

omit [Fintype C] [Fintype B] in
/-- Removing one colour leaves a common core of the occupied bins. -/
theorem occupiedBinCount_erase_bounds (L : Finset C) (batch : Finset B) (i : C) (f : C → B) :
    occupiedBinCount (L.erase i) batch f ≤ occupiedBinCount L batch f ∧
      occupiedBinCount L batch f ≤ occupiedBinCount (L.erase i) batch f + 1 := by
  have hsub : (L.erase i).image f ∩ batch ⊆ L.image f ∩ batch := by
    intro b hb
    obtain ⟨hbi, hbb⟩ := Finset.mem_inter.mp hb
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hbi
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨c, (Finset.mem_erase.mp hc).2, hcb⟩, hbb⟩
  have hupper : L.image f ∩ batch ⊆ insert (f i) ((L.erase i).image f ∩ batch) := by
    intro b hb
    obtain ⟨hbL, hbB⟩ := Finset.mem_inter.mp hb
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hbL
    by_cases hci : c = i
    · subst c
      exact Finset.mem_insert.mpr (Or.inl hcb.symm)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hci, hc⟩, hcb⟩, hbB⟩))
  constructor
  · change ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ)
    exact_mod_cast Finset.card_le_card hsub
  · have h := (Finset.card_le_card hupper).trans (Finset.card_insert_le _ _)
    change ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) + 1
    exact_mod_cast h

omit [Fintype C] [Fintype B] in
/-- Changing one colour image changes the number of occupied batch bins by
at most one. Colours outside the list have zero sensitivity. -/
theorem occupiedBinCount_boundedDifferences (L : Finset C) (batch : Finset B) :
    BoundedDifferences (occupiedBinCount L batch) (fun c => if c ∈ L then 1 else 0) := by
  intro i f g hag
  by_cases hi : i ∈ L
  · have herase : (L.erase i).image f = (L.erase i).image g := by
      apply Finset.image_congr
      intro c hc
      exact hag c (Finset.mem_erase.mp hc).1
    have hcore : occupiedBinCount (L.erase i) batch f =
        occupiedBinCount (L.erase i) batch g := by rw [occupiedBinCount, occupiedBinCount, herase]
    have hf := occupiedBinCount_erase_bounds L batch i f
    have hg := occupiedBinCount_erase_bounds L batch i g
    change _ ≤ if i ∈ L then 1 else 0
    rw [if_pos hi]
    apply abs_le.mpr
    constructor <;> linarith
  · have heq : L.image f = L.image g := by
      apply Finset.image_congr
      intro c hc
      exact hag c (fun h => hi (h ▸ hc))
    simp only [occupiedBinCount, heq, sub_self, abs_zero, if_neg hi, le_refl]

omit [DecidableEq B] in
/-- Exact probability that one uniformly chosen bin equals a fixed bin. -/
theorem finiteUniform_bin_probability (hB : 0 < Fintype.card B) (b : B) :
    ((finiteUniform B hB).toOuterMeasure {b}).toReal = 1 / (Fintype.card B : ℝ) := by
  rw [PMF.toOuterMeasure_apply_singleton, finiteUniform_apply]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- The exact probability that none of the list colours is mapped to a given
bin, with independence across the original colours. -/
theorem binAssignment_avoid_probability (hB : 0 < Fintype.card B) (L : Finset C) (b : B) :
    ((binAssignmentLaw (C := C) hB).toOuterMeasure {f | b ∉ L.image f}).toReal =
      (1 - 1 / (Fintype.card B : ℝ)) ^ L.card := by
  rw [← expect_indicator]
  have hfun : (fun f : C → B => if f ∈ {f | b ∉ L.image f} then (1 : ℝ) else 0) =
      (fun f => ∏ c : C, if c ∈ L then (if f c = b then 0 else 1) else 1) := by
    funext f
    rw [Finset.prod_ite_mem_eq]
    by_cases hb : b ∈ L.image f
    · obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hb
      have hzero : ∏ x ∈ L, (if f x = b then (0 : ℝ) else 1) = 0 := by
        apply Finset.prod_eq_zero hc
        simp only [hcb, if_true]
      simp only [Set.mem_setOf_eq, hb, not_true_eq_false, if_false, hzero]
    · have hone : ∀ c ∈ L, (if f c = b then (0 : ℝ) else 1) = 1 := by
        intro c hc
        rw [if_neg (fun h => hb (Finset.mem_image.mpr ⟨c, hc, h⟩))]
      simp only [Set.mem_setOf_eq, hb, not_false_eq_true, if_true]
      exact (Finset.prod_eq_one hone).symm
  trans expect (binAssignmentLaw (C := C) hB)
    (fun f => ∏ c : C, if c ∈ L then (if f c = b then (0 : ℝ) else 1) else 1)
  · convert congrArg (expect (binAssignmentLaw (C := C) hB)) hfun using 1
    congr!
  unfold binAssignmentLaw
  trans ∏ c : C, expect (finiteUniform B hB)
    (fun a => if c ∈ L then (if a = b then (0 : ℝ) else 1) else 1)
  · exact expect_productPMF_prod (fun _ : C => finiteUniform B hB)
      (fun c a => if c ∈ L then (if a = b then (0 : ℝ) else 1) else 1)
  have hcoord (c : C) : expect (finiteUniform B hB)
      (fun a => if c ∈ L then (if a = b then (0 : ℝ) else 1) else 1) =
      if c ∈ L then 1 - 1 / (Fintype.card B : ℝ) else 1 := by
    by_cases hc : c ∈ L
    · simp only [if_pos hc]
      calc
        _ = expect (finiteUniform B hB) (fun a => 1 - if a = b then (1 : ℝ) else 0) := by
          congr 1
          funext a
          by_cases ha : a = b <;> simp [ha]
        _ = _ := by
          rw [expect_sub, expect_const]
          have hb := expect_indicator (finiteUniform B hB) ({b} : Set B)
          simp only [Set.mem_singleton_iff] at hb
          rw [hb, finiteUniform_bin_probability]
    · simp only [if_neg hc, expect_const]
  simp_rw [hcoord]
  rw [Finset.prod_ite_mem_eq]
  exact Finset.prod_const _

/-- The exact mean number of occupied bins in a fixed batch. -/
theorem expect_occupiedBinCount (hB : 0 < Fintype.card B) (L : Finset C) (batch : Finset B) :
    expect (binAssignmentLaw (C := C) hB) (occupiedBinCount L batch) =
      (batch.card : ℝ) * (1 - (1 - 1 / (Fintype.card B : ℝ)) ^ L.card) := by
  have hfun : occupiedBinCount L batch =
      (fun f => ∑ b ∈ batch, if b ∈ L.image f then (1 : ℝ) else 0) := by
    funext f
    exact occupiedBinCount_eq_sum L batch f
  rw [hfun, expect_finset_sum]
  have hbin (b : B) : expect (binAssignmentLaw (C := C) hB)
      (fun f => if b ∈ L.image f then (1 : ℝ) else 0) =
      1 - (1 - 1 / (Fintype.card B : ℝ)) ^ L.card := by
    have he := expect_indicator (binAssignmentLaw (C := C) hB) {f | b ∈ L.image f}
    have he' : expect (binAssignmentLaw (C := C) hB)
        (fun f => if b ∈ L.image f then (1 : ℝ) else 0) =
        ((binAssignmentLaw (C := C) hB).toOuterMeasure {f | b ∈ L.image f}).toReal := by
      convert he using 1
      congr!
    rw [he']
    have h := event_complement_probability (binAssignmentLaw (C := C) hB) {f | b ∈ L.image f}
    have ha := binAssignment_avoid_probability (C := C) hB L b
    change _ = 1 - _
    have heq : ({f : C → B | b ∈ L.image f} : Set (C → B))ᶜ =
        {f | b ∉ L.image f} := rfl
    rw [heq, ha] at h
    linarith
  simp_rw [hbin]
  simp only [Finset.sum_const, nsmul_eq_mul]

end
end HadwigerConstant.Probability
