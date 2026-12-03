import HadwigerConstant.Nguyen.ResidualWeights

/-! # Actual minimum-weight residual parts in Nguyen Claim4.9 -/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u
variable {V : Type u} [DecidableEq V] {F : V → Finset ℕ} {P : Finset V} {k : ℕ}

namespace ReducedPiece

structure MinimumPart (R : ReducedPiece F P k) where
  index : Fin R.n
  minimal : ∀ j, forbiddenWeight F (R.part index) ≤ forbiddenWeight F (R.part j)

theorem exists_minimum_part (R : ReducedPiece F P k) : Nonempty R.MinimumPart := by
  have hn : 0 < R.n := by rw [R.residual_count]; omega
  have hnonempty : (Finset.univ : Finset (Fin R.n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image
    (fun j => forbiddenWeight F (R.part j)) hnonempty
  exact ⟨⟨i, fun j => hmin j (Finset.mem_univ _)⟩⟩

def minimum (R : ReducedPiece F P k) : R.MinimumPart := Classical.choice R.exists_minimum_part
abbrev Y (R : ReducedPiece F P k) : Finset V := R.part R.minimum.index
abbrev y (R : ReducedPiece F P k) : ℕ := forbiddenWeight F R.Y

theorem Y_subset_residual (R : ReducedPiece F P k) : R.Y ⊆ R.residual :=
  R.part_subset_residual R.minimum.index

theorem y_lt (R : ReducedPiece F P k) : R.y < k := R.fit R.minimum.index

/-- The selected part really has at most the average residual weight. -/
theorem minimum_weight_bound (R : ReducedPiece F P k) :
    (R.t + 1) * R.y ≤ R.t * k + R.x := by
  have h := Finset.sum_le_sum (fun (j : Fin R.n) (_ : j ∈ Finset.univ) => R.minimum.minimal j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [R.sum_part_weight] at h
  have hcount : (R.t + 1) * R.y = R.n * R.y :=
    congrArg (fun n => n * R.y) R.residual_count.symm
  exact hcount.le.trans (h.trans R.residual_weight_le)

/-- A zero-t class has exactly one residual part, so the selected part
is its whole residual class, including when that class is empty. -/
theorem Y_eq_residual_of_t_zero (R : ReducedPiece F P k) (ht : R.t = 0) :
    R.Y = R.residual := by
  have hn : R.n = 1 := by simpa only [ht, zero_add] using R.residual_count
  apply Finset.Subset.antisymm R.Y_subset_residual
  intro v hv
  change v ∈ P \ R.removed at hv
  rw [← R.cover] at hv
  obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
  have heq : j = R.minimum.index := by
    apply Fin.ext
    have hj := j.isLt
    have hi := R.minimum.index.isLt
    omega
  change v ∈ R.part R.minimum.index
  simpa only [heq] using hvj

theorem y_eq_x_of_t_zero (R : ReducedPiece F P k) (ht : R.t = 0) : R.y = R.x := by
  change forbiddenWeight F R.Y = excess k R.t (forbiddenWeight F R.residual)
  rw [ht, excess_zero, R.Y_eq_residual_of_t_zero ht]

/-- All other parts cover exactly the residual vertices outside the
chosen minimum part. -/
theorem nonminimum_cover (R : ReducedPiece F P k) :
    (Finset.univ.erase R.minimum.index).biUnion R.part = R.residual \ R.Y := by
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hji, _⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_sdiff.mpr ⟨R.part_subset_residual j hvj,
      fun hvi => Finset.disjoint_left.mp (R.disjoint hji) hvj hvi⟩
  · intro hv
    obtain ⟨hvX, hvY⟩ := Finset.mem_sdiff.mp hv
    change v ∈ P \ R.removed at hvX
    rw [← R.cover] at hvX
    obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvX
    have hji : j ≠ R.minimum.index := by intro h; subst j; exact hvY hvj
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hvj⟩

theorem nonminimum_count (R : ReducedPiece F P k) :
    (Finset.univ.erase R.minimum.index).card = R.t := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    R.residual_count]
  omega

end ReducedPiece

end
end HadwigerConstant.Nguyen
