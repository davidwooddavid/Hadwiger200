import HadwigerConstant.Nguyen.FitSequenceFloors
import HadwigerConstant.Nguyen.FitSequenceRank

/-!
# The exact critical landmarks of Nguyen's Claim4.7

Enumerating all non-jump positions gives a_r=q_r+r and an exact count
of the residual carry part and unchanged tail. All indices below are
zero-based. The positive lower endpoint is q_r*k, including the factor
k omitted in one displayed line of the source.
-/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen.CriticalFitSequence
open scoped BigOperators Classical
universe u
variable {V : Type u} [DecidableEq V] {P : Finset V} {weight : V → ℕ} {k : ℕ}
variable (Q : CriticalFitSequence P weight k)

noncomputable def nonJumpPositions : Finset ℕ := (Finset.range Q.n).filter Q.IsNonJump

noncomputable def landmarkCount : ℕ := Q.nonJumpPositions.card

theorem zero_mem_nonJumpPositions : 0 ∈ Q.nonJumpPositions := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Q.positive, Q.first_nonJump⟩

theorem landmarkCount_pos : 0 < Q.landmarkCount :=
  Finset.card_pos.mpr ⟨0, Q.zero_mem_nonJumpPositions⟩

/-- The actual original part at a critical landmark. -/
noncomputable def landmark (r : Fin Q.landmarkCount) : Fin Q.n :=
  ⟨Q.nonJumpPositions.orderEmbOfFin rfl r,
    Finset.mem_range.mp (Finset.mem_filter.mp (Q.nonJumpPositions.orderEmbOfFin_mem rfl r)).1⟩

/-- Nguyen's q_r, the exact prefix floor before landmark a_r. -/
noncomputable def landmarkQ (r : Fin Q.landmarkCount) : ℕ :=
  Q.prefixWeight (Q.landmark r).val / k

theorem landmark_nonJump (r : Fin Q.landmarkCount) : Q.IsNonJump (Q.landmark r).val :=
  (Finset.mem_filter.mp (Q.nonJumpPositions.orderEmbOfFin_mem rfl r)).2

theorem landmark_strictMono : StrictMono Q.landmark := by
  intro r t hrt
  exact (Q.nonJumpPositions.orderEmbOfFin rfl).strictMono hrt

/-- The increasing enumeration has exactly r earlier non-jumps. -/
theorem landmark_count_before (r : Fin Q.landmarkCount) :
    Q.nonJumpCount (Q.landmark r).val = r.val := by
  have hsets : (Finset.range (Q.landmark r).val).filter Q.IsNonJump =
      Q.nonJumpPositions.filter (fun x => x < (Q.landmark r).val) := by
    ext x
    simp only [nonJumpPositions, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hxa, hn⟩
      exact ⟨⟨lt_trans hxa (Q.landmark r).isLt, hn⟩, hxa⟩
    · rintro ⟨⟨_, hn⟩, hxa⟩
      exact ⟨hxa, hn⟩
  change ((Finset.range (Q.landmark r).val).filter Q.IsNonJump).card = r.val
  rw [hsets]
  exact card_before_orderEmb Q.nonJumpPositions r

/-- The paper's zero-based landmark identity a_r=q_r+r. -/
theorem landmark_index_eq (hk : 1 ≤ k) (r : Fin Q.landmarkCount) :
    (Q.landmark r).val = Q.landmarkQ r + r.val := by
  have h := Q.floor_add_nonJumpCount hk (Q.landmark r).val (Nat.le_of_lt (Q.landmark r).isLt)
  rw [Q.landmark_count_before] at h
  exact h.symm

@[simp] theorem landmark_first :
    (Q.landmark ⟨0, Q.landmarkCount_pos⟩).val = 0 := by
  change Q.nonJumpPositions.orderEmbOfFin rfl ⟨0, Q.landmarkCount_pos⟩ = 0
  rw [Finset.orderEmbOfFin_zero rfl Q.landmarkCount_pos]
  exact Nat.le_zero.mp (Finset.min'_le _ 0 Q.zero_mem_nonJumpPositions)

@[simp] theorem landmarkQ_first : Q.landmarkQ ⟨0, Q.landmarkCount_pos⟩ = 0 := by
  simp [landmarkQ]

theorem landmarkQ_strictMono (hk : 1 ≤ k) : StrictMono Q.landmarkQ := by
  intro r t hrt
  exact Q.nonJump_floor_strict hk _ _ (Q.landmark_strictMono hrt) (Q.landmark_nonJump t)

theorem landmark_floor_lower (r : Fin Q.landmarkCount) :
    Q.landmarkQ r * k ≤ Q.prefixWeight (Q.landmark r).val :=
  Nat.div_mul_le_self _ _

theorem landmark_floor_upper (hk : 1 ≤ k) (r : Fin Q.landmarkCount) :
    Q.prefixWeight ((Q.landmark r).val + 1) < (Q.landmarkQ r + 1) * k := by
  have h := Nat.lt_mul_div_succ (Q.prefixWeight ((Q.landmark r).val + 1)) (show 0 < k from hk)
  have heq := Q.landmark_nonJump r
  change Q.prefixWeight ((Q.landmark r).val + 1) / k = Q.landmarkQ r at heq
  rw [heq] at h
  simpa only [Nat.mul_comm] using h

theorem landmarkQ_le_total (r : Fin Q.landmarkCount) :
    Q.landmarkQ r ≤ partWeight weight P / k := by
  have h : Q.prefixWeight (Q.landmark r).val / k ≤ Q.prefixWeight Q.n / k :=
    Nat.div_le_div_right (Q.prefixWeight_mono (Nat.le_of_lt (Q.landmark r).isLt))
  simpa only [landmarkQ, Q.prefixWeight_full] using h

/-- The last landmark leaves exactly p-q parts after its carry part. -/
theorem landmark_tail_count (hk : 1 ≤ k) :
    let last : Fin Q.landmarkCount :=
      ⟨Q.landmarkCount - 1, Nat.sub_lt Q.landmarkCount_pos (by omega)⟩
    Q.n - ((Q.landmark last).val + 1) = partWeight weight P / k - Q.landmarkQ last := by
  intro last
  have hfull := Q.floor_add_nonJumpCount hk Q.n (Nat.le_refl _)
  rw [Q.prefixWeight_full] at hfull
  have hcount : Q.nonJumpCount Q.n = Q.landmarkCount := rfl
  rw [hcount] at hfull
  have hlast := Q.landmark_index_eq hk last
  have hlastval : last.val = Q.landmarkCount - 1 := rfl
  have hle := Q.landmarkQ_le_total last
  have hpos := Q.landmarkCount_pos
  omega

end HadwigerConstant.Nguyen.CriticalFitSequence
