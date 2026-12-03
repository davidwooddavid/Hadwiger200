import HadwigerConstant.Extraction.Separator
import HadwigerConstant.Extraction.Cost

/-!
# Choosing the light side of an extraction separator

This records the additive cost split and the choice of the side that is
coloured second in the nonconnected case of paper Lemma7.1.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V]
  {G : SimpleGraph V} {U : Finset V}

namespace VertexSplit

/-- Membership in the three disjoint parts of the split. -/
theorem mem_iff (S : VertexSplit G U) (x : V) :
    x ∈ U ↔ x ∈ S.left ∨ x ∈ S.right ∨ x ∈ S.cut := by
  have h := congrArg (fun T : Finset V => x ∈ T) S.cover
  simpa only [Finset.mem_union, or_assoc] using Iff.of_eq h.symm

theorem left_subset (S : VertexSplit G U) : S.left ⊆ U :=
  fun x hx => (S.mem_iff x).mpr (Or.inl hx)

theorem right_subset (S : VertexSplit G U) : S.right ⊆ U :=
  fun x hx => (S.mem_iff x).mpr (Or.inr (Or.inl hx))

theorem cut_subset (S : VertexSplit G U) : S.cut ⊆ U :=
  fun x hx => (S.mem_iff x).mpr (Or.inr (Or.inr hx))

/-- The two sides can be interchanged without changing the separator. -/
def swap (S : VertexSplit G U) : VertexSplit G U where
  left := S.right
  right := S.left
  cut := S.cut
  cover := by simpa [Finset.union_comm] using S.cover
  disjoint_lr := S.disjoint_lr.symm
  disjoint_lc := S.disjoint_rc
  disjoint_rc := S.disjoint_lc
  left_nonempty := S.right_nonempty
  right_nonempty := S.left_nonempty
  no_cross := fun x hx y hy hxy => S.no_cross y hy x hx hxy.symm

/-- The first induced side and the second open side partition U. -/
theorem first_union_right (S : VertexSplit G U) : (S.left ∪ S.cut) ∪ S.right = U := by
  calc
    _ = (S.left ∪ S.right) ∪ S.cut := by ac_rfl
    _ = U := S.cover

theorem first_disjoint_right (S : VertexSplit G U) :
    Disjoint (S.left ∪ S.cut) S.right :=
  Finset.disjoint_union_left.mpr ⟨S.disjoint_lr, S.disjoint_rc.symm⟩

/-- The cost splits exactly over the two open sides and separator. -/
theorem cost_sum (S : VertexSplit G U) (k : ℕ) (A : Finset V) (B : V → Finset Color) :
    cost k A B S.left + cost k A B S.right + cost k A B S.cut = cost k A B U := by
  calc
    _ = cost k A B ((S.left ∪ S.right) ∪ S.cut) := by
      rw [cost_union k A B (Finset.disjoint_union_left.mpr
        ⟨S.disjoint_lc, S.disjoint_rc⟩), cost_union k A B S.disjoint_lr]
    _ = _ := congrArg (cost k A B) S.cover

/-- One open side has cost at most k squared, as in paper7.1. -/
theorem choose_light_right (S : VertexSplit G U) (k : ℕ) (A : Finset V)
    (B : V → Finset Color) (hbudget : cost k A B U ≤ 2 * k ^ 2) :
    ∃ T : VertexSplit G U, T.cut = S.cut ∧ cost k A B T.right ≤ k ^ 2 := by
  by_cases h : cost k A B S.right ≤ k ^ 2
  · exact ⟨S, rfl, h⟩
  · refine ⟨S.swap, rfl, ?_⟩
    change cost k A B S.left ≤ k ^ 2
    have hs := S.cost_sum k A B
    omega

end VertexSplit
end HadwigerConstant.Extraction
