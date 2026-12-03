import HadwigerConstant.Probability.SwapMarkedRange
import HadwigerConstant.Probability.SharpHoeffding

/-! # The width-one conditional range of a sampled prefix -/
set_option autoImplicit false
namespace HadwigerConstant.Probability.Hypergeometric
open scoped BigOperators Classical
noncomputable section

/-- Before the head swap, the sampled positions contain0 and the actual
selected tail values. This identity retains every sampled vertex. -/
lemma selected_succ (N m : ℕ) (p : Fin (N+1)) (σ : Equiv.Perm (Fin N)) :
    selected (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) =
      (insert 0 ((selected m σ).image Fin.succ)).image (Equiv.swap 0 p) := by
  simp only [selected, prefix_succ, Finset.image_insert, Finset.image_image,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_apply_left]
  congr 1
  apply Finset.image_congr
  intro x _
  exact Equiv.Perm.decomposeFin_symm_apply_succ σ p x

/-- For a fixed actual tail permutation, the complete head range has
width one. The common lower endpoint is independent of the head choice. -/
lemma head_count_range (N m : ℕ) (A : Finset (Fin (N+1))) (σ : Equiv.Perm (Fin N)) :
    ∃ b : ℕ, ∀ p : Fin (N+1), b ≤ count A (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) ∧
      count A (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) ≤ b+1 := by
  let C := insert 0 ((selected m σ).image Fin.succ)
  refine ⟨(A ∩ C.erase 0).card, fun p => ?_⟩
  rw [count_eq_card, selected_succ]
  exact swap_marked_range A C 0 p (Finset.mem_insert_self _ _)

lemma head_count_oscillation (N m : ℕ) (A : Finset (Fin (N+1)))
    (p q : Fin (N+1)) (σ : Equiv.Perm (Fin N)) :
    |(count A (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) : ℝ) -
      (count A (m+1) (Equiv.Perm.decomposeFin.symm (q, σ)) : ℝ)| ≤ 1 := by
  obtain ⟨b, hb⟩ := head_count_range N m A σ
  have hp := hb p
  have hq := hb q
  have hpLo : (b : ℝ) ≤ count A (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) := by exact_mod_cast hp.1
  have hpHi : (count A (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) : ℝ) ≤ b+1 := by exact_mod_cast hp.2
  have hqLo : (b : ℝ) ≤ count A (m+1) (Equiv.Perm.decomposeFin.symm (q, σ)) := by exact_mod_cast hq.1
  have hqHi : (count A (m+1) (Equiv.Perm.decomposeFin.symm (q, σ)) : ℝ) ≤ b+1 := by exact_mod_cast hq.2
  rw [abs_le]
  constructor <;> linarith

/-- The actual conditional expectations inherit the same sharp width. -/
lemma head_expectation_oscillation (N m : ℕ) (A : Finset (Fin (N+1)))
    (p q : Fin (N+1)) :
    |expect (uniformPermutation N) (fun σ => (count A (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) : ℝ)) -
      expect (uniformPermutation N) (fun σ => (count A (m+1) (Equiv.Perm.decomposeFin.symm (q, σ)) : ℝ))| ≤ 1 :=
  abs_expect_sub_le _ _ _ _ (fun σ => head_count_oscillation N m A p q σ)

end
end HadwigerConstant.Probability.Hypergeometric
