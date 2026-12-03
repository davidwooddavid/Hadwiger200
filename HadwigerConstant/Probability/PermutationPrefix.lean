import HadwigerConstant.Probability.UniformPermutation

/-! # Actual marked counts in a uniform permutation prefix -/
set_option autoImplicit false
namespace HadwigerConstant.Probability.Hypergeometric
open scoped BigOperators Classical
noncomputable section

/-- The selected positions, with m never silently rounded or truncated. -/
def prefixPositions (N m : ℕ) : Finset (Fin N) := Finset.univ.filter (fun i => i.val < m)

def selected {N : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  (prefixPositions N m).image σ

def count {N : ℕ} (A : Finset (Fin N)) (m : ℕ) (σ : Equiv.Perm (Fin N)) : ℕ :=
  ∑ i ∈ prefixPositions N m, if σ i ∈ A then 1 else 0

@[simp] lemma prefix_zero (N : ℕ) : prefixPositions N 0 = ∅ := by simp [prefixPositions]
@[simp] lemma count_zero {N : ℕ} (A : Finset (Fin N)) (σ : Equiv.Perm (Fin N)) : count A 0 σ = 0 := by
  simp [count]

lemma count_eq_card {N : ℕ} (A : Finset (Fin N)) (m : ℕ) (σ : Equiv.Perm (Fin N)) :
    count A m σ = (A ∩ selected m σ).card := by
  have he : (∑ x ∈ (prefixPositions N m).image σ, if x ∈ A then (1 : ℕ) else 0) =
      ∑ i ∈ prefixPositions N m, if σ i ∈ A then 1 else 0 :=
    Finset.sum_image (fun i _ j _ h => σ.injective h)
  rw [count, ← he]
  simp [selected, Finset.inter_comm]

lemma prefix_succ (N m : ℕ) : prefixPositions (N+1) (m+1) =
    insert 0 ((prefixPositions N m).image Fin.succ) := by
  ext x
  induction x using Fin.cases with
  | zero => simp [prefixPositions]
  | succ x =>
      simp only [prefixPositions, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
        Nat.succ_lt_succ_iff, Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_image]
      constructor
      · intro h
        exact ⟨x, h, rfl⟩
      · rintro ⟨y, hy, he⟩
        exact (Fin.succ_injective _ he) ▸ hy

/-- The actual remaining marked population after selecting head p. -/
def remainingMarked {N : ℕ} (A : Finset (Fin (N+1))) (p : Fin (N+1)) : Finset (Fin N) :=
  Finset.univ.filter (fun x => Equiv.swap 0 p x.succ ∈ A)

/-- One Fisher--Yates exposure keeps the exact original marked count. -/
lemma count_succ (N m : ℕ) (A : Finset (Fin (N+1))) (p : Fin (N+1))
    (σ : Equiv.Perm (Fin N)) :
    count A (m+1) (Equiv.Perm.decomposeFin.symm (p, σ)) =
      (if p ∈ A then 1 else 0) + count (remainingMarked A p) m σ := by
  unfold count
  rw [prefix_succ, Finset.sum_insert]
  · rw [Finset.sum_image]
    · simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, remainingMarked, Finset.mem_filter,
        Finset.mem_univ, true_and]
    · intro x _ y _ h
      exact Fin.succ_injective _ h
  · intro h
    obtain ⟨x, _, he⟩ := Finset.mem_image.mp h
    exact Fin.succ_ne_zero x he

end
end HadwigerConstant.Probability.Hypergeometric
