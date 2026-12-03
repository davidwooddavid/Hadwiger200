import HadwigerConstant.Separation.ModelExtension
import HadwigerConstant.Arithmetic.HistoryEstimates
import HadwigerConstant.Arithmetic.RootedTargetParameters

/-! # Finite schedules and the graph of adjacencies already installed -/

set_option autoImplicit false
namespace HadwigerConstant.Separation
open Graph
open scoped Classical

structure Schedule (a t : ℕ) where
  rounds : ℕ
  labels : Fin rounds → Finset (Fin a)
  nonempty : ∀ i, (labels i).Nonempty
  size : ∀ i, (labels i).card ≤ Arithmetic.RootedTargetParameters.smallCliqueSize t
  bound : (rounds : ℝ) ≤ Arithmetic.HistoryEstimates.historyRounds (Real.log t)
  covers : ∀ i j : Fin a, ∃ r, i ∈ labels r ∧ j ∈ labels r

namespace Schedule
variable {a t : ℕ} (S : Schedule a t)
noncomputable def target (n : ℕ) : Finset (Fin a) := if hn : n < S.rounds then S.labels ⟨n, hn⟩ else ∅

noncomputable def processed (S : Schedule a t) : ℕ → SimpleGraph (Fin a)
  | 0 => ⊥
  | n + 1 => S.processed n ⊔ cliqueOn (S.target n)

@[simp] theorem processed_zero : S.processed 0 = ⊥ := rfl
@[simp] theorem processed_succ (n : ℕ) : S.processed (n + 1) = S.processed n ⊔ cliqueOn (S.target n) := rfl

lemma target_of_lt {n : ℕ} (hn : n < S.rounds) : S.target n = S.labels ⟨n, hn⟩ := dif_pos hn

lemma target_nonempty {n : ℕ} (hn : n < S.rounds) : (S.target n).Nonempty := by
  rw [S.target_of_lt hn]
  exact S.nonempty _

lemma target_size {n : ℕ} (hn : n < S.rounds) :
    (S.target n).card ≤ Arithmetic.RootedTargetParameters.smallCliqueSize t := by
  rw [S.target_of_lt hn]
  exact S.size _

lemma processed_adj (n : ℕ) (i j : Fin a) :
    (S.processed n).Adj i j ↔ i ≠ j ∧ ∃ r < n, i ∈ S.target r ∧ j ∈ S.target r := by
  induction n with
  | zero => simp [processed]
  | succ n ih =>
      simp only [processed, SimpleGraph.sup_adj, ih, cliqueOn]
      constructor
      · rintro (⟨hne, r, hr, hi, hj⟩ | ⟨hne, hi, hj⟩)
        · exact ⟨hne, r, by omega, hi, hj⟩
        · exact ⟨hne, n, by omega, hi, hj⟩
      · rintro ⟨hne, r, hr, hi, hj⟩
        by_cases h : r < n
        · exact Or.inl ⟨hne, r, h, hi, hj⟩
        · have heq : r = n := by omega
          subst r
          exact Or.inr ⟨hne, hi, hj⟩

theorem processed_final : S.processed S.rounds = ⊤ := by
  ext i j
  rw [S.processed_adj, SimpleGraph.top_adj]
  constructor
  · exact fun h => h.1
  · intro hij
    obtain ⟨r, hir, hjr⟩ := S.covers i j
    exact ⟨hij, r.val, r.isLt, by rwa [S.target_of_lt r.isLt], by rwa [S.target_of_lt r.isLt]⟩

assert_no_sorry target_of_lt
assert_no_sorry target_nonempty
assert_no_sorry target_size
assert_no_sorry processed_adj
assert_no_sorry processed_final
#print axioms processed_final
end Schedule
end HadwigerConstant.Separation
