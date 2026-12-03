import HadwigerConstant.History.Sequence
import HadwigerConstant.History.FirstEntry

/-!
# The chronological snapshots of a finite sequence

Even times are the footprints at the beginnings of rounds. Odd times
are the corresponding first snapshots. The timeline stays constant
after the final complete round, so first-entry phases are ordinary
natural numbers without partial indexing conventions.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {t a n : ℕ}
namespace Sequence
variable (H : Sequence G t a n)

noncomputable def timeline (k : ℕ) : Finset V :=
  if h : k / 2 < n then
    if k % 2 = 0 then (H.state (Fin.castSucc ⟨k / 2, h⟩)).footprint
    else (H.first ⟨k / 2, h⟩).minusFootprint
  else (H.state (Fin.last n)).footprint

theorem timeline_even (i : Fin (n + 1)) : H.timeline (2 * i.val) = (H.state i).footprint := by
  have hdiv : 2 * i.val / 2 = i.val := by omega
  have hmod : 2 * i.val % 2 = 0 := by omega
  by_cases hi : i.val < n
  · simp only [timeline, hdiv, dif_pos hi, hmod]
    congr 2
  · have heval : i.val = n := by omega
    have he : i = Fin.last n := Fin.ext heval
    rw [he]
    simp [timeline]

theorem timeline_odd (i : Fin n) : H.timeline (2 * i.val + 1) = (H.first i).minusFootprint := by
  have hdiv : (2 * i.val + 1) / 2 = i.val := by omega
  have hmod : (2 * i.val + 1) % 2 = 1 := by omega
  simp only [timeline, hdiv, dif_pos i.isLt, hmod, Nat.one_ne_zero, if_false]
  apply congrArg (fun j : Fin n => (H.first j).minusFootprint)
  exact Fin.ext hdiv

theorem timeline_after (k : ℕ) (hk : 2 * n ≤ k) : H.timeline k = (H.state (Fin.last n)).footprint := by
  have hdiv : ¬ k / 2 < n := by omega
  simp only [timeline, dif_neg hdiv]

theorem timeline_monotone : Monotone H.timeline := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : 2 * n ≤ k
  · rw [H.timeline_after k hk, H.timeline_after (k + 1) (by omega)]
  · have hq : k / 2 < n := by omega
    let i : Fin n := ⟨k / 2, hq⟩
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with heven | hodd
    · have he : k = 2 * i.val := by dsimp [i]; omega
      have hevenT : H.timeline (2 * i.val) = (H.state i.castSucc).footprint := by
        simpa only [Fin.val_castSucc] using H.timeline_even i.castSucc
      rw [he, hevenT, H.timeline_odd i]
      exact Finset.subset_union_left
    · have he : k = 2 * i.val + 1 := by dsimp [i]; omega
      have hes : k + 1 = 2 * i.succ.val := by dsimp [i]; omega
      rw [hes, he, H.timeline_odd i, H.timeline_even i.succ, H.next i]
      exact Finset.subset_union_left

theorem timeline_zero : H.timeline 0 = (H.state 0).footprint := by
  simpa using H.timeline_even (0 : Fin (n + 1))

theorem timeline_final : H.timeline (2 * n) = (H.state (Fin.last n)).footprint :=
  H.timeline_after _ (le_refl _)

theorem firstEntry_bound (v : V) (hv : v ∈ (H.state (Fin.last n)).footprint) :
    firstEntry H.timeline v ≤ 2 * n := by
  apply firstEntry_le H.timeline v (2 * n)
  rwa [H.timeline_final]

assert_no_sorry timeline_even
assert_no_sorry timeline_odd
assert_no_sorry timeline_after
assert_no_sorry timeline_monotone
assert_no_sorry timeline_zero
assert_no_sorry timeline_final
assert_no_sorry firstEntry_bound
#print axioms timeline_monotone
end Sequence
end HadwigerConstant.History
