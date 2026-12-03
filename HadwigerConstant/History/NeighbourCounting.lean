import HadwigerConstant.History.Exceptions
import HadwigerConstant.History.InducedPaths

/-!
# Charging neighbours to actual saved paths

A contribution is the part of a path that belongs to its own first-entry
phase. Contributions need not equal whole paths. In particular this
keeps the zero-cost portion of a mixed path charged to its earlier
first phase. The bound counts only paths contained in the snapshot.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type} [Fintype I]
  (G : SimpleGraph V)

noncomputable def neighboursInto (v : V) (Y : Finset V) : Finset V := Y.filter (G.Adj v)

theorem neighbours_charged_le (P : I → GraphPath G) (part : I → Finset V)
    (snapshot : Finset V) (v : V) (D : Finset V) (b : ℕ)
    (hpart : ∀ i, (part i : Set V) ⊆ (P i).vertices)
    (hcontained : ∀ i, (part i).Nonempty → (P i).vertices ⊆ (snapshot : Set V))
    (hcover : ∀ w ∈ D, ∃ i, w ∈ part i)
    (hadj : ∀ w ∈ D, G.Adj v w)
    (hbound : ∀ i, ((part i).filter (G.Adj v)).card ≤ b) :
    D.card ≤ b * (touchingContained G P snapshot v).card := by
  classical
  have hsub : D ⊆ (touchingContained G P snapshot v).biUnion
      (fun i => (part i).filter (G.Adj v)) := by
    intro w hw
    obtain ⟨i, hi⟩ := hcover w hw
    apply Finset.mem_biUnion.mpr
    refine ⟨i, ?_, Finset.mem_filter.mpr ⟨hi, hadj w hw⟩⟩
    simp only [touchingContained, containedPaths, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hcontained i ⟨w, hi⟩, w, hpart i hi, hadj w hw⟩
  have hc : D.card ≤ ∑ i ∈ touchingContained G P snapshot v,
      ((part i).filter (G.Adj v)).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ touchingContained G P snapshot v) => hbound i)
  simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using hc.trans hs

theorem nonexceptional_touching_lt (P : I → GraphPath G) (snapshot : Finset V)
    (v : V) (hv : v ∉ snapshot) (t : ℕ) (η : ℝ)
    (hne : v ∉ exceptional G P snapshot t η) :
    ((touchingContained G P snapshot v).card : ℝ) < (1 + η) * t := by
  by_contra! h
  apply hne
  simp only [exceptional, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact ⟨hv, h⟩

theorem neighbours_charged_lt (P : I → GraphPath G) (part : I → Finset V)
    (snapshot : Finset V) (v : V) (Y : Finset V) (b : ℕ)
    (hpart : ∀ i, (part i : Set V) ⊆ (P i).vertices)
    (hcontained : ∀ i, (part i).Nonempty → (P i).vertices ⊆ (snapshot : Set V))
    (hcover : ∀ w ∈ neighboursInto G v Y, ∃ i, w ∈ part i)
    (hbound : ∀ i, ((part i).filter (G.Adj v)).card ≤ b)
    (hb : 0 < b) (t : ℕ) (η : ℝ) (hv : v ∉ snapshot)
    (hne : v ∉ exceptional G P snapshot t η) :
    ((neighboursInto G v Y).card : ℝ) < b * ((1 + η) * t) := by
  have hc := neighbours_charged_le G P part snapshot v (neighboursInto G v Y) b
    hpart hcontained hcover (fun w hw => (Finset.mem_filter.mp hw).2) hbound
  have hcR : ((neighboursInto G v Y).card : ℝ) ≤ b * (touchingContained G P snapshot v).card := by
    exact_mod_cast hc
  have ht := nonexceptional_touching_lt G P snapshot v hv t η hne
  exact hcR.trans_lt (mul_lt_mul_of_pos_left ht (by exact_mod_cast hb))

assert_no_sorry neighbours_charged_le
assert_no_sorry nonexceptional_touching_lt
assert_no_sorry neighbours_charged_lt
#print axioms neighbours_charged_lt
end HadwigerConstant.History
