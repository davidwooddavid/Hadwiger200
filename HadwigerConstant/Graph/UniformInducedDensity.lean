import HadwigerConstant.Graph.UniformInducedEdges
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# A fixed-size induced subgraph attaining the mean density

This is the uniform-subset calculation in the last paragraph of8.8.
The binomial identity converts the exact edge double count into the
usual p(p-1)/(n(n-1)) factor, and quadratic input density supplies the
small set needed for the clique minor.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The exact uniform-subset edge fraction, with positive denominators
cleared. The selected set and its induced graph are actual objects. -/
theorem exists_subset_edge_fraction (p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ Fintype.card V) :
    ∃ S : Finset V, S.card = p ∧
      (p : ℝ) * (p - 1) * (edgeCount G : ℝ) ≤
        (Fintype.card V : ℝ) * (Fintype.card V - 1) *
          (edgeCount (G.induce (S : Set V)) : ℝ) := by
  obtain ⟨S, hS, havg⟩ := exists_subset_edges_at_least_average G p hp hpn
  let n := Fintype.card V
  let A : ℝ := n.choose p
  let B : ℝ := (n - 2).choose (p - 2)
  have hA : 0 < A := by dsimp [A]; exact_mod_cast Nat.choose_pos hpn
  have hN : 0 ≤ (n : ℝ) * (n - 1) := by
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n from hp.trans hpn)
    exact mul_nonneg (by positivity) (by linarith)
  have hbinom : A * ((p : ℝ) * (p - 1)) = (n : ℝ) * (n - 1) * B := by
    have h : A * (p.choose 2 : ℝ) = (n.choose 2 : ℝ) * B := by
      dsimp [A, B]
      exact_mod_cast (Nat.choose_mul (n := n) hp)
    rw [Nat.cast_choose_two ℝ p, Nat.cast_choose_two ℝ n] at h
    nlinarith only [h]
  have havgR : B * (edgeCount G : ℝ) ≤ A * (edgeCount (G.induce (S : Set V)) : ℝ) := by
    dsimp [A, B, n]
    exact_mod_cast havg
  have hmul := mul_le_mul_of_nonneg_left havgR hN
  have hscaled : A * ((p : ℝ) * (p - 1) * (edgeCount G : ℝ)) ≤
      A * ((n : ℝ) * (n - 1) * (edgeCount (G.induce (S : Set V)) : ℝ)) := by
    calc
      A * ((p : ℝ) * (p - 1) * (edgeCount G : ℝ)) =
          ((n : ℝ) * (n - 1) * B) * (edgeCount G : ℝ) := by rw [← hbinom]; ring
      _ = ((n : ℝ) * (n - 1)) * (B * (edgeCount G : ℝ)) := by ring
      _ ≤ ((n : ℝ) * (n - 1)) * (A * (edgeCount (G.induce (S : Set V)) : ℝ)) := hmul
      _ = A * ((n : ℝ) * (n - 1) * (edgeCount (G.induce (S : Set V)) : ℝ)) := by ring
  exact ⟨S, hS, (mul_le_mul_iff_right₀ hA).mp hscaled⟩

/-- A quadratic edge bound gives the exact smaller induced density
used for the small clique minor in8.8. -/
theorem exists_subset_quadratic_density (p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ Fintype.card V)
    (c : ℝ) (hc : 0 ≤ c)
    (hedges : c * (Fintype.card V : ℝ) ^ 2 ≤ (edgeCount G : ℝ)) :
    ∃ S : Finset V, S.card = p ∧ c * (p : ℝ) * (p - 1) ≤
      (edgeCount (G.induce (S : Set V)) : ℝ) := by
  obtain ⟨S, hS, havg⟩ := exists_subset_edge_fraction G p hp hpn
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hp.trans hpn
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hN : 0 < (Fintype.card V : ℝ) * (Fintype.card V - 1) :=
    mul_pos (by linarith) (by linarith)
  have hP : 0 ≤ (p : ℝ) * (p - 1) := mul_nonneg (by positivity) (by linarith)
  have hweaker : c * (Fintype.card V : ℝ) * (Fintype.card V - 1) ≤ (edgeCount G : ℝ) := by
    nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  refine ⟨S, hS, (mul_le_mul_iff_right₀ hN).mp ?_⟩
  calc
    ((Fintype.card V : ℝ) * (Fintype.card V - 1)) * (c * (p : ℝ) * (p - 1)) =
        ((p : ℝ) * (p - 1)) * (c * (Fintype.card V : ℝ) * (Fintype.card V - 1)) := by ring
    _ ≤ ((p : ℝ) * (p - 1)) * (edgeCount G : ℝ) := mul_le_mul_of_nonneg_left hweaker hP
    _ ≤ (Fintype.card V : ℝ) * (Fintype.card V - 1) *
        (edgeCount (G.induce (S : Set V)) : ℝ) := havg

end HadwigerConstant.Graph
