import HadwigerConstant.Districts.Mader
import HadwigerConstant.NorinSteiner.ThomasWollanBridge

/-! # The dense linked pieces in Kawarabayashi's separator proof

This is the use of the density-extraction and Thomas--Wollan tools on
page149 of the2007 paper, with the integer cut order as the parameter.
-/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph Districts.Mader
open scoped Classical
universe u

lemma cut_order_bound (R s : ℕ) (hs : s < (2 * R + 26) / 27) : 27 * s < 2 * R := by omega

lemma psi_twentyfive_quarters (s : ℝ) (hs : 0 ≤ s) :
    psi ((25 / 4 : ℝ) * s) (2 * s) = 5 * s := by
  dsimp [psi, Arithmetic.DistrictParameters.retainedDensity]
  rw [show ((25 / 4 : ℝ) * s) ^ 2 - 2 * ((25 / 4 : ℝ) * s) * (2 * s) =
    ((15 / 4 : ℝ) * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

/-- The integer connectivity parameter retains enough density even
with the elementary critical-degree bound R-1. -/
lemma psi_cut_bound (s : ℝ) (hs : 1 ≤ s) :
    5 * s ≤ psi ((25 * s - 1) / 4) (2 * s - 1) := by
  have hsq : (10 * s - (25 * s - 1) / 4) ^ 2 ≤
      ((25 * s - 1) / 4) ^ 2 - 2 * ((25 * s - 1) / 4) * (2 * s - 1) := by
    nlinarith
  have hroot := Real.le_sqrt_of_sq_le hsq
  dsimp [psi, Arithmetic.DistrictParameters.retainedDensity]
  linarith

/-- The source's dense-piece construction, allowing the exact half-unit
loss in the elementary critical-degree estimate. -/
theorem linked_piece_of_cut_degree {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (s : ℕ) (hs : 1 ≤ s)
    (hdegree : (25 * (s : ℝ) - 1) / 2 ≤ G.minDegree) :
    ∃ A : Finset V, A.Nonempty ∧ VertexConnected (G.induce (A : Set V)) (2 * s) ∧
      Linked (G.induce (A : Set V)) s := by
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hsum : ((25 * (s : ℝ) - 1) / 2) * Fintype.card V ≤ ∑ v, (G.degree v : ℝ) := by
    calc
      _ = ∑ _v : V, ((25 * (s : ℝ) - 1) / 2) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => hdegree.trans (by exact_mod_cast G.minDegree_le_degree v)
  have hhand : (∑ v, (G.degree v : ℝ)) = 2 * (edgeCount G : ℝ) := by
    exact_mod_cast sum_degrees_eq_twice_edgeCount G
  have hdense : (25 * (s : ℝ) - 1) / 4 ≤ density G := by
    rw [density, le_div_iff₀ hn]
    nlinarith
  have hk : 1 ≤ 2 * s - 1 := by omega
  have hkn : ((2 * s - 1 : ℕ) : ℝ) = 2 * (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*s)]
    push_cast
    rfl
  have hmu : (2 : ℝ) * (2 * s - 1 : ℕ) ≤ (25 * (s : ℝ) - 1) / 4 := by
    rw [hkn]
    linarith
  obtain ⟨A, hA, hconn, _hmin, hden⟩ := extraction_at_density G (2*s-1) hk
    ((25 * (s : ℝ) - 1) / 4) hmu hdense
  have hcount : 2*s-1+1 = 2*s := by omega
  rw [hcount] at hconn
  have hpsi : 5 * (s : ℝ) ≤ psi ((25 * (s : ℝ) - 1) / 4) ((2*s-1 : ℕ) : ℝ) := by
    rw [hkn]
    exact psi_cut_bound (s : ℝ) hs1
  have hden' : 5 * (s : ℝ) < density (G.induce (A : Set V)) := hpsi.trans_lt hden
  have hpos : (0 : ℝ) < Fintype.card (A : Set V) := by
    have hh : 0 < Fintype.card (A : Set V) := lt_trans (by omega : 0 < 2*s) hconn.1
    exact_mod_cast hh
  have hedge : 5 * s * Fintype.card (A : Set V) ≤ edgeCount (G.induce (A : Set V)) := by
    rw [density, lt_div_iff₀ hpos] at hden'
    have hh : (5 * s * Fintype.card (A : Set V) : ℝ) < edgeCount (G.induce (A : Set V)) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hden'
    exact_mod_cast hh.le
  exact ⟨A, hA, hconn, NorinSteiner.thomasWollanStatement _ _ s hs hconn hedge⟩

/-- The simpler degree bound quoted in the primary proof is a special case. -/
theorem linked_piece_of_minDegree {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) (s : ℕ) (hs : 1 ≤ s)
    (hdegree : (25 / 2 : ℝ) * s ≤ G.minDegree) :
    ∃ A : Finset V, A.Nonempty ∧ VertexConnected (G.induce (A : Set V)) (2 * s) ∧
      Linked (G.induce (A : Set V)) s :=
  linked_piece_of_cut_degree G s hs (by linarith)

end HadwigerConstant.CriticalConnectivity
