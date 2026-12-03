import HadwigerConstant.Deletion.Numerics
import HadwigerConstant.Extraction.FinitePalette
import HadwigerConstant.Probability.ReservationSelection

/-!
# The actual simultaneous colour reservation for deletion

All constrained lists have the paper's common size u. One finite
product reservation gives the lower bounds on the enlarged small set
and N*, and the upper bounds on the exceptional remaining vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.Deletion
open Extraction Probability
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [DecidableEq Color]

theorem deletion_exponent_bound {t ω η d D : ℝ} (hη : 0 ≤ η)
    (hd : 0 < d) (hD : 0 < D) (hden : d ≤ D * t) (hsq : ω ^ 2 = t * η) :
    Real.exp (-ω ^ 2 / d) ≤ Real.exp (-η / D) := by
  have hfrac : η / D ≤ ω ^ 2 / d := by
    apply (div_le_div_iff₀ hD hd).mpr
    calc
      η * d ≤ η * (D * t) := mul_le_mul_of_nonneg_left hden hη
      _ = ω ^ 2 * D := by rw [hsq]; ring
  exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hfrac)

theorem exists_deletion_reservation (t lam d : ℝ) (U : ℕ) (I J : Finset V)
    (L : V → Finset Color) (C : Finset Color)
    (ht : Real.exp 740 ≤ t) (hlam : 0 ≤ lam) (hlam30 : lam ≤ 30)
    (hd : 0 ≤ d) (hd7 : d ≤ 7)
    (hU : lam * t + 2 * t ^ (9 / 10 : ℝ) ≤ U)
    (hL : ∀ x, (L x).card = U) (hLC : ∀ x, L x ⊆ C)
    (hcount : ((I.card + J.card : ℕ) : ℝ) ≤
      t ^ (6 / 5 : ℝ) + (d * t + 1) * t ^ (12 / 5 : ℝ) / 2) :
    ∃ R : Finset Color,
      (∀ x ∈ I, lam * t ≤ ((L x ∩ R).card : ℝ)) ∧
      ∀ x ∈ J, ((L x ∩ R).card : ℝ) ≤ lam * t + 2 * t ^ (9 / 10 : ℝ) := by
  let ω := t ^ (9 / 10 : ℝ)
  let η := t ^ (4 / 5 : ℝ)
  let μ := lam * t + ω
  let p := μ / U
  let δ := Real.exp (-η / (2 * lam + 2))
  have htpos : 0 < t := (Real.exp_pos _).trans_le ht
  obtain ⟨hω, _, hsq, _⟩ := reservation_power_bounds ht
  have hμpos : 0 < μ := by dsimp [μ]; positivity
  have hUpos : 0 < (U : ℝ) := by change lam * t + 2 * ω ≤ U at hU; nlinarith [mul_nonneg hlam htpos.le]
  have hμU : μ < U := by dsimp [μ]; change lam * t + 2 * ω ≤ U at hU; linarith
  have hp0 : 0 < p := div_pos hμpos hUpos
  have hp1 : p < 1 := (div_lt_one hUpos).mpr hμU
  have hmean : p * U = μ := by dsimp [p]; exact div_mul_cancel₀ _ (ne_of_gt hUpos)
  have hreserve := reserved_rounding_reserve ht
  have hdenL : 2 * μ ≤ (2 * lam + 2) * t := by dsimp [μ, ω]; nlinarith
  have hdenU : 2 * (μ + ω / 3) ≤ (2 * lam + 2) * t := by dsimp [μ, ω]; nlinarith
  have hη : 0 ≤ η := Real.rpow_nonneg htpos.le _
  have hD : 0 < 2 * lam + 2 := by linarith
  let lower : I → Finset C := fun x => paletteList C (L x.val)
  let upper : J → Finset C := fun x => paletteList C (L x.val)
  have hlower (x : I) : p * (lower x).card = μ := by
    rw [show (lower x).card = U from (card_paletteList C (L x.val) (hLC x.val)).trans (hL x.val)]
    exact hmean
  have hupper (x : J) : p * (upper x).card = μ := by
    rw [show (upper x).card = U from (card_paletteList C (L x.val) (hLC x.val)).trans (hL x.val)]
    exact hmean
  letI : MeasurableSpace (C → Bool) := ⊤
  obtain ⟨outcome, hlow, hup⟩ := exists_reservation_thresholds p hp0.le hp1.le lower upper
    (fun x => by rw [hlower]; exact hμpos) (fun x => by rw [hupper]; exact hμpos)
    ω hω δ
    (fun x => by rw [hlower]; exact deletion_exponent_bound hη (by positivity) hD hdenL hsq)
    (fun x => by rw [hupper]; exact deletion_exponent_bound hη (by positivity) hD hdenU hsq)
    (by
      have hc : ((Fintype.card I + Fintype.card J : ℕ) : ℝ) ≤
          t ^ (6 / 5 : ℝ) + (d * t + 1) * t ^ (12 / 5 : ℝ) / 2 := by
        simpa only [Fintype.card_coe] using hcount
      exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_lt
        (deletion_failure_budget ht hd hd7 hlam hlam30))
  refine ⟨reservedPalette C outcome, ?_, ?_⟩
  · intro x hx
    have hl := hlow (⟨x, hx⟩ : I)
    rw [hlower, selectionCount_paletteList] at hl
    change μ - ω ≤ ((L x ∩ reservedPalette C outcome).card : ℝ) at hl
    dsimp [μ] at hl
    linarith
  · intro x hx
    have hu := hup (⟨x, hx⟩ : J)
    rw [hupper, selectionCount_paletteList] at hu
    change ((L x ∩ reservedPalette C outcome).card : ℝ) ≤ μ + ω at hu
    dsimp [μ] at hu
    linarith

assert_no_sorry deletion_exponent_bound
assert_no_sorry exists_deletion_reservation
#print axioms exists_deletion_reservation
end HadwigerConstant.Deletion
