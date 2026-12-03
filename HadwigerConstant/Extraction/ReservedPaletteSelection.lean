import HadwigerConstant.Extraction.ReserveParameters
import HadwigerConstant.Extraction.FinitePalette
import HadwigerConstant.Probability.ReservationSelection

/-!
# An actual simultaneous reserved palette for the prefix lists

The original colour union is the finite product's coordinate set. Exact
retained-list sizes and full-list sizes give the paper's two binomial
means. The proved Chernoff bounds and the actual number of constrained
vertices supply one shared reserved colour set.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open scoped Classical
open Probability Arithmetic.Assembly

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq Color]

theorem exists_prefix_reserved_palette (σ : ℝ) (h k U : ℕ) (D T : Finset V)
    (L retained : V → Finset Color) (C : Finset Color)
    (hσ : 9 ≤ σ) (hh : Real.exp 740 ≤ (h : ℝ))
    (hk : 3 * (h : ℝ) / 2 ≤ k) (hk8 : (k : ℝ) ≤ 8 * h)
    (hD : D.card ≤ 2 * k) (hU : σ * k ≤ U)
    (hL : ∀ x, (L x).card = U) (hret : ∀ x ∈ D, (retained x).card = U - k)
    (hLC : ∀ x, L x ⊆ C) (hretC : ∀ x ∈ D, retained x ⊆ C)
    (hcount : ((D.card + T.card : ℕ) : ℝ) ≤ 144 * (h : ℝ) ^ 2) :
    ∃ R : Finset Color,
      (∀ x ∈ D, ((D.card : ℝ) + h) / 2 ≤ ((retained x ∩ R).card : ℝ)) ∧
      ∀ x ∈ T, ((L x ∩ R).card : ℝ) ≤
        2 * prefixA σ * (((D.card : ℝ) + h) / 2 + (h : ℝ) ^ (9 / 10 : ℝ)) +
          (h : ℝ) ^ (9 / 10 : ℝ) := by
  let ω : ℝ := (h : ℝ) ^ (9 / 10 : ℝ)
  let η : ℝ := (h : ℝ) ^ (4 / 5 : ℝ)
  let q : ℝ := ((D.card : ℝ) + h) / 2
  let p : ℝ := (q + ω) / ((U : ℝ) - k)
  let δ : ℝ := Real.exp (-η / 24)
  have hhpos : 0 < (h : ℝ) := (Real.exp_pos _).trans_le hh
  obtain ⟨hω, hωh, hsq, hfailure⟩ := reservation_power_bounds hh
  obtain ⟨hp0, hp1, hmean, hout, _, _, hdenL, hdenU⟩ := reservation_parameter_bounds hσ hhpos hk hk8
    (Nat.cast_nonneg D.card) (by exact_mod_cast hD) hU hω hωh
  change 0 < p at hp0
  change p < 1 at hp1
  change p * ((U : ℝ) - k) = q + ω at hmean
  change p * U ≤ 2 * prefixA σ * (q + ω) at hout
  change 2 * (q + ω) ≤ 24 * h at hdenL
  change 2 * (p * U + ω / 3) ≤ 24 * h at hdenU
  have hkpos : 0 < (k : ℝ) := by linarith
  have hU9 : 9 * (k : ℝ) ≤ U := (mul_le_mul_of_nonneg_right hσ hkpos.le).trans hU
  have hkU : k ≤ U := by exact_mod_cast (show (k : ℝ) ≤ U by linarith)
  have hUpos : 0 < (U : ℝ) := by linarith
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hωpos : 0 < ω := hω
  have hη : 0 ≤ η := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let lower : D → Finset C := fun x => paletteList C (retained x.val)
  let upper : T → Finset C := fun x => paletteList C (L x.val)
  have hlower (x : D) : p * (lower x).card = q + ω := by
    rw [show (lower x).card = U - k from
      (card_paletteList C (retained x.val) (hretC x.val x.property)).trans (hret x.val x.property)]
    rw [Nat.cast_sub hkU]
    exact hmean
  have hupper (x : T) : p * (upper x).card = p * U := by
    rw [show (upper x).card = U from (card_paletteList C (L x.val) (hLC x.val)).trans (hL x.val)]
  letI : MeasurableSpace (C → Bool) := ⊤
  obtain ⟨outcome, hlow, hup⟩ := exists_reservation_thresholds p hp0.le hp1.le lower upper
    (fun x => by rw [hlower]; positivity)
    (fun x => by rw [hupper]; exact mul_pos hp0 hUpos) ω hωpos δ
    (fun x => by
      rw [hlower]
      exact reservation_exponent_bound hη (by positivity) hdenL hsq)
    (fun x => by
      rw [hupper]
      exact reservation_exponent_bound hη (by positivity) hdenU hsq)
    (by
      have hc : ((Fintype.card D + Fintype.card T : ℕ) : ℝ) ≤ 144 * (h : ℝ) ^ 2 := by
        simpa only [Fintype.card_coe] using hcount
      exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_lt hfailure)
  refine ⟨reservedPalette C outcome, ?_, ?_⟩
  · intro x hx
    have hlowx := hlow (⟨x, hx⟩ : D)
    rw [hlower, selectionCount_paletteList] at hlowx
    change q + ω - ω ≤ ((retained x ∩ reservedPalette C outcome).card : ℝ) at hlowx
    change q ≤ ((retained x ∩ reservedPalette C outcome).card : ℝ)
    linarith
  · intro x hx
    have hupx := hup (⟨x, hx⟩ : T)
    rw [hupper, selectionCount_paletteList] at hupx
    change ((L x ∩ reservedPalette C outcome).card : ℝ) ≤ p * U + ω at hupx
    change ((L x ∩ reservedPalette C outcome).card : ℝ) ≤ 2 * prefixA σ * (q + ω) + ω
    linarith

assert_no_sorry exists_prefix_reserved_palette
#print axioms exists_prefix_reserved_palette

end HadwigerConstant.Extraction
