import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Exact real bookkeeping estimates for weighted extraction

The square-root estimate is obtained from the actual contracted-weight
bound and |Y|<=n. The remaining inequalities combine the literal loss
sums with the exact partition identity. No asymptotic error is assumed.
-/

set_option autoImplicit false
namespace HadwigerConstant.Districts.Weighted

/-- The precise square-root cancellation in the Norin--Postle term. -/
lemma incidence_sqrt_bound {M L beta n x y : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hb : 0 ≤ beta) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyn : y ≤ n)
    (hmass : x * (M * L) ≤ 2 * beta * n) :
    Real.sqrt L * Real.sqrt (x * y) ≤ Real.sqrt (2 * beta / M) * n := by
  have hratio : 0 ≤ 2 * beta / M := by positivity
  have hxy := mul_nonneg hx hy
  have hmy : M * L * x * y ≤ 2 * beta * n ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hmass hy
    have h2 := mul_le_mul_of_nonneg_left hyn (show 0 ≤ 2 * beta * n by positivity)
    nlinarith
  have hsqL := Real.sq_sqrt hL.le
  have hsqxy := Real.sq_sqrt hxy
  have hsqratio := Real.sq_sqrt hratio
  have hcancel : M * (2 * beta / M) = 2 * beta := by field_simp
  have hs : (Real.sqrt L * Real.sqrt (x * y)) ^ 2 ≤
      (Real.sqrt (2 * beta / M) * n) ^ 2 := by
    rw [mul_pow, mul_pow, hsqL, hsqxy, hsqratio]
    nlinarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hs

lemma incidence_upper {M L beta n x y t e : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hb : 0 ≤ beta) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyn : y ≤ n) (ht : 0 < t)
    (hmass : x * (M * t * L) ≤ 2 * beta * t * n)
    (hNP : e ≤ 6400 * t * Real.sqrt L * Real.sqrt (x * y) + (t - 2) * (x + y)) :
    e ≤ t * y + (6400 * Real.sqrt (2 * beta / M) + 2 * beta / (M * L)) * t * n := by
  have hm : x * (M * L) ≤ 2 * beta * n := by nlinarith
  have hs := incidence_sqrt_bound hM hL hb hn hx hy hyn hm
  have hlinear : x ≤ 2 * beta * n / (M * L) := (le_div_iff₀ (mul_pos hM hL)).mpr hm
  have hid : (2 * beta * n / (M * L)) * t = 2 * beta / (M * L) * t * n := by ring
  have hxterm := mul_le_mul_of_nonneg_right hlinear ht.le
  rw [hid] at hxterm
  have hs' := mul_le_mul_of_nonneg_left hs (show 0 ≤ 6400 * t by positivity)
  nlinarith

/-- The combined loss estimate, with the exact positive retained-vertex term. -/
lemma retained_edges {a beta eta t n o y z sizes blocks e low crowded loss error : ℝ}
    (ha : 0 < a) (ht : 0 ≤ t) (hn : 0 ≤ n)
    (ho : 0 ≤ o) (hblocks : 0 ≤ blocks)
    (heta : eta = beta * (1 - 2 / a) - a)
    (hpartition : n = o + y + z + sizes)
    (hloss : loss ≤ a * t * (sizes - blocks) + 2 * beta * t * n / a)
    (hlow : low ≤ a * t * z)
    (hcrowded : crowded ≤ a * (t * y + error * t * n))
    (htelescope : e + loss + low + crowded = beta * t * n)
    (herror : a * error ≤ eta / 2) : eta * t * n / 2 ≤ e := by
  have hid : beta * t * n - (a * t * (sizes - blocks) + 2 * beta * t * n / a) -
      a * t * z - a * (t * y + error * t * n) =
      (eta - a * error) * t * n + a * t * (o + blocks) := by
    rw [heta, hpartition]
    field_simp
    ring
  have hret : (eta - a * error) * t * n + a * t * (o + blocks) ≤ e := by linarith
  have hpos : 0 ≤ a * t * (o + blocks) := by positivity
  have herror' := mul_le_mul_of_nonneg_right herror (mul_nonneg ht hn)
  nlinarith

/-- The paper's empty-original contradiction, retaining its stated
coarse60beta parameter assumption and actual Wood constant9/2. -/
lemma empty_vertex_contradiction {M L beta eta n t x e : ℝ}
    (hM : 0 < M) (hL : 0 < L) (hb : 0 ≤ beta) (hn : 0 < n) (ht : 0 < t)
    (hmass : x * (M * t * L) ≤ 2 * beta * t * n)
    (hretained : eta * t * n / 2 ≤ e)
    (hWood : e ≤ (9 / 2 : ℝ) * t * Real.sqrt L * x)
    (hempty : 60 * beta / (M * Real.sqrt L) < eta / 2) : False := by
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hden : 0 < M * Real.sqrt L := mul_pos hM hsqrt
  have hid : ((9 / 2 : ℝ) * t * Real.sqrt L * x) * (M * Real.sqrt L) =
      (9 / 2 : ℝ) * (x * (M * t * L)) := by
    calc
      _ = (9 / 2 : ℝ) * (x * (M * t * (Real.sqrt L) ^ 2)) := by ring
      _ = _ := by rw [Real.sq_sqrt hL.le]
  have hr : (9 * beta / (M * Real.sqrt L) * t * n) * (M * Real.sqrt L) =
      (9 / 2 : ℝ) * (2 * beta * t * n) := by field_simp
  have hbound : (9 / 2 : ℝ) * t * Real.sqrt L * x ≤
      9 * beta / (M * Real.sqrt L) * t * n := by
    apply le_of_mul_le_mul_right (a := M * Real.sqrt L) _ hden
    rw [hid, hr]
    nlinarith
  have hcoarse : 9 * beta / (M * Real.sqrt L) ≤ 60 * beta / (M * Real.sqrt L) :=
    div_le_div_of_nonneg_right (by nlinarith) hden.le
  have hcoef : 9 * beta / (M * Real.sqrt L) < eta / 2 := hcoarse.trans_lt hempty
  have hstrict := mul_lt_mul_of_pos_right hcoef (mul_pos ht hn)
  nlinarith

end HadwigerConstant.Districts.Weighted
