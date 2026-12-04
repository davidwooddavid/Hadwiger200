import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Rational recovery from an injective real linear system

This is the linear-algebra step needed for rational optimal weights in the
fractional programme of paper `pre:fractionaldual`. A rational matrix that is
injective over the reals is injective over the rationals. A rational linear
left inverse then recovers any real solution with rational right-hand side.
No rational-optimum theorem is assumed.
-/

namespace HadwigerConstant.Graph

open scoped BigOperators Classical Matrix

noncomputable section

universe u v

variable {m : Type u} {n : Type v} [Fintype m] [Fintype n]

omit [Fintype m] in
/-- Rational matrix-vector products commute with the real embedding, as needed
for the rational programme in `pre:fractionaldual`. -/
theorem ratCast_mulVec (A : Matrix m n ℚ) (x : n → ℚ) :
    (fun i => ((A *ᵥ x) i : ℝ)) = A.map (Rat.castHom ℝ) *ᵥ (fun j => (x j : ℝ)) := by
  ext i
  exact (Rat.castHom ℝ).map_mulVec A x i

omit [Fintype m] in
/-- Injectivity of the real matrix in `pre:fractionaldual` descends to its rational matrix. -/
theorem rational_matrix_injective_of_real (A : Matrix m n ℚ)
    (hA : Function.Injective (A.map (Rat.castHom ℝ)).mulVec) :
    Function.Injective A.mulVec := by
  intro x y hxy
  have hcast := congrArg (fun z : m → ℚ => fun i => (z i : ℝ)) hxy
  rw [ratCast_mulVec, ratCast_mulVec] at hcast
  have hreal := hA hcast
  ext j
  exact Rat.cast_injective (congrFun hreal j)

/-- An injective real system with rational matrix and right-hand side has a
rational solution equal to the given real solution. This is an intermediate
lemma for rational optimality in `pre:fractionaldual`, not an optimum assumption. -/
theorem exists_rational_solution_of_real_injective (A : Matrix m n ℚ) (b : m → ℚ)
    (x : n → ℝ) (hA : Function.Injective (A.map (Rat.castHom ℝ)).mulVec)
    (hx : A.map (Rat.castHom ℝ) *ᵥ x = fun i => (b i : ℝ)) :
    ∃ q : n → ℚ, ∀ j, (q j : ℝ) = x j := by
  have hAq := rational_matrix_injective_of_real A hA
  obtain ⟨L, hL⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hAq)
  let B : Matrix n m ℚ := LinearMap.toMatrix' L
  have hBA : B * A = 1 := by
    simpa only [B, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hL
  have hBAR : B.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ) = 1 := by
    have h := congrArg (fun M : Matrix n n ℚ => M.map (Rat.castHom ℝ)) hBA
    simpa only [Matrix.map_mul,
      Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))] using h
  let q : n → ℚ := B *ᵥ b
  have hq : (fun j => (q j : ℝ)) = x := by
    calc
      (fun j => (q j : ℝ)) = B.map (Rat.castHom ℝ) *ᵥ (fun i => (b i : ℝ)) :=
        ratCast_mulVec B b
      _ = B.map (Rat.castHom ℝ) *ᵥ (A.map (Rat.castHom ℝ) *ᵥ x) := by rw [hx]
      _ = (B.map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ)) *ᵥ x := Matrix.mulVec_mulVec _ _ _
      _ = x := by rw [hBAR, Matrix.one_mulVec]
  exact ⟨q, fun j => congrFun hq j⟩

end

end HadwigerConstant.Graph
