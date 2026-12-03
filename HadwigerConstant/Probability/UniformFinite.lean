import HadwigerConstant.Probability.UniformChoice
import HadwigerConstant.Probability.FiniteMapExpectations

/-!
# Exact uniform finite averages and constant-size fibres

The conditional sampling in the intermediate-density proof is a finite
uniform law. Splitting a finite space into equally large fibres gives the
literal iterated uniform average, including functions of both coordinates.
-/

namespace HadwigerConstant.Probability
open scoped BigOperators Classical
noncomputable section
universe u v
variable {A : Type u} [Fintype A]

lemma realMass_finiteUniform (hA : 0 < Fintype.card A) (a : A) :
    realMass (finiteUniform A hA) a = (Fintype.card A : ℝ)⁻¹ := by
  simp [realMass, finiteUniform_apply, ENNReal.toReal_inv]

lemma expect_finiteUniform (hA : 0 < Fintype.card A) (F : A → ℝ) :
    expect (finiteUniform A hA) F = (∑ a, F a)/(Fintype.card A : ℝ) := by
  simp only [expect, realMass_finiteUniform, div_eq_mul_inv]
  rw [← Finset.mul_sum]
  ring

lemma expect_finiteUniform_equiv {B : Type v} [Fintype B] (e : A ≃ B)
    (hA : 0 < Fintype.card A) (hB : 0 < Fintype.card B) (F : B → ℝ) :
    expect (finiteUniform B hB) F = expect (finiteUniform A hA) (fun a => F (e a)) := by
  rw [← finiteUniform_map_equiv e hA hB, expect_map]

lemma expect_finiteUniform_sigma {B : A → Type v} [∀ a, Fintype (B a)]
    (hA : 0 < Fintype.card A) (hB : ∀ a, 0 < Fintype.card (B a))
    (hconstant : ∀ a a', Fintype.card (B a) = Fintype.card (B a'))
    (F : (Σ a, B a) → ℝ) :
    expect (finiteUniform (Σ a, B a) (by
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp hA
      obtain ⟨b⟩ := Fintype.card_pos_iff.mp (hB a)
      exact Fintype.card_pos_iff.mpr ⟨⟨a,b⟩⟩)) F =
    expect (finiteUniform A hA) (fun a => expect (finiteUniform (B a) (hB a)) (fun b => F ⟨a,b⟩)) := by
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hA
  have hcard : Fintype.card (Σ a, B a) = Fintype.card A*Fintype.card (B a₀) := by
    rw [Fintype.card_sigma]
    simp_rw [hconstant _ a₀]
    simp
  rw [expect_finiteUniform, hcard, Nat.cast_mul]
  simp_rw [expect_finiteUniform, hconstant _ a₀]
  rw [Fintype.sum_sigma, ← Finset.sum_div, div_div]
  congr 1
  ring

lemma pmf_eq_of_expect_eq (p q : PMF A)
    (h : ∀ F : A → ℝ, expect p F = expect q F) : p = q := by
  apply PMF.ext
  intro a
  apply (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp
  have hi := h (fun x => if x = a then (1 : ℝ) else 0)
  simp only [expect_eq_value] at hi
  change ((p.map id) a).toReal = ((q.map id) a).toReal at hi
  simpa only [PMF.map_id] using hi

lemma finiteUniform_map_of_constant_fibre {B : Type v} [Fintype B]
    (f : A → B) (hA : 0 < Fintype.card A) (hB : 0 < Fintype.card B)
    (hpos : ∀ b, 0 < Fintype.card {a // f a = b})
    (hconstant : ∀ b b', Fintype.card {a // f a = b} = Fintype.card {a // f a = b'}) :
    (finiteUniform A hA).map f = finiteUniform B hB := by
  apply pmf_eq_of_expect_eq
  intro F
  rw [expect_map]
  let e := Equiv.sigmaFiberEquiv f
  have hSigma : 0 < Fintype.card (Σ b, {a // f a = b}) := by
    rw [Fintype.card_congr e]
    exact hA
  rw [expect_finiteUniform_equiv e hSigma hA (fun a => F (f a))]
  rw [expect_finiteUniform_sigma hB hpos hconstant]
  congr 1
  funext b
  have hfun : (fun a : {a // f a = b} => F (f (e ⟨b,a⟩))) = (fun _ => F b) := by
    funext a
    exact congrArg F a.property
  rw [hfun, expect_const]

end
end HadwigerConstant.Probability
