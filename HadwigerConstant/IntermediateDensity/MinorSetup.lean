import HadwigerConstant.BollobasThomason.Result

/-!
# The actual controlled-order minor at density90t

The checked Bollobas--Thomason construction gives the literal graph used
for the random partition. Positive density rules out the null graph,
and the minimum-degree bound also forces its order to be at least27t.
-/

namespace HadwigerConstant.IntermediateDensity
open Graph BollobasThomason
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

theorem exists_intermediate_minor (G : SimpleGraph V) (t : ℕ) (ht : 1 ≤ t)
    (hd : 90*(t : ℝ) ≤ density G) :
    ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W),
      Nonempty (MinorModel G H) ∧ Nonempty W ∧
      27*(t : ℝ) ≤ Fintype.card W ∧ (Fintype.card W : ℝ) ≤ 90*t+2 ∧
      ∀ v, ((Fintype.card W : ℝ)+27*t-2)/2 ≤ (H.degree v : ℝ) := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨W,instW,H,hM,hcard,hmargin⟩ := controlled_minor G (90*(t : ℝ)) (by linarith) hd
  letI : Fintype W := instW
  have hmargin' : (Fintype.card W : ℝ)+27*t-2 ≤ 2*(H.minDegree : ℝ) := by
    convert hmargin using 1; ring
  have hW : Nonempty W := by
    by_contra hn
    letI : IsEmpty W := not_nonempty_iff.mp hn
    have hzero : H.minDegree = 0 := by simp
    rw [hzero] at hmargin'
    simp only [Nat.cast_zero, mul_zero] at hmargin'
    linarith
  letI : Nonempty W := hW
  have hmin : H.minDegree+1 ≤ Fintype.card W := by
    have hh := H.minDegree_lt_card
    omega
  have hminR : (H.minDegree : ℝ)+1 ≤ Fintype.card W := by exact_mod_cast hmin
  refine ⟨W,instW,H,hM,hW,by linarith,hcard,?_⟩
  intro v
  have hh : (H.minDegree : ℝ) ≤ H.degree v := by exact_mod_cast H.minDegree_le_degree v
  linarith

end
end HadwigerConstant.IntermediateDensity
