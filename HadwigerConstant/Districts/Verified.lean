import HadwigerConstant.Districts.WeightedExtraction
import HadwigerConstant.Districts.District
import HadwigerConstant.Districts.Junction
import HadwigerConstant.NorinPostle.Result
import HadwigerConstant.NorinSteiner.ThomasWollanBridge
import HadwigerConstant.WoodExtremal.Result

/-!
# The unconditional district and junction extraction theorems

These are exactly the proved weighted-contraction, district and junction
constructions. Their cited extremal and linkage hypotheses are now
discharged by checked theorems. All original graph hypotheses remain.
-/

namespace HadwigerConstant.Districts
open Graph
open scoped Classical
universe u

/-- Complete paper Lemma8.2, with the original full parameter range. -/
theorem extraction_verified {V : Type u} [Fintype V] (G : SimpleGraph V)
    (t beta : ℕ) (ht : 3 ≤ t) (hbeta : 0 < beta) (a M : ℝ) (ha : 2 < a) (hM : 0 < M)
    (heta : 0 < (beta : ℝ) * (1 - 2 / a) - a)
    (herror : a * 6400 * Real.sqrt (2 * beta / M) + 2 * a * beta / (M * Real.log t) ≤
      ((beta : ℝ) * (1 - 2 / a) - a) / 2)
    (hempty : 60 * beta / (M * Real.sqrt (Real.log t)) < ((beta : ℝ) * (1 - 2 / a) - a) / 2)
    (hweight : M * Real.log t < a * (a - 1) * t)
    (hno : ¬ HasCliqueMinor G t) (hdensity : (beta : ℝ) * t ≤ density G) :
    ∃ F : Finset V, F.Nonempty ∧ (F.card : ℝ) < M * t * Real.log t ∧
      a * t - 1 < ((G.induce (F : Set V)).minDegree : ℝ) :=
  Weighted.extraction.{u} Deletion.norinPostle_verified woodExtremal_verified
    G t beta ht hbeta a M ha hM heta herror hempty hweight hno hdensity

/-- Complete paper Lemma8.4. -/
theorem district_verified {V : Type u} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hlarge : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hchi : 52 * t < listChromaticNumber G) :
    ∃ D : Finset V, D.Nonempty ∧
      VertexConnected (G.induce (D : Set V)) ⌈(201 / 100 : ℝ) * t⌉₊ ∧
      (104 / 10 : ℝ) * t * D.card < (edgeCount (G.induce (D : Set V)) : ℝ) ∧
      (D.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t ∧
      (10 : ℝ) ^ 16 * t * Real.log t < (t : ℝ) ^ (53 / 50 : ℝ) :=
  district.{u} Deletion.norinPostle_verified woodExtremal_verified
    G t hlarge hno hchi

/-- Complete paper Lemma8.5. -/
theorem junction_verified {V : Type u} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hlarge : Real.exp 740 ≤ (t : ℝ)) (hno : ¬ HasCliqueMinor G t)
    (hchi : 30 * t < listChromaticNumber G) :
    ∃ J : Finset V, J.Nonempty ∧ Linked (G.induce (J : Set V)) t ∧
      (627 / 100 : ℝ) * t < ((G.induce (J : Set V)).minDegree : ℝ) ∧
      (6 : ℝ) * t < J.card ∧ (J.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t ∧
      (10 : ℝ) ^ 16 * t * Real.log t < (t : ℝ) ^ (53 / 50 : ℝ) :=
  junction.{u} Deletion.norinPostle_verified woodExtremal_verified NorinSteiner.thomasWollanStatement
    G t hlarge hno hchi

end HadwigerConstant.Districts
