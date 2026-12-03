import HadwigerConstant.Districts.WeightedExtraction
import HadwigerConstant.Districts.ConsequencesParameters
import HadwigerConstant.Graph.HighMinimumDegree
import HadwigerConstant.Graph.InducedFlatten

/-! # The small high-degree induced graph preceding districts and junctions -/

set_option autoImplicit false
namespace HadwigerConstant.Districts
open Graph
open scoped Classical
open Arithmetic.DistrictParameters
universe u

/-- The shared first part of8.4 and8.5, including actual greedy core,
weighted contraction, and recovery of an induced graph in the ambient graph. -/
theorem small_dense_from_list (hNP : Deletion.NorinPostleStatement.{u})
    (hWood : WoodExtremalStatement.{u})
    {V : Type u} [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hlarge : Real.exp 740 ≤ (t : ℝ)) (district : Bool)
    (hno : ¬ HasCliqueMinor G t)
    (hchi : (if district then 52 else 30) * t < listChromaticNumber G) :
    ∃ F : Finset V, F.Nonempty ∧ (F.card : ℝ) < (10 : ℝ) ^ 16 * t * Real.log t ∧
      parameterA district * t - 1 < ((G.induce (F : Set V)).minDegree : ℝ) := by
  let beta : ℕ := if district then 26 else 15
  have hbeta : (beta : ℝ) = parameterBeta district := by cases district <;> norm_num [beta, parameterBeta]
  have hbpos : 0 < beta := by cases district <;> norm_num [beta]
  obtain ⟨ht, hlog⟩ := large_t_domain hlarge
  have htpos : 0 < t := by omega
  have htR : (0 : ℝ) < t := by exact_mod_cast htpos
  have hcorechi : 2 * beta * t < listChromaticNumber G := by
    cases district <;> simpa only [beta, Bool.false_eq_true, ite_false, ite_true] using hchi
  obtain ⟨A, hA, hdegree⟩ := exists_induced_minDegree (G := G) (2 * beta * t) (Nat.succ_le_iff.mpr (by positivity)) hcorechi
  letI : Nonempty (A : Set V) := hA.to_subtype
  have hdense : (beta : ℝ) * t ≤ density (G.induce (A : Set V)) := by
    have h := density_of_minDegree (G := G.induce (A : Set V)) ((2 * beta * t : ℕ) : ℝ)
      (by exact_mod_cast hdegree)
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at h
    nlinarith
  have hnoA : ¬ HasCliqueMinor (G.induce (A : Set V)) t := fun hm =>
    hno ((MinorModel.ofInjectiveHom (SimpleGraph.Embedding.induce (G := G) (A : Set V)).toHom
      Subtype.val_injective).hasCliqueMinor hm)
  obtain ⟨heta, herr, hempty, hweight⟩ := extraction_hypotheses district hlog
  have hweight' : (10 : ℝ) ^ 16 * Real.log t < parameterA district * (parameterA district - 1) * t := by
    simpa only [Real.exp_log htR] using hweight
  obtain ⟨B, hB, hcard, hmindeg⟩ := Weighted.extraction hNP hWood (G.induce (A : Set V))
    t beta (by omega) hbpos (parameterA district) ((10 : ℝ) ^ 16) (parameter_domains district).1
    (by positivity) (by simpa only [hbeta, extractionEta] using heta)
    (by simpa only [hbeta, extractionEta] using herr)
    (by simpa only [hbeta, extractionEta] using hempty) hweight' hnoA hdense
  refine ⟨flatSet A B, flatSet_nonempty A B hB, ?_, ?_⟩
  · rwa [flatSet_card]
  · have heq : ((G.induce (A : Set V)).induce (B : Set (A : Set V))).minDegree =
        (G.induce (flatSet A B : Set V)).minDegree := by
      convert minDegree_iso (flattenIso G A B) using 1
    have hnormal : parameterA district * t - 1 <
        (((G.induce (A : Set V)).induce (B : Set (A : Set V))).minDegree : ℝ) := by
      convert hmindeg using 1
      congr 2
    rw [heq] at hnormal
    exact hnormal

end HadwigerConstant.Districts
