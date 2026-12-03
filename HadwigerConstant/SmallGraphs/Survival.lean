import HadwigerConstant.SmallGraphs.SurvivingCopyLaw
import HadwigerConstant.Probability.BernoulliProduct

/-!
# The actual single-vertex survival estimate

This proves `sg:survival` from the true independent-set sampling PMF and the
eligible-bin coverage condition. Survival events for different vertices can
be dependent. Only the original independent sample coordinates are used.
-/

namespace HadwigerConstant.SmallGraphs

open Graph Probability
open scoped BigOperators Classical

noncomputable section

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The original full-valued independent sample vector for one copy. -/
def copySampleSets {p : PMF (Finset V)} {N : ℕ} (a : CopySamples p N) : Fin N → Finset V :=
  fun k => (a k).val

omit [DecidableEq V] in
/-- Retaining only the original set values gives their complete independent law. -/
theorem copyLaw_map_sets (p : PMF (Finset V)) (N : ℕ) :
    (copyLaw p N).map copySampleSets = productPMF (fun _ : Fin N => p) := by
  rw [copyLaw]
  change (productPMF (fun _ : Fin N => onSupport p)).map
    (fun a k => Subtype.val (a k)) = _
  rw [productPMF_map_coordinates]
  congr 1
  funext k
  exact onSupport_map_val p

/-- The surviving-set law is the exact image of the original independent
sample sets, without support-valued encoding. -/
theorem survivingCopyLaw_eq (p : PMF (Finset V)) {N : ℕ} (E : Fin N → Finset V) :
    survivingCopyLaw p E = (productPMF (fun _ : Fin N => p)).map (survivingSet E) := by
  rw [← copyLaw_map_sets p N, PMF.map_comp]
  rfl

/-- The number of eligible samples for one vertex in `sg:survival`. -/
def eligibleCount {N : ℕ} (E : Fin N → Finset V) (v : V) : ℕ :=
  (Finset.univ.filter fun k => v ∈ E k).card

/-- Exact single-vertex survival probability, before the exponential bound. -/
theorem survivingCopy_probability_eq (p : PMF (Finset V)) {N : ℕ}
    (E : Fin N → Finset V) (v : V) (s : ℝ)
    (hmarginal : (p.toOuterMeasure {I | v ∈ I}).toReal = s) :
    ((survivingCopyLaw p E).toOuterMeasure {W | v ∈ W}).toReal =
      (1 - s) ^ eligibleCount E v := by
  rw [survivingCopyLaw_eq, PMF.toOuterMeasure_map_apply, ← expect_indicator]
  have hfactor : (fun I : Fin N → Finset V => if I ∈ survivingSet E ⁻¹' {W | v ∈ W} then (1 : ℝ) else 0) =
      (fun I => ∏ k : Fin N, if v ∈ E k ∧ v ∈ I k then (0 : ℝ) else 1) := by
    funext I
    by_cases hv : v ∈ survivingSet E I
    · have hgood := (mem_survivingSet E I v).mp hv
      have hone (k : Fin N) : (if v ∈ E k ∧ v ∈ I k then (0 : ℝ) else 1) = 1 := by
        have hn : ¬ (v ∈ E k ∧ v ∈ I k) := fun h => hgood k h.1 h.2
        simp only [if_neg hn]
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hv, if_true, hone, Finset.prod_const_one]
    · have hbad : ∃ k, v ∈ E k ∧ v ∈ I k := by
        by_contra hn
        apply hv
        apply (mem_survivingSet E I v).mpr
        intro k hk hI
        exact hn ⟨k, hk, hI⟩
      obtain ⟨k, hkE, hkI⟩ := hbad
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hv, if_false]
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hkE, hkI])).symm
  rw [hfactor, expect_productPMF_prod (fun _ : Fin N => p)
    (fun k I => if v ∈ E k ∧ v ∈ I then (0 : ℝ) else 1)]
  have hpoint (k : Fin N) :
      expect p (fun I => if v ∈ E k ∧ v ∈ I then (0 : ℝ) else 1) =
        if v ∈ E k then 1 - s else 1 := by
    by_cases hk : v ∈ E k
    · rw [if_pos hk]
      have he : expect p (fun I => if v ∈ I then (1 : ℝ) else 0) = s := by
        apply Eq.trans _ hmarginal
        refine Eq.trans ?_ (expect_indicator p {I | v ∈ I})
        congr 1
        funext I
        by_cases hv : v ∈ I <;> simp [hv]
      have hf : (fun I : Finset V => if v ∈ E k ∧ v ∈ I then (0 : ℝ) else 1) =
          (fun I => 1 - (if v ∈ I then (1 : ℝ) else 0)) := by
        funext I
        by_cases hv : v ∈ I <;> simp [hk, hv]
      rw [hf, expect_sub, expect_const, he]
    · simp only [hk, false_and, if_false]
      exact expect_const p 1
  simp_rw [hpoint]
  simp [eligibleCount, Finset.prod_ite]

/-- Eligible-bin coverage gives the exponential survival estimate in
paper `sg:survival`, under the actual independent sample law. -/
theorem survivingCopy_probability_le_exp (p : PMF (Finset V)) {N : ℕ}
    (E : Fin N → Finset V) (v : V) (s φ : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (_hφ : 0 < φ)
    (hmarginal : (p.toOuterMeasure {I | v ∈ I}).toReal = s)
    (hcover : (N : ℝ) / φ ≤ eligibleCount E v) :
    ((survivingCopyLaw p E).toOuterMeasure {W | v ∈ W}).toReal ≤ Real.exp (-s * N / φ) := by
  rw [survivingCopy_probability_eq p E v s hmarginal]
  calc
    _ ≤ (Real.exp (-s)) ^ eligibleCount E v := by
      gcongr
      have h := Real.add_one_le_exp (-s)
      linarith
    _ = Real.exp (-(s * (eligibleCount E v : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hcover hs0
      calc
        _ ≤ -(s * ((N : ℝ) / φ)) := neg_le_neg h
        _ = _ := by ring

end

end HadwigerConstant.SmallGraphs
