import HadwigerConstant.SmallGraphs.ColourStages
import HadwigerConstant.ReedSeymour.Bound

/-!
# The complete small-graph list-colouring theorem

This is paper Proposition `sg:small`. The proof shrinks the original lists,
uses their actual common finite palette, assigns that palette to the disjoint
stage and cleanup bins, and applies the verified finite sequence of thinning
steps and final sampling. The constant is exactly 18.627.
-/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphBins Arithmetic.SmallGraphCoefficient
open Arithmetic.SmallGraphStageParameters
open scoped BigOperators Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V]

/-- Paper sg:small with the equivalent positive/logarithmic form of t>=exp740. -/
theorem small_graph_choosable_of_log (G : SimpleGraph V) {t : ℕ}
    (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ))
    (hhad : hadwigerNumber G < t)
    (hcard : (Fintype.card V : ℝ) ≤ (t : ℝ)^(6/5 : ℝ)) :
    Choosable G (Nat.ceil (smallGraphL*t)) := by
  apply (choosable_iff_exact _).mpr
  intro L hL
  let palette : Finset ℕ := Finset.univ.biUnion L
  have inPalette {v : V} {c : ℕ} (hc : c ∈ L v) : c ∈ palette :=
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hc⟩
  let embed (v : V) : (L v) ↪ palette :=
    ⟨(fun c => ⟨c.val, inPalette c.property⟩),
      (by intro c d h; exact Subtype.ext (congrArg (fun x : palette => x.val) h))⟩
  let lists (v : V) : Finset palette := (L v).attach.map (embed v)
  have hsize (v : V) : (lists v).card = Nat.ceil (smallGraphL*(t : ℝ)) := by
    simpa only [lists, Finset.card_map, Finset.card_attach] using hL v
  have hlow (v : V) : smallGraphL*(t : ℝ) ≤ ((lists v).card : ℝ) := by
    rw [hsize]
    exact Nat.le_ceil _
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hupper (v : V) : ((lists v).card : ℝ) ≤ (smallGraphL+1)*(t : ℝ) := by
    rw [hsize]
    have hround := (Nat.ceil_lt_add_one (show 0 ≤ smallGraphL*(t : ℝ) by
      norm_num [smallGraphL])).le
    nlinarith
  obtain ⟨M, hM3, hMt, hretained, hfinal⟩ := exists_stage_schedule ht hu
  obtain ⟨hB, hBbound, hbatches, hg⟩ := smallGraphBatch_budgets ht hu hM3 hMt hretained
  obtain ⟨f, hf⟩ := exists_actual_eligible_bin_assignment ht hu hcard hbatches hB hBbound
    lists hlow hupper (smallGraphBatch (M := M) (t := t)) hg
  have hχ : fractionalChromaticNumber G ≤ stageR 0 (t : ℝ) := by
    have hRS := fractionalChromaticNumber_le_two_mul_hadwigerNumber G
    have hh : (hadwigerNumber G : ℝ) ≤ t := by exact_mod_cast hhad.le
    norm_num [stageR]
    linarith
  obtain ⟨c, hc⟩ := colour_remaining_stages M t ht hu hretained hfinal f 0 (Nat.zero_le _)
    V G lists hcard hhad hχ hf
  have hOriginal (v : V) : (c v).val ∈ L v := by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hc v).1
    have he : a.val = (c v).val := congrArg (fun x : palette => x.val) ha
    exact he ▸ a.property
  refine ⟨SimpleGraph.Coloring.mk (fun v => (c v).val) ?_, hOriginal⟩
  intro v w hvw heq
  exact c.valid hvw (Subtype.ext heq)

/-- Paper Proposition sg:small, with its literal threshold and coefficient. -/
theorem small_graph_choosable (G : SimpleGraph V) {t : ℕ}
    (hlarge : Real.exp 740 ≤ (t : ℝ)) (hhad : hadwigerNumber G < t)
    (hcard : (Fintype.card V : ℝ) ≤ (t : ℝ)^(6/5 : ℝ)) :
    Choosable G (Nat.ceil ((18627/1000 : ℝ)*t)) := by
  have ht : 0 < (t : ℝ) := (Real.exp_pos 740).trans_le hlarge
  have hu : 740 ≤ Real.log (t : ℝ) := (Real.le_log_iff_exp_le ht).mpr hlarge
  exact small_graph_choosable_of_log G ht hu hhad hcard

end
end HadwigerConstant.SmallGraphs
