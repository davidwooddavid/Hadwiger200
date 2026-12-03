import HadwigerConstant.SmallGraphs.Thinning
import HadwigerConstant.SmallGraphs.BinEligibilityCounts
import HadwigerConstant.SmallGraphs.CleanupActual
import HadwigerConstant.SmallGraphs.EligibleCoverColouring
import HadwigerConstant.Graph.MinorTransport

/-!
# Finite thinning followed by cleanup and the actual list colouring

The induction runs backwards through the finite schedule to construct the
colouring. At a thinning step, the vertices removed in that step receive
colours from that step's bins. The inductive colouring of the survivor uses
only later bins. Thus the two colourings have disjoint palettes. This is the
paper's recorded-bin argument, with the records carried by the colours chosen.
-/

namespace HadwigerConstant.SmallGraphs
open Graph Probability Arithmetic.SmallGraphStageParameters
open scoped Classical
noncomputable section
universe u v

/-- A colour is still available if its bin is in this or a later stage, or
in the final cleanup batch. -/
def binAvailableFrom {M t : ℕ} (j : ℕ) : SmallGraphBin M t → Prop
  | Sum.inl ⟨k, _⟩ => j ≤ k.val
  | Sum.inr _ => True

lemma binAvailableFrom_mono {M t j j' : ℕ} (h : j ≤ j') (b : SmallGraphBin M t)
    (hb : binAvailableFrom j' b) : binAvailableFrom j b := by
  cases b with
  | inl b => exact h.trans hb
  | inr b => trivial

/-- All remaining stages can be coloured from their own bins once the common
eligible colour map has been fixed. The induction quantifies over the actual
current vertex type, so each survivor is used as an induced graph unchanged. -/
theorem colour_remaining_stages {C : Type v} (M t : ℕ)
    (ht : 0 < (t : ℝ)) (hu : 740 ≤ Real.log (t : ℝ))
    (hretained : ∀ j < M, (t : ℝ)/(10000*Real.log t) ≤ stageR j t)
    (hfinal : stageR M t < (t : ℝ)/(10000*Real.log t))
    (f : C → SmallGraphBin M t) :
    ∀ j ≤ M, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (L : V → Finset C),
      (Fintype.card V : ℝ) ≤ (t : ℝ)^(6/5 : ℝ) → hadwigerNumber G < t →
      fractionalChromaticNumber G ≤ stageR j t →
      (∀ v b, ((smallGraphBatch (t := t) b).card : ℝ)/1000000 ≤
        occupiedBinCount (L v) (smallGraphBatch b) f) →
      ∃ c : G.Coloring C, ∀ v, c v ∈ L v ∧ binAvailableFrom j (f (c v)) := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
      intro V _ G L hcard _ hχ hcoverage
      let e := cleanupBinEmbedding M t
      let E := eligibleSetsOfBins L f e
      have hcover : ∀ v, ((200*t : ℕ) : ℝ)/1000000 ≤ eligibleCount E v := by
        intro v
        have h := hcoverage v none
        have he := eligibleSetsOfBins_count L f e v
        change (eligibleCount E v : ℝ) = occupiedBinCount (L v) (cleanupBatch M t) f at he
        simpa only [smallGraphBatch, cleanupBatch_card, he] using h
      obtain ⟨I, hI, hAll⟩ := cleanup_actual G ht hu hcard (hχ.trans hfinal.le) E hcover
      have hcover' : ∀ v, ∃ k, v ∈ (I k : Set V) ∧ ∃ c ∈ L v, f c = e k := by
        intro v
        obtain ⟨k, hk⟩ := hAll v
        obtain ⟨hIk, hEk⟩ := Finset.mem_inter.mp hk
        exact ⟨k, hIk, (mem_eligibleSetsOfBins L f e k v).mp hEk⟩
      obtain ⟨c, hc⟩ := colouring_of_eligible_independent_cover G L f e
        (fun k => (I k : Set V)) hI hcover'
      refine ⟨c, ?_⟩
      intro v
      obtain ⟨hv, k, hk⟩ := hc v
      refine ⟨hv, ?_⟩
      rw [hk]
      trivial
  | of_succ j hj ih =>
      intro V _ G L hcard hhad hχ hcoverage
      let jj : Fin M := ⟨j, hj⟩
      let e := thinningBinEmbedding (t := t) jj
      let E := eligibleSetsOfBins L f e
      have hcover : ∀ v, (stageN j (t : ℝ) : ℝ)/1000000 ≤ eligibleCount E v := by
        intro v
        have h := hcoverage v (some jj)
        have he := eligibleSetsOfBins_count L f e v
        change (eligibleCount E v : ℝ) = occupiedBinCount (L v) (thinningBatch jj) f at he
        simpa only [smallGraphBatch, thinningBatch_card, he] using h
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hn1 : (1 : ℝ) ≤ (t : ℝ)^(6/5 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
      obtain ⟨I, hI, hχW⟩ := thinning G ht hu hn1 le_rfl hcard j
        (hretained j hj) hhad hχ E hcover
      let W := survivingSet E I
      have hcardW : (Fintype.card (W : Set V) : ℝ) ≤ (t : ℝ)^(6/5 : ℝ) := by
        have h : Fintype.card (W : Set V) ≤ Fintype.card V :=
          Fintype.card_le_of_injective (fun x : (W : Set V) => x.val)
            (fun _ _ he => Subtype.ext he)
        exact (Nat.cast_le.mpr h).trans hcard
      obtain ⟨cR, hcR⟩ := ih (W : Set V) (G.induce (W : Set V)) (fun x => L x.val)
        hcardW ((hadwigerNumber_induce_le G (W : Set V)).trans_lt hhad) hχW
        (fun v b => hcoverage v.val b)
      let Z := (W : Set V)ᶜ
      have hremoved : ∀ z : Z, ∃ k, z.val ∈ I k ∧ ∃ c ∈ L z.val, f c = e k := by
        intro z
        have hnot : ¬ ∀ k, z.val ∈ E k → z.val ∉ I k := by
          intro hall
          exact z.property ((mem_survivingSet E I z.val).mpr hall)
        push Not at hnot
        obtain ⟨k, hEk, hIk⟩ := hnot
        exact ⟨k, hIk, (mem_eligibleSetsOfBins L f e k z.val).mp hEk⟩
      have hIZ (k) : (G.induce Z).IsIndepSet {z : Z | z.val ∈ I k} := by
        intro x hx y hy hne hxy
        exact (hI k).1 hx hy (fun he => hne (Subtype.ext he)) hxy
      obtain ⟨cZ, hcZ⟩ := colouring_of_eligible_independent_cover (G.induce Z)
        (fun z => L z.val) f e (fun k => {z : Z | z.val ∈ I k}) hIZ hremoved
      have hdisjoint (x : (W : Set V)) (z : Z) : cR x ≠ cZ z := by
        intro heq
        have hfuture := (hcR x).2
        obtain ⟨k, hk⟩ := (hcZ z).2
        rw [heq, hk] at hfuture
        change j+1 ≤ j at hfuture
        omega
      let c (v : V) : C := if hv : v ∈ W then cR ⟨v, hv⟩ else cZ ⟨v, hv⟩
      have hproper : ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w := by
        intro v w hvw heq
        by_cases hv : v ∈ W
        · by_cases hw : w ∈ W
          · apply cR.valid (show (G.induce (W : Set V)).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
            simpa only [c, dif_pos hv, dif_pos hw] using heq
          · apply hdisjoint ⟨v, hv⟩ ⟨w, hw⟩
            simpa only [c, dif_pos hv, dif_neg hw] using heq
        · by_cases hw : w ∈ W
          · apply hdisjoint ⟨w, hw⟩ ⟨v, hv⟩
            simpa only [c, dif_pos hw, dif_neg hv] using heq.symm
          · apply cZ.valid (show (G.induce Z).Adj ⟨v, hv⟩ ⟨w, hw⟩ from hvw)
            simpa only [c, dif_neg hv, dif_neg hw] using heq
      refine ⟨SimpleGraph.Coloring.mk c (fun h => hproper h), ?_⟩
      intro v
      change c v ∈ L v ∧ binAvailableFrom j (f (c v))
      by_cases hv : v ∈ W
      · simp only [c, dif_pos hv]
        exact ⟨(hcR ⟨v, hv⟩).1,
          binAvailableFrom_mono (Nat.le_succ j) _ (hcR ⟨v, hv⟩).2⟩
      · simp only [c, dif_neg hv]
        obtain ⟨hL, k, hk⟩ := hcZ ⟨v, hv⟩
        refine ⟨hL, ?_⟩
        rw [hk]
        exact le_rfl

end
end HadwigerConstant.SmallGraphs
