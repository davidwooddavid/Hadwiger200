import HadwigerConstant.SmallGraphs.BinBatches
import HadwigerConstant.SmallGraphs.Survival

/-! # Translating occupied bins into the exact eligible-set coverage -/

namespace HadwigerConstant.SmallGraphs
open Graph Probability
open scoped Classical
noncomputable section
universe u v w

/-- A vertex is eligible precisely when its list has a colour in that bin. -/
def eligibleSetsOfBins {V : Type u} {C : Type v} {B : Type w}
    [Fintype V] {N : ℕ} (L : V → Finset C) (f : C → B) (e : Fin N → B)
    (k : Fin N) : Finset V := Finset.univ.filter (fun v => ∃ c ∈ L v, f c = e k)

theorem mem_eligibleSetsOfBins {V : Type u} {C : Type v} {B : Type w}
    [Fintype V] {N : ℕ} (L : V → Finset C) (f : C → B) (e : Fin N → B)
    (k : Fin N) (v : V) :
    v ∈ eligibleSetsOfBins L f e k ↔ ∃ c ∈ L v, f c = e k := by
  simp only [eligibleSetsOfBins, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every occupied bin is counted once, so the source coverage hypothesis
is literally the occupied-bin count in that batch. -/
theorem eligibleSetsOfBins_count {V : Type u} {C : Type v} {B : Type w}
    [Fintype V] [DecidableEq B] {N : ℕ} (L : V → Finset C) (f : C → B)
    (e : Fin N ↪ B) (v : V) :
    (eligibleCount (eligibleSetsOfBins L f e) v : ℝ) =
      occupiedBinCount (L v) (Finset.univ.image e) f := by
  let S : Finset (Fin N) := Finset.univ.filter (fun k => ∃ c ∈ L v, f c = e k)
  let T : Finset B := (L v).image f ∩ Finset.univ.image e
  have hcard : S.card = T.card := by
    apply Finset.card_bij (fun k _ => e k)
    · intro k hk
      obtain ⟨c, hc, hce⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨c, hc, hce⟩, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩
    · intro a _ b _ hab
      exact e.injective hab
    · intro b hb
      obtain ⟨hbL, hbB⟩ := Finset.mem_inter.mp hb
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hbB
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hbL
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc, hce⟩, rfl⟩
  have hS : eligibleCount (eligibleSetsOfBins L f e) v = S.card := by
    simp only [eligibleCount, eligibleSetsOfBins, S, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hS]
  change (S.card : ℝ) = (T.card : ℝ)
  exact_mod_cast hcard

/-- The actual injection of one thinning batch into the common bin space. -/
def thinningBinEmbedding {M t : ℕ} (j : Fin M) : Fin (Arithmetic.SmallGraphStageParameters.stageN j t) ↪
    SmallGraphBin M t where
  toFun k := Sum.inl ⟨j, k⟩
  inj' := by intro a b h; simpa using h

/-- The actual injection of the cleanup batch into the common bin space. -/
def cleanupBinEmbedding (M t : ℕ) : Fin (200*t) ↪ SmallGraphBin M t :=
  ⟨Sum.inr, Sum.inr_injective⟩

end
end HadwigerConstant.SmallGraphs
