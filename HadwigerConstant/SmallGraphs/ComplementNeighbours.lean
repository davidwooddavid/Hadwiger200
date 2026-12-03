import HadwigerConstant.SmallGraphs.CutSeparatorDegree

/-! # Fixed neighbour tests give the actual surviving degree -/

namespace HadwigerConstant.SmallGraphs
open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Only the k fixed neighbours are counted. Other surviving neighbours
can only increase the degree in the complement. -/
theorem surviving_neighbours_of_fixed_test (U Gamma : Finset V) (v : V) (k : ℕ) (eta : ℝ)
    (hGamma : Gamma.card = k) (hAdj : ∀ x ∈ Gamma, G.Adj v x)
    (hTest : ((Gamma ∩ U).card : ℝ) ≤ (1 - eta) * k) :
    eta * k ≤ ((outsideNeighbours G U v).card : ℝ) := by
  have hsub : Gamma \ U ⊆ outsideNeighbours G U v := by
    intro x hx
    obtain ⟨hxG, hxU⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩, hAdj x hxG⟩
  have hc := Finset.card_sdiff_add_card_inter Gamma U
  rw [hGamma] at hc
  have hcR : ((Gamma \ U).card : ℝ) + (Gamma ∩ U).card = k := by exact_mod_cast hc
  have hs : ((Gamma \ U).card : ℝ) ≤ (outsideNeighbours G U v).card := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

end
end HadwigerConstant.SmallGraphs
