import HadwigerConstant.SmallGraphs.Binning

/-! # Colouring from the actual independent sets attached to a batch -/

namespace HadwigerConstant.SmallGraphs
open Graph
noncomputable section
universe u v w z

/-- Every vertex is in an eligible independent sample. Choosing a corresponding
list colour gives a proper colouring whose colours map into this exact batch. -/
theorem colouring_of_eligible_independent_cover
    {V : Type u} {C : Type v} {B : Type w} {K : Type z}
    (G : SimpleGraph V) (L : V → Finset C) (f : C → B) (e : K ↪ B)
    (I : K → Set V) (hI : ∀ k, G.IsIndepSet (I k))
    (hcover : ∀ v, ∃ k, v ∈ I k ∧ ∃ c ∈ L v, f c = e k) :
    ∃ c : G.Coloring C, ∀ v, c v ∈ L v ∧ ∃ k, f (c v) = e k := by
  choose k hmem colour hL hbin using hcover
  let c : V → C := colour
  have hproper : ∀ ⦃v w⦄, G.Adj v w → c v ≠ c w := by
    intro v w hvw heq
    have hk : k v = k w := e.injective (by
      calc
        e (k v) = f (c v) := (hbin v).symm
        _ = f (c w) := congrArg f heq
        _ = e (k w) := hbin w)
    have hw : w ∈ I (k v) := hk.symm ▸ hmem w
    exact (hI (k v)) (hmem v) hw hvw.ne hvw
  exact ⟨SimpleGraph.Coloring.mk c (fun h => hproper h), fun v => ⟨hL v, k v, hbin v⟩⟩

end
end HadwigerConstant.SmallGraphs
