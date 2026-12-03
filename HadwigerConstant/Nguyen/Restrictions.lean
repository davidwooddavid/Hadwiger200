import HadwigerConstant.Nguyen.Promotion

/-!
# Extensibility on proper induced domains

The minimality arguments in Nguyen Section3 use the exact restricted
forbidden sets and strict cost. These basic consequences retain all original
precolours and supply actual respecting colourings on each proper domain.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

/-- On an extensible domain, every admissible strict-cost template has an
actual respecting colouring. -/
theorem respects_of_not_inextensible (k : ℕ) (T : Template G C U)
    (hnot : ¬ Inextensible G C k U) (hcost : T.cost k < 2 * k ^ 2)
    (hbound : ∀ v ∈ U \ T.precoloured, (T.forbidden v).card ≤ k) :
    ∃ g : V → ℕ, T.Respects g := by
  by_contra hn
  exact hnot ⟨T, hcost, hbound, hn⟩

namespace Template

/-- Restriction inherits the forbidden-size bound without enlarging any forbidden set. -/
theorem forbidden_bound_restrict (T : Template G C U) (k : ℕ)
    (hbound : ∀ v ∈ U \ T.precoloured, (T.forbidden v).card ≤ k)
    (W : Finset V) (hWU : W ⊆ U) :
    ∀ v ∈ W \ (T.restrict W hWU).precoloured,
      ((T.restrict W hWU).forbidden v).card ≤ k := by
  intro v hv
  obtain ⟨hvW, hvS⟩ := Finset.mem_sdiff.mp hv
  apply hbound v
  exact Finset.mem_sdiff.mpr ⟨hWU hvW, fun h => hvS (Finset.mem_inter.mpr ⟨h, hvW⟩)⟩

/-- Any genuine inextensibility witness has an uncoloured vertex. -/
theorem uncoloured_nonempty (T : Template G C U) (k : ℕ) (hT : T.Witness k) :
    (U \ T.precoloured).Nonempty := by
  by_contra hn
  have hUS : U ⊆ T.precoloured := by
    intro v hv
    by_contra hvS
    exact hn ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvS⟩⟩
  apply hT.2.2
  refine ⟨T.colour, T.proper.restrict hUS, ?_, ?_⟩
  · intro v _
    exact rfl
  · intro v hv
    exact (hn ⟨v, hv⟩).elim

/-- Minimality supplies the actual respecting colouring of every proper
restriction of a fixed witness. -/
theorem respects_on_proper_restriction (T : Template G C U) (k : ℕ)
    (hT : T.Witness k) (hmin : MinimallyInextensible G C k U)
    (W : Finset V) (hWU : W ⊂ U) :
    ∃ g : V → ℕ, (T.restrict W hWU.subset).Respects g := by
  apply respects_of_not_inextensible k _ (hmin.2 W hWU)
    ((T.cost_restrict_le W hWU.subset k).trans_lt hT.1)
  exact T.forbidden_bound_restrict k hT.2.1 W hWU.subset

end Template

end

end HadwigerConstant.Nguyen
