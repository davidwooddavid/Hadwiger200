import HadwigerConstant.Nguyen.Restrictions
import HadwigerConstant.Nguyen.PartialExtensions

/-!
# Uncoloured vertices in a minimal inextensible graph

This proves Nguyen Claim3.4 by deleting the actual vertex, using minimality
on that proper induced domain, and choosing a colour outside the actual
neighbour colours and its fewer than k forbidden colours.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

/-- Nguyen Claim3.4, with the exact actual induced degree and the equality
case in the degree comparison retained. -/
theorem uncoloured_degree_gt (T : Template G C U) (k : ℕ) (hC : k ≤ C.card)
    (hT : T.Witness k) (hgood : T.Good k) (hmin : MinimallyInextensible G C k U)
    (v : V) (hv : v ∈ U \ T.precoloured) :
    C.card - k < (U.filter (fun w => G.Adj v w)).card := by
  by_contra hn
  have hdegree : (U.filter (fun w => G.Adj v w)).card ≤ C.card - k := Nat.le_of_not_gt hn
  have hvU := (Finset.mem_sdiff.mp hv).1
  have hvS := (Finset.mem_sdiff.mp hv).2
  have hErase : U.erase v ⊂ U := Finset.erase_ssubset hvU
  obtain ⟨g, hg⟩ := T.respects_on_proper_restriction k hT hmin _ hErase
  have hneighbours : ((U.erase v).filter (fun w => G.Adj v w)).card ≤
      (U.filter (fun w => G.Adj v w)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
  have hsize : (T.forbidden v).card + ((U.erase v).filter (fun w => G.Adj v w)).card < C.card := by
    have hF := hgood v hv
    omega
  obtain ⟨g', hg', hold, hvF⟩ := extend_one_avoiding_neighbours hg.1 v (Finset.notMem_erase v U)
    (T.forbidden v) hsize
  have hrestore : insert v (U.erase v) = U := Finset.insert_erase hvU
  rw [hrestore] at hg'
  apply hT.2.2
  refine ⟨g', hg', ?_, ?_⟩
  · intro w hw
    have hwv : w ≠ v := fun h => hvS (h ▸ hw)
    have hwE : w ∈ U.erase v := Finset.mem_erase.mpr ⟨hwv, T.precoloured_subset hw⟩
    exact (hold w hwE).trans (hg.2.1 w (Finset.mem_inter.mpr ⟨hw, hwE⟩))
  · intro w hw
    by_cases hwv : w = v
    · subst w
      exact hvF
    · have hwE : w ∈ U.erase v := Finset.mem_erase.mpr ⟨hwv, (Finset.mem_sdiff.mp hw).1⟩
      rw [hold w hwE]
      exact hg.2.2 w (Finset.mem_sdiff.mpr ⟨hwE,
        fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mp h).1⟩)

/-- The order conclusion in Nguyen Lemma3.2 follows from the actual
uncoloured-vertex degree bound, including the additive one. -/
theorem minimal_order_gt (T : Template G C U) (k : ℕ) (hC : k ≤ C.card)
    (hT : T.Witness k) (hgood : T.Good k) (hmin : MinimallyInextensible G C k U) :
    C.card - k + 1 < U.card := by
  obtain ⟨v, hv⟩ := T.uncoloured_nonempty k hT
  have hd := uncoloured_degree_gt T k hC hT hgood hmin v hv
  have hsubset : U.filter (fun w => G.Adj v w) ⊆ U.erase v := by
    intro w hw
    obtain ⟨hwU, hAdj⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_erase.mpr ⟨hAdj.ne.symm, hwU⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hv).1] at hcard
  omega

end

end HadwigerConstant.Nguyen
