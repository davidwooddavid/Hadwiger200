import HadwigerConstant.Nguyen.PrecolouredDegree
import HadwigerConstant.Extraction.SecondSide

/-!
# The strict-cost split in Nguyen's connectivity proof

A minimal inextensible graph has a light open side of cost<k². The actual
precoloured-neighbour bound ensures that side contains an uncoloured vertex,
so adjoining every old precolour to the opposite side is still a proper
induced domain.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

/-- Strict2k² total cost supplies a side of strictly less than k² cost. -/
theorem choose_strict_light_right (S : VertexSplit G U) (T : Template G C U) (k : ℕ)
    (hT : T.Witness k) :
    ∃ S' : VertexSplit G U, S'.cut = S.cut ∧
      Extraction.cost k T.precoloured T.forbidden S'.right < k ^ 2 := by
  by_cases h : Extraction.cost k T.precoloured T.forbidden S.right < k ^ 2
  · exact ⟨S, rfl, h⟩
  · refine ⟨S.swap, rfl, ?_⟩
    change Extraction.cost k T.precoloured T.forbidden S.left < k ^ 2
    have hs := S.cost_sum k T.precoloured T.forbidden
    have hb := hT.1
    change Extraction.cost k T.precoloured T.forbidden U < 2 * k ^ 2 at hb
    omega

/-- An open side across a cut of at most k vertices cannot consist only
of old precoloured vertices in a minimal inextensible graph. -/
theorem right_not_subset_precoloured (S : VertexSplit G U) (T : Template G C U) (k : ℕ)
    (hT : T.Witness k) (hgood : T.Good k) (hmin : MinimallyInextensible G C k U)
    (hcut : S.cut.card ≤ k) : ¬ S.right ⊆ T.precoloured := by
  intro hsubset
  obtain ⟨v, hv⟩ := S.right_nonempty
  have hvS := hsubset hv
  have hNsubset : T.releasedNeighbours v ⊆ S.cut := by
    intro w hw
    obtain ⟨hwout, hAdj⟩ := Finset.mem_filter.mp hw
    obtain ⟨hwU, hwS⟩ := Finset.mem_sdiff.mp hwout
    rcases (S.mem_iff w).mp hwU with hwL | hwR | hwX
    · exact (S.no_cross w hwL v hv hAdj.symm).elim
    · exact (hwS (hsubset hwR)).elim
    · exact hwX
  have hcard := (Finset.card_le_card hNsubset).trans hcut
  have hlarge := precoloured_uncoloured_degree_gt T k hT hgood hmin v hvS
  omega

/-- The first colouring domain from Nguyen Lemma3.2 is a genuine proper
induced subset and still contains every original precolour. -/
theorem first_domain_proper (S : VertexSplit G U) (T : Template G C U) (k : ℕ)
    (hT : T.Witness k) (hgood : T.Good k) (hmin : MinimallyInextensible G C k U)
    (hcut : S.cut.card ≤ k) : (S.left ∪ S.cut) ∪ T.precoloured ⊂ U := by
  have hnot := right_not_subset_precoloured S T k hT hgood hmin hcut
  obtain ⟨v, hvR, hvS⟩ := Finset.not_subset.mp hnot
  have hsubset : (S.left ∪ S.cut) ∪ T.precoloured ⊆ U :=
    Finset.union_subset (Finset.union_subset S.left_subset S.cut_subset) T.precoloured_subset
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsubset, ?_⟩
  intro heq
  have hvD : v ∈ (S.left ∪ S.cut) ∪ T.precoloured := heq.symm ▸ S.right_subset hvR
  rcases Finset.mem_union.mp hvD with hvD | hvD
  · rcases Finset.mem_union.mp hvD with hvL | hvX
    · exact Finset.disjoint_left.mp S.disjoint_lr hvL hvR
    · exact Finset.disjoint_left.mp S.disjoint_rc hvR hvX
  · exact hvS hvD

end

end HadwigerConstant.Nguyen
