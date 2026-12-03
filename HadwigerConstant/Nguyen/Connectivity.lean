import HadwigerConstant.Nguyen.SeparationTools
import HadwigerConstant.Nguyen.UncolouredDegree
import HadwigerConstant.Extraction.Merge

/-!
# Connectivity of minimally inextensible induced graphs

This is Nguyen Lemma3.2 at the exact palette threshold3k−1. The two actual
colourings agree on the actual separator, retain all prescribed old colours
and avoid all old forbidden colours. The proof uses no list-extraction loss.
-/

namespace HadwigerConstant.Nguyen

open Graph Extraction
open scoped Classical

noncomputable section

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {C : Finset ℕ} {U : Finset V}

/-- Nguyen Lemma3.2: every minimally inextensible induced domain is
(k+1)-connected and has the exact additional order lower bound. -/
theorem minimallyInextensible_connected (k : ℕ) (hk : 1 ≤ k) (hC : 3 * k - 1 ≤ C.card)
    (hmin : MinimallyInextensible G C k U) :
    VertexConnected (G.induce (U : Set V)) (k + 1) ∧ C.card - k + 1 < U.card := by
  obtain ⟨T, hT, hgood⟩ := exists_good_template k hk hC hmin.1
  have hCk : k ≤ C.card := by omega
  have horder := minimal_order_gt T k hCk hT hgood hmin
  refine ⟨?_, horder⟩
  by_contra hnot
  obtain ⟨S₀, hcut₀⟩ := exists_vertexSplit U (k + 1) (by omega) hnot
  obtain ⟨S, hcutEq, hlight⟩ := choose_strict_light_right S₀ T k hT
  have hcut : S.cut.card ≤ k := by rw [hcutEq]; omega
  let D := (S.left ∪ S.cut) ∪ T.precoloured
  have hDU : D ⊂ U := first_domain_proper S T k hT hgood hmin hcut
  obtain ⟨g₁, hg₁⟩ := T.respects_on_proper_restriction k hT hmin D hDU
  have hSD : T.precoloured ⊆ D := Finset.subset_union_right
  have hleftD : S.left ∪ S.cut ⊆ D := Finset.subset_union_left
  have hg₁S (v : V) (hv : v ∈ T.precoloured) : g₁ v = T.colour v :=
    hg₁.2.1 v (Finset.mem_inter.mpr ⟨hv, hSD hv⟩)
  let U₂ := S.right ∪ S.cut
  let A₂ := S.cut ∪ (T.precoloured ∩ S.right)
  have hU₂U : U₂ ⊆ U := Finset.union_subset S.right_subset S.cut_subset
  have hU₂proper : U₂ ⊂ U := Finset.ssubset_iff_subset_ne.mpr
    ⟨hU₂U, fun h => (ne_of_lt S.side_card_lt.2) (congrArg Finset.card h)⟩
  have hA₂U₂ : A₂ ⊆ U₂ := Finset.union_subset Finset.subset_union_right
    (Finset.inter_subset_right.trans Finset.subset_union_left)
  have hA₂D : A₂ ⊆ D := Finset.union_subset
    (Finset.subset_union_right.trans hleftD) (Finset.inter_subset_left.trans hSD)
  let T₂ : Template G C U₂ :=
    { precoloured := A₂
      precoloured_subset := hA₂U₂
      colour := g₁
      proper := hg₁.1.restrict hA₂D
      forbidden := T.forbidden
      forbidden_subset := by
        intro v hv
        obtain ⟨hvU₂, hvA₂⟩ := Finset.mem_sdiff.mp hv
        have hvR : v ∈ S.right := by
          rcases Finset.mem_union.mp hvU₂ with hvR | hvX
          · exact hvR
          · exact (hvA₂ (Finset.mem_union_left _ hvX)).elim
        have hvS : v ∉ T.precoloured := fun h =>
          hvA₂ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hvR⟩))
        exact T.forbidden_subset v (Finset.mem_sdiff.mpr ⟨hU₂U hvU₂, hvS⟩) }
  have hcost₂ : T₂.cost k < 2 * k ^ 2 := by
    change Extraction.cost k A₂ T.forbidden U₂ < _
    rw [second_cost_eq S T.precoloured T.forbidden k]
    have hmul := Nat.mul_le_mul_left k hcut
    nlinarith
  have hforbid₂ : ∀ v ∈ U₂ \ T₂.precoloured, (T₂.forbidden v).card ≤ k := by
    intro v hv
    obtain ⟨hvU₂, hvA₂⟩ := Finset.mem_sdiff.mp hv
    have hvR : v ∈ S.right := by
      rcases Finset.mem_union.mp hvU₂ with hvR | hvX
      · exact hvR
      · exact (hvA₂ (Finset.mem_union_left _ hvX)).elim
    have hvS : v ∉ T.precoloured := fun h =>
      hvA₂ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hvR⟩))
    exact hT.2.1 v (Finset.mem_sdiff.mpr ⟨hU₂U hvU₂, hvS⟩)
  obtain ⟨g₂, hg₂⟩ := respects_of_not_inextensible k T₂ (hmin.2 U₂ hU₂proper) hcost₂ hforbid₂
  have hagree (v : V) (hv : v ∈ S.cut) : g₁ v = g₂ v :=
    (hg₂.2.1 v (Finset.mem_union_left _ hv)).symm
  obtain ⟨g, hg, hleft, hright⟩ := merge_split S g₁ g₂ (hg₁.1.restrict hleftD) hg₂.1 hagree
  have hsides (v : V) (hv : v ∈ U) : v ∈ S.left ∪ S.cut ∨ v ∈ S.right := by
    rcases (S.mem_iff v).mp hv with hL | hR | hX
    · exact Or.inl (Finset.mem_union_left _ hL)
    · exact Or.inr hR
    · exact Or.inl (Finset.mem_union_right _ hX)
  apply hT.2.2
  refine ⟨g, hg, ?_, ?_⟩
  · intro v hv
    rcases hsides v (T.precoloured_subset hv) with hvL | hvR
    · exact (hleft v hvL).trans (hg₁S v hv)
    · exact (hright v (Finset.mem_union_left _ hvR)).trans
        ((hg₂.2.1 v (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvR⟩))).trans (hg₁S v hv))
  · intro v hv
    obtain ⟨hvU, hvS⟩ := Finset.mem_sdiff.mp hv
    rcases hsides v hvU with hvL | hvR
    · rw [hleft v hvL]
      exact hg₁.2.2 v (Finset.mem_sdiff.mpr ⟨hleftD hvL,
        fun h => hvS (Finset.mem_inter.mp h).1⟩)
    · have hvnotX : v ∉ S.cut := Finset.disjoint_left.mp S.disjoint_rc hvR
      rw [hright v (Finset.mem_union_left _ hvR)]
      exact hg₂.2.2 v (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hvR, by
        intro h
        rcases Finset.mem_union.mp h with hvX | hvSR
        · exact hvnotX hvX
        · exact hvS (Finset.mem_inter.mp hvSR).1⟩)

end

end HadwigerConstant.Nguyen
