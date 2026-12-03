import HadwigerConstant.Knitting.LRYReplacement

/-!
# One omitted common neighbour and two valid LRY exchanges

The eligible-edge graph remembers that every edge at the added vertex
ends at an eligible neighbour. Replacing that added vertex by any other
vertex adjacent to the whole eligible set preserves connectedness.
The actual forest minimum then prunes without losing any vertex. Thus
the same omitted nonterminal works for both common-neighbour exchanges.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open scoped Classical
universe u v
variable {V : Type u} [Fintype V] {I : Type v} {G : SimpleGraph V} {groups : I → Finset V}

namespace LRY

/-- Move the added vertex in the actual eligible-edge connected support. -/
theorem eligible_replacement_connected (A N : Finset V) (u v w : V)
    (hu : u ∉ A) (hv : v ∉ A) (hw : w ∈ A)
    (hN : N ⊆ G.neighborFinset v)
    (hconn : ((eligibleGraph G u N).induce (((insert u A).erase w : Finset V) : Set V)).Connected) :
    (G.induce (((insert v A).erase w : Finset V) : Set V)).Connected := by
  let X := (insert u A).erase w
  let Y := (insert v A).erase w
  have huw : u ≠ w := fun h => hu (h ▸ hw)
  have hvw : v ≠ w := fun h => hv (h ▸ hw)
  let f : ((eligibleGraph G u N).induce (X : Set V)) →g G.induce (Y : Set V) :=
    { toFun := fun x => ⟨if x.val = u then v else x.val, by
        by_cases hx : x.val = u
        · simp only [if_pos hx]
          exact Finset.mem_erase.mpr ⟨hvw, Finset.mem_insert_self _ _⟩
        · simp only [if_neg hx]
          obtain ⟨hxw, hxA⟩ := Finset.mem_erase.mp x.property
          rcases Finset.mem_insert.mp hxA with hxu | hxA
          · exact (hx hxu).elim
          · exact Finset.mem_erase.mpr ⟨hxw, Finset.mem_insert_of_mem hxA⟩⟩
      map_rel' := by
        intro x y hxy
        change G.Adj (if x.val = u then v else x.val) (if y.val = u then v else y.val)
        by_cases hx : x.val = u
        · have hy : y.val ≠ u := by intro h; exact hxy.1.ne (hx.trans h.symm)
          simp only [if_pos hx, if_neg hy]
          exact (G.mem_neighborFinset v y.val).mp (hN (hxy.2.1 hx))
        · by_cases hy : y.val = u
          · simp only [if_neg hx, if_pos hy]
            exact ((G.mem_neighborFinset v x.val).mp (hN (hxy.2.2 hy))).symm
          · rw [if_neg hx, if_neg hy]
            exact hxy.1 }
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : y.val = v
    · have huX : u ∈ X := Finset.mem_erase.mpr ⟨huw, Finset.mem_insert_self _ _⟩
      refine ⟨⟨u, huX⟩, ?_⟩
      apply Subtype.ext
      change (if u = u then v else u) = y.val
      rw [if_pos rfl]
      exact hy.symm
    · obtain ⟨hyw, hyA⟩ := Finset.mem_erase.mp y.property
      have hyA' : y.val ∈ A := (Finset.mem_insert.mp hyA).resolve_left hy
      have hyu : y.val ≠ u := fun h => hu (h ▸ hyA')
      have hyX : y.val ∈ X := Finset.mem_erase.mpr ⟨hyw, Finset.mem_insert_of_mem hyA'⟩
      refine ⟨⟨y.val, hyX⟩, ?_⟩
      apply Subtype.ext
      change (if y.val = u then v else y.val) = y.val
      exact if_neg hyu
  exact hconn.map f hsurj

end LRY
namespace PartialForest

omit [Fintype V] in
/-- A connected equal-size literal replacement gives another minimum
partial forest with every unaffected component kept exactly. -/
theorem IsMinimum.connected_replacement (F : PartialForest G groups) {bound : ℕ}
    (hF : F.IsMinimum bound) (A : ForestPiece G groups) (hA : A ∈ F.components)
    (u w : V) (hu : u ∉ F.vertices) (hw : w ∈ A.tree.vertices) (hwR : w ∉ A.roots)
    (hconn : (G.induce (((insert u A.tree.vertices).erase w : Finset V) : Set V)).Connected) :
    ∃ F' : PartialForest G groups, F'.IsMinimum bound ∧
      F'.components.card = F.components.card ∧ F'.vertices = (insert u F.vertices).erase w ∧
      ∀ B ∈ F.components, B ≠ A → B ∈ F'.components := by
  let W := (insert u A.tree.vertices).erase w
  have huA : u ∉ A.tree.vertices := fun h => hu (F.component_subset A hA h)
  have hroots : A.roots ⊆ W := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨fun h => hwR (h ▸ hr), Finset.mem_insert_of_mem (A.tree.contains hr)⟩
  obtain ⟨T, hT⟩ := exists_terminalTree A.roots W A.tree.terminal_nonempty hroots hconn
  have hWsize : W.card = A.tree.vertices.card := by
    have hc := Finset.card_erase_add_one (Finset.mem_insert_of_mem hw : w ∈ insert u A.tree.vertices)
    change W.card + 1 = (insert u A.tree.vertices).card at hc
    rw [Finset.card_insert_of_notMem huA] at hc
    omega
  have havoid : ∀ B ∈ F.components, B ≠ A → Disjoint T.vertices B.tree.vertices := by
    intro B hB hBA
    apply Finset.disjoint_left.mpr
    intro r hrT hrB
    have hrW := hT hrT
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hrW) with rfl | hrA
    · exact hu (F.component_subset B hB hrB)
    · exact Finset.disjoint_left.mp (F.disjoint A hA B hB hBA.symm) hrA hrB
  let F' := F.replaceTree A hA T havoid
  have hcount : F'.components.card = F.components.card := F.replaceTree_component_count A hA T havoid
  have hord := F.replaceTree_order A hA T havoid
  change F'.order + A.tree.vertices.card = F.order + T.vertices.card at hord
  have hTcard := Finset.card_le_card hT
  have hle : F'.order ≤ F.order := by omega
  have hsmall : F'.order ≤ bound := hle.trans hF.1
  have hge := (hF.2 F' hsmall).2 hcount.symm
  have heq : F'.order = F.order := by omega
  have hTW : T.vertices = W := Finset.eq_of_subset_of_card_le hT (by omega)
  refine ⟨F', ⟨hsmall, fun H hH => ?_⟩, hcount, ?_, ?_⟩
  · have hmin := hF.2 H hH
    exact ⟨by omega, fun hcomp => by simpa only [heq] using hmin.2 (by omega)⟩
  · rw [F.replaceTree_vertices A hA T havoid, hTW]
    ext r
    have hAF : A.tree.vertices ⊆ F.vertices := F.component_subset A hA
    simp only [W, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro (⟨hrF, hrA⟩ | ⟨hrw, hru | hrA⟩)
      · exact ⟨fun h => hrA (h ▸ hw), Or.inr hrF⟩
      · exact ⟨hrw, Or.inl hru⟩
      · exact ⟨hrw, Or.inr (hAF hrA)⟩
    · rintro ⟨hrw, hru | hrF⟩
      · exact Or.inr ⟨hrw, Or.inl hru⟩
      · by_cases hrA : r ∈ A.tree.vertices
        · exact Or.inr ⟨hrw, Or.inr hrA⟩
        · exact Or.inl ⟨hrF, hrA⟩
  · intro B hB hBA
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBA, hB⟩)

end PartialForest
end HadwigerConstant.Knitting
