import HadwigerConstant.Graph.VertexDeletionConnectivity
import HadwigerConstant.Graph.RealParameters

/-! # A connected spare core keeps every surviving root attached -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u v
variable {I : Type u} {J : Type v} [Fintype I] [Fintype J]
variable {H : SimpleGraph (I ⊕ J)} {k : ℕ}

/-- This is the final connectivity argument in paper10.2. After fewer
than k deletions, the spare core is connected and every surviving root
retains a neighbour in that same core. -/
theorem connected_of_spare_core
    (hCore : VertexConnected (H.comap Sum.inr) k)
    (hRoot : ∀ i : I, k ≤ (Finset.univ.filter fun j : J => H.Adj (.inl i) (.inr j)).card) :
    VertexConnected H k := by
  refine ⟨by simpa only [Fintype.card_sum] using hCore.1.trans_le (Nat.le_add_left (Fintype.card J) (Fintype.card I)), ?_⟩
  intro Z hZ
  let D : Finset J := Finset.univ.filter fun j => (.inr j : I ⊕ J) ∈ Z
  have hD : D.card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (Sum.inr : J → I ⊕ J)
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · exact Sum.inr_injective.injOn
  have hDK : D.card < k := hD.trans_lt hZ
  have hConnected := hCore.2 D hDK
  let f : (H.comap Sum.inr).induce {j | j ∉ D} →g H.induce {v | v ∉ Z} :=
    { toFun := fun j => ⟨.inr j.val, by
        intro h
        exact j.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
      map_rel' := fun h => h }
  have hToCore (v : {v : I ⊕ J // v ∉ Z}) :
      ∃ j : {j : J // j ∉ D}, (H.induce {v | v ∉ Z}).Reachable v (f j) := by
    cases hv : v.val with
    | inr j =>
      have hj : j ∉ D := by
        intro h
        exact v.property (hv ▸ (Finset.mem_filter.mp h).2)
      refine ⟨⟨j, hj⟩, ?_⟩
      have he : v = f ⟨j, hj⟩ := Subtype.ext hv
      rw [he]
      exact SimpleGraph.Reachable.refl _
    | inl i =>
      have hCard : D.card < (Finset.univ.filter fun j : J => H.Adj (.inl i) (.inr j)).card :=
        hDK.trans_le (hRoot i)
      obtain ⟨j, hjN, hjNot⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
      have hAdj : (H.induce {v | v ∉ Z}).Adj v (f ⟨j, hjNot⟩) := by
        change H.Adj v.val (.inr j)
        rw [hv]
        exact (Finset.mem_filter.mp hjN).2
      exact ⟨⟨j, hjNot⟩, hAdj.reachable⟩
  refine { preconnected := ?_, nonempty := ?_ }
  · intro x y
    obtain ⟨j, hxj⟩ := hToCore x
    obtain ⟨l, hyl⟩ := hToCore y
    exact hxj.trans (((hConnected.preconnected j l).map f).trans hyl.symm)
  · obtain ⟨j⟩ := hConnected.nonempty
    exact ⟨f j⟩

lemma chromatic_spare_core_le : chromaticNumberNat (H.comap Sum.inr) ≤ chromaticNumberNat H := by
  obtain ⟨c⟩ := colorable_chromaticNumberNat H
  exact chromaticNumberNat_le_iff_colorable.mpr ⟨c.comap { toFun := Sum.inr, map_rel' := fun h => h }⟩

assert_no_sorry connected_of_spare_core
assert_no_sorry chromatic_spare_core_le
#print axioms connected_of_spare_core
end HadwigerConstant.RootedHosts
