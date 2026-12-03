import HadwigerConstant.RootedHosts.ProtectedContractionSets

/-! # Lifting every actual protected output through an edge contraction -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ r : ℕ} {roots : Fin k → V} {C : Fin ell → Finset V}

noncomputable def ProtectedOutput.lift_contraction {u v : V} (huv : G.Adj u v)
    (D : ProtectedOutput (G := contractEdge G u v)
      (fun i => contractionMap u v huv.ne (roots i))
      (fun i => (C i).image (contractionMap u v huv.ne)) Δ r) :
    ProtectedOutput (G := G) roots C Δ r := by
  let M := contractionModel G huv
  let N := M.comp D.model
  refine
    { model := N
      rooted := fun i => ⟨_, D.rooted i, mem_branch_contractionMap u v huv.ne (roots i)⟩
      source := D.source
      contains := ?_
      avoids_roots := ?_
      misses := ?_ }
  · intro h x hx
    exact ⟨_, D.contains h (Finset.mem_image.mpr ⟨x, hx, rfl⟩), mem_branch_contractionMap u v huv.ne x⟩
  · intro h
    apply Finset.disjoint_left.mpr
    intro x hx hxR
    apply Finset.disjoint_left.mp (D.avoids_roots h) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    rw [rootSet_image]
    exact Finset.mem_image.mpr ⟨x, hxR, rfl⟩
  · intro i
    have hSub : (Finset.univ.filter fun h => ¬ AdjacentSets G (N.branch (.inl i)) (N.branch (.inr h))) ⊆
        (Finset.univ.filter fun h => ¬ AdjacentSets (contractEdge G u v)
          (D.model.branch (.inl i)) (D.model.branch (.inr h))) := by
      intro h hh
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨x, hx, y, hy, hxy⟩
      obtain ⟨a, ha, b, hb, hab⟩ := M.adjacent x y hxy
      exact (Finset.mem_filter.mp hh).2 ⟨a, ⟨x, hx, ha⟩, b, ⟨y, hy, hb⟩, hab⟩
    exact (Finset.card_le_card hSub).trans (D.misses i)

assert_no_sorry ProtectedOutput.lift_contraction
#print axioms ProtectedOutput.lift_contraction
end HadwigerConstant.RootedHosts
