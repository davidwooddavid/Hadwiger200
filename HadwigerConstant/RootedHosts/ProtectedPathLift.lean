import HadwigerConstant.RootedHosts.ProtectedInducedLift
import HadwigerConstant.Graph.GroupPorts
import HadwigerConstant.Paths.Systems

/-!
# Attaching actual near-side paths to a far-side protected output

Root indices are permuted by the bijection induced by path endpoints.
Whole spare inputs are unchanged, and enlarging rooted branches cannot
increase their missed-spare counts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace HadwigerConstant.RootedHosts
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ r : ℕ} {B : Set V} {roots : Fin k → V}
variable {newroots : Fin k → B} {C : Fin ell → Finset V}

noncomputable def ProtectedOutput.attach_paths
    (D : ProtectedOutput (G := G.induce B) newroots (fun i => liftFinset B (C i)) Δ r)
    (path : Fin k → GraphPath G) (π : Fin k ≃ Fin k)
    (hstart : ∀ i, (path i).start = roots i)
    (hfinish : ∀ i, (path i).finish = (newroots (π i)).val)
    (hstrict : ∀ i v, v ∈ (path i).vertices → v ∈ B → v = (path i).finish)
    (hdisjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices)
    (hWhole : ∀ h, (C (D.source h) : Set V) ⊆ B)
    (hAvoid : ∀ h, Disjoint (C (D.source h)) (rootSet roots)) :
    ProtectedOutput (G := G) roots C Δ r := by
  let e : (Fin k ⊕ Fin r) ≃ (Fin k ⊕ Fin r) := Equiv.sumCongr π (Equiv.refl _)
  let inside (i : Fin k ⊕ Fin r) : Set V := Subtype.val '' D.model.branch (e i)
  have hInside (i) : inside i ⊆ B := by rintro v ⟨w, _hw, rfl⟩; exact w.property
  have hConnected (i) : (G.induce (inside i)).Connected :=
    connected_induce_subtype_image (D.model.connected (e i))
  have hDisjoint : Pairwise fun i j => Disjoint (inside i) (inside j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
    have he : x = y := Subtype.ext (hxv.trans hyv.symm)
    subst y
    exact Set.disjoint_left.mp (D.model.disjoint (fun h => hij (e.injective h))) hx hy
  have hEnd (i : Fin k) : (path i).finish ∈ inside (.inl i) := by
    rw [hfinish]
    exact ⟨newroots (π i), D.rooted (π i), rfl⟩
  have hCross (i : Fin k) (j : Fin k ⊕ Fin r) (hne : .inl i ≠ j) :
      Disjoint (path i).vertices (inside j) := by
    apply Set.disjoint_left.mpr
    intro v hvP hvJ
    have he := hstrict i v hvP (hInside j hvJ)
    exact Set.disjoint_left.mp (hDisjoint hne) (hEnd i) (he ▸ hvJ)
  let branch : (Fin k ⊕ Fin r) → Set V :=
    Sum.elim (fun i => inside (.inl i) ∪ (path i).vertices) (fun h => inside (.inr h))
  have hContains (i) : inside i ⊆ branch i := by
    cases i with
    | inl i => exact Set.subset_union_left
    | inr h => exact Set.Subset.rfl
  have hBranchConnected (i) : (G.induce (branch i)).Connected := by
    cases i with
    | inl i =>
      exact SimpleGraph.induce_union_connected (hConnected (.inl i)).preconnected
        (path i).connected_vertices.preconnected ⟨(path i).finish, hEnd i, (path i).finish_mem⟩
    | inr h => exact hConnected (.inr h)
  have hBranchDisjoint : Pairwise fun i j => Disjoint (branch i) (branch j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro v hvI hvJ
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        rcases hvI with hvI | hvI
        · rcases hvJ with hvJ | hvJ
          · exact Set.disjoint_left.mp (hDisjoint hij) hvI hvJ
          · exact Set.disjoint_left.mp (hCross j (.inl i) hij.symm) hvJ hvI
        · rcases hvJ with hvJ | hvJ
          · exact Set.disjoint_left.mp (hCross i (.inl j) hij) hvI hvJ
          · exact Set.disjoint_left.mp (hdisjoint (fun h => hij (congrArg Sum.inl h))) hvI hvJ
      | inr h =>
        rcases hvI with hvI | hvI
        · exact Set.disjoint_left.mp (hDisjoint hij) hvI hvJ
        · exact Set.disjoint_left.mp (hCross i (.inr h) hij) hvI hvJ
    | inr h =>
      cases j with
      | inl j =>
        rcases hvJ with hvJ | hvJ
        · exact Set.disjoint_left.mp (hDisjoint hij) hvI hvJ
        · exact Set.disjoint_left.mp (hCross j (.inr h) hij.symm) hvJ hvI
      | inr j => exact Set.disjoint_left.mp (hDisjoint hij) hvI hvJ
  refine
    { model :=
        { branch := branch
          connected := hBranchConnected
          disjoint := hBranchDisjoint
          adjacent := by intro i j h; exact h.elim }
      rooted := fun i => Or.inr (hstart i ▸ (path i).start_mem)
      source := D.source
      contains := ?_
      avoids_roots := hAvoid
      misses := ?_ }
  · intro h v hv
    exact ⟨⟨v, hWhole h hv⟩, D.contains h ((mem_liftFinset B _ _).mpr hv), rfl⟩
  · intro i
    have hSub : (Finset.univ.filter fun h => ¬ AdjacentSets G (branch (.inl i)) (branch (.inr h))) ⊆
        (Finset.univ.filter fun h => ¬ AdjacentSets (G.induce B)
          (D.model.branch (.inl (π i))) (D.model.branch (.inr h))) := by
      intro h hh
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨x, hx, y, hy, hxy⟩
      exact (Finset.mem_filter.mp hh).2 ⟨x.val,
        hContains (.inl i) ⟨x, hx, rfl⟩, y.val, ⟨y, hy, rfl⟩, hxy⟩
    exact (Finset.card_le_card hSub).trans (D.misses (π i))

assert_no_sorry ProtectedOutput.attach_paths
#print axioms ProtectedOutput.attach_paths
end HadwigerConstant.RootedHosts
