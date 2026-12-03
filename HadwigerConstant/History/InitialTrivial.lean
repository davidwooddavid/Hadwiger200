import HadwigerConstant.History.InitialBatch

/-!
# The initial footprint consisting only of the tips

The F=W case of9.1 is encoded by R1=W and the actual empty system.
This construction shows that the general initial-system interface also
covers histories with no optional initial paths.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ}
namespace InitialBatch

noncomputable def trivial (S : FootprintState V a) (hF : S.footprint = S.tips) : InitialBatch G S := by
  let A := (S.tips : Set V)ᶜ
  have hq : (S.tips \ S.tips).card = 0 := by simp
  let Q : PathSystem (G.induce A) {v : A | v.val ∈ (∅ : Set V)}
      (liftFinset A (S.tips \ S.tips) : Set A) (S.tips \ S.tips).card := by
    simpa only [Finset.sdiff_self, Finset.card_empty] using
      PathSystem.empty (G.induce A) {v : A | v.val ∈ (∅ : Set V)}
        (liftFinset A (S.tips \ S.tips) : Set A)
  have hlength : Q.length = 0 := by
    unfold PathSystem.length
    apply Finset.sum_eq_zero
    intro i _
    exact Fin.elim0 (i.cast hq)
  have hempty : MinCost.systemVertices (liftSystem G A Q) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro v hv
    obtain ⟨i, _⟩ := (MinCost.mem_systemVertices (liftSystem G A Q) v).mp hv
    exact Fin.elim0 (i.cast hq)
  exact
    { fixed := S.tips
      fixed_subset := Finset.Subset.refl _
      starts := ∅
      system := Q
      minimum := by intro P; rw [hlength]; exact Nat.zero_le _
      footprint_eq := by
        change S.footprint = S.tips ∪ MinCost.systemVertices (liftSystem G A Q)
        rw [hempty, Finset.union_empty]
        exact hF }

assert_no_sorry trivial
#print axioms trivial
end InitialBatch
end HadwigerConstant.History
