import HadwigerConstant.RootedHosts.ProtectedDefinitions
import HadwigerConstant.History.Ambient

/-! # Restricting whole protected inputs to an induced ambient graph -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell : ℕ}

noncomputable def restrictRoots (roots : Fin k → V) (A : Set V) (hR : ∀ i, roots i ∈ A) : Fin k → A :=
  fun i => ⟨roots i, hR i⟩

namespace InputFamily
variable {roots : Fin k → V} (C : InputFamily G roots ell)

noncomputable def induce (A : Set V) (hR : ∀ i, roots i ∈ A)
    (hC : ∀ i, (C.set i : Set V) ⊆ A) :
    InputFamily (G.induce A) (restrictRoots roots A hR) ell where
  set i := liftFinset A (C.set i)
  nonempty i := by
    obtain ⟨v, hv⟩ := C.nonempty i
    exact ⟨⟨v, hC i hv⟩, (mem_liftFinset A (C.set i) _).mpr hv⟩
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    exact Finset.disjoint_left.mp (C.disjoint hij)
      ((mem_liftFinset A (C.set i) v).mp hvi) ((mem_liftFinset A (C.set j) v).mp hvj)
  components i := by
    let f : G.induce (C.set i : Set V) →g (G.induce A).induce (liftFinset A (C.set i) : Set A) :=
      { toFun := fun x => ⟨⟨x.val, hC i x.property⟩, (mem_liftFinset A (C.set i) _).mpr x.property⟩
        map_rel' := fun h => h }
    rcases C.components i with hc | hr
    · apply Or.inl
      apply hc.map f
      intro x
      exact ⟨⟨x.val.val, (mem_liftFinset A (C.set i) x.val).mp x.property⟩, rfl⟩
    · apply Or.inr
      intro v
      let v₀ : (C.set i : Set V) := ⟨v.val.val, (mem_liftFinset A (C.set i) v.val).mp v.property⟩
      obtain ⟨r, hrR, hReach⟩ := hr v₀
      refine ⟨f r, ?_, hReach.map f⟩
      obtain ⟨j, hj⟩ := (mem_rootSet roots r.val).mp hrR
      apply (mem_rootSet (restrictRoots roots A hR) _).mpr
      exact ⟨j, Subtype.ext hj⟩

end InputFamily
assert_no_sorry InputFamily.induce
end HadwigerConstant.RootedHosts
