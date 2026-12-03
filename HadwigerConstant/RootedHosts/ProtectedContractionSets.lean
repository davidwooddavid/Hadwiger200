import HadwigerConstant.RootedHosts.ProtectedWeakImage
import HadwigerConstant.Graph.ContractionSeparation

/-! # Exact fibres and protected input images under one edge contraction -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k ell : ℕ}

lemma contractionMap_eq_cases (u v : V) (hne : u ≠ v) {x y : V}
    (h : contractionMap u v hne x = contractionMap u v hne y) :
    x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases hx : x = v
  · subst x
    by_cases hy : y = v
    · exact Or.inl hy.symm
    · right; right; constructor
      · rfl
      · have he := congrArg (fun z : {w : V // w ≠ v} => z.val) h
        simpa only [contractionMap_at_deleted, contractionMap_of_ne u v hne hy] using he.symm
  · by_cases hy : y = v
    · subst y
      right; left; constructor
      · have he := congrArg (fun z : {w : V // w ≠ v} => z.val) h
        simpa only [contractionMap_at_deleted, contractionMap_of_ne u v hne hx] using he
      · rfl
    · left
      have he := congrArg (fun z : {w : V // w ≠ v} => z.val) h
      simpa only [contractionMap_of_ne u v hne hx, contractionMap_of_ne u v hne hy] using he

lemma contraction_roots_injective {roots : Fin k → V} (hR : Function.Injective roots)
    {u v : V} (hne : u ≠ v) (hv : v ∉ rootSet roots) :
    Function.Injective (fun i => contractionMap u v hne (roots i)) := by
  intro i j hij
  rcases contractionMap_eq_cases u v hne hij with he | ⟨_hi, hj⟩ | ⟨hi, _hj⟩
  · exact hR he
  · exact (hv ((mem_rootSet roots _).mpr ⟨j, hj⟩)).elim
  · exact (hv ((mem_rootSet roots _).mpr ⟨i, hi⟩)).elim

noncomputable def InputFamily.contract {roots : Fin k → V} (C : InputFamily G roots ell)
    {u v : V} (huv : G.Adj u v)
    (hNoMerge : ∀ i j, u ∈ C.set i → v ∈ C.set j → i = j) :
    InputFamily (contractEdge G u v) (fun i => contractionMap u v huv.ne (roots i)) ell where
  set i := (C.set i).image (contractionMap u v huv.ne)
  nonempty i := (C.nonempty i).image _
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp hzi
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hzj
    rcases contractionMap_eq_cases u v huv.ne (hxz.trans hyz.symm) with he | ⟨hxu, hyv⟩ | ⟨hxv, hyu⟩
    · exact Finset.disjoint_left.mp (C.disjoint hij) hx (he ▸ hy)
    · exact hij (hNoMerge i j (hxu ▸ hx) (hyv ▸ hy))
    · exact hij (hNoMerge j i (hyu ▸ hy) (hxv ▸ hx)).symm
  components i := by
    rcases C.components i with hc | hr
    · left
      rw [Finset.coe_image]
      exact connected_weak_image _ (fun h => contractionMap_adj_or_eq huv h) hc
    · right
      rw [rootSet_image]
      exact hr.weak_image _ (fun h => contractionMap_adj_or_eq huv h)

assert_no_sorry contractionMap_eq_cases
assert_no_sorry contraction_roots_injective
assert_no_sorry InputFamily.contract
#print axioms InputFamily.contract
end HadwigerConstant.RootedHosts
