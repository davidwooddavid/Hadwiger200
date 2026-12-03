import HadwigerConstant.RootedHosts.ProtectedRightComponents

/-! # Enumerating the actual separator roots and restricting every input -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k ell : ℕ}

structure SeparatorRoots (T : Separation G) (k : ℕ) where
  root : Fin k → (T.right : Set V)
  injective : Function.Injective root
  rootSet_eq : rootSet root = liftFinset (T.right : Set V) T.separator

noncomputable def separatorRoots (T : Separation G) (hk : T.order = k) : SeparatorRoots T k := by
  let e : Fin k ≃ T.separator := Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_coe]
    exact hk.symm)
  let root (i : Fin k) : (T.right : Set V) := ⟨(e i).val, (Finset.mem_inter.mp (e i).property).2⟩
  refine ⟨root, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    exact Subtype.ext (congrArg (fun x : (T.right : Set V) => x.val) hij)
  · ext v
    rw [mem_rootSet, mem_liftFinset]
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hv
      obtain ⟨i, hi⟩ := e.surjective ⟨v.val, hv⟩
      exact ⟨i, Subtype.ext (congrArg (fun x : T.separator => x.val) hi)⟩

noncomputable def InputFamily.on_right {roots : Fin k → V} (C : InputFamily G roots ell)
    (T : Separation G) (R : SeparatorRoots T k) (hRoots : rootSet roots ⊆ T.left)
    (hMeet : ∀ i, (C.set i ∩ T.right).Nonempty) :
    InputFamily (G.induce (T.right : Set V)) R.root ell where
  set i := liftFinset (T.right : Set V) (C.set i)
  nonempty i := by
    obtain ⟨v, hv⟩ := hMeet i
    exact ⟨⟨v, (Finset.mem_inter.mp hv).2⟩, (mem_liftFinset _ _ _).mpr (Finset.mem_inter.mp hv).1⟩
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    exact Finset.disjoint_left.mp (C.disjoint hij)
      ((mem_liftFinset _ _ v).mp hvi) ((mem_liftFinset _ _ v).mp hvj)
  components i := by
    have h := right_input_components T (rootSet roots) (C.set i) hRoots (C.components i)
    rw [← R.rootSet_eq] at h
    exact h

/-- A restricted input avoiding the new roots is an entire original
connected input in B\A. In particular it avoids the original roots. -/
theorem free_right_input_entire {roots : Fin k → V} (C : InputFamily G roots ell)
    (T : Separation G) (R : SeparatorRoots T k) (hRoots : rootSet roots ⊆ T.left)
    (hMeet : ∀ i, (C.set i ∩ T.right).Nonempty) (i : Fin ell)
    (hFree : i ∈ (C.on_right T R hRoots hMeet).freeIndices) :
    (C.set i : Set V) ⊆ (T.right : Set V) ∧ (G.induce (C.set i : Set V)).Connected ∧
      Disjoint (C.set i) T.left := by
  have hDisjoint : Disjoint (liftFinset (T.right : Set V) (C.set i))
      (liftFinset (T.right : Set V) T.separator) := by
    rw [← R.rootSet_eq]
    exact ((C.on_right T R hRoots hMeet).mem_freeIndices i).mp hFree
  obtain ⟨v, hv⟩ := hMeet i
  let v₀ : (liftFinset (T.right : Set V) (C.set i) : Set (T.right : Set V)) :=
    ⟨⟨v, (Finset.mem_inter.mp hv).2⟩, (mem_liftFinset _ _ _).mpr (Finset.mem_inter.mp hv).1⟩
  let K := ((G.induce (T.right : Set V)).induce
    (liftFinset (T.right : Set V) (C.set i) : Set (T.right : Set V))).connectedComponentMk v₀
  have hAvoid : ∀ w ∈ K.supp, w.val.val ∉ T.separator := by
    intro w _hw hSep
    exact Finset.disjoint_left.mp hDisjoint w.property ((mem_liftFinset _ _ w.val).mpr hSep)
  obtain ⟨hCB, hc⟩ := right_component_entire T (rootSet roots) (C.set i) hRoots (C.components i) K hAvoid
  refine ⟨hCB, hc, ?_⟩
  apply Finset.disjoint_left.mpr
  intro w hwC hwL
  let w₀ : (T.right : Set V) := ⟨w, hCB hwC⟩
  exact Finset.disjoint_left.mp hDisjoint ((mem_liftFinset _ _ w₀).mpr hwC)
    ((mem_liftFinset _ _ w₀).mpr (Finset.mem_inter.mpr ⟨hwL, w₀.property⟩))

assert_no_sorry separatorRoots
assert_no_sorry InputFamily.on_right
assert_no_sorry free_right_input_entire
#print axioms free_right_input_entire
end HadwigerConstant.RootedHosts
