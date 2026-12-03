import HadwigerConstant.RootedHosts.ProtectedDefinitions
import HadwigerConstant.History.Ambient

/-! # Inputs on the far side of a rooted separation -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {k ell Δ : ℕ} {roots : Fin k → V}

/-- More than Delta wholly avoided inputs force every other input to
meet the right side, by the actual old adjacency bound. -/
theorem InputFamily.meets_right (C : InputFamily G roots ell) (hC : C.Hypotheses Δ)
    (T : Separation G) (hRoots : rootSet roots ⊆ T.left)
    (hAvoid : Δ < (Finset.univ.filter fun i => Disjoint (C.set i) T.left).card) (i : Fin ell) :
    (C.set i ∩ T.right).Nonempty := by
  by_contra hEmpty
  have hiRight : Disjoint (C.set i) T.right := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.not_nonempty_iff_eq_empty.mp hEmpty)
  have hiLeft : C.set i ⊆ T.left := by
    intro v hv
    exact (T.mem_left_or_right v).resolve_right (fun h => Finset.disjoint_left.mp hiRight hv h)
  have hSubset : (Finset.univ.filter fun j => Disjoint (C.set j) T.left) ⊆
      (Finset.univ.filter fun j => j ≠ i ∧ j ∈ C.freeIndices ∧
        ¬ AdjacentSets G (C.set i : Set V) (C.set j : Set V)) := by
    intro j hj
    have hjLeft := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := by
      intro h
      subst j
      obtain ⟨v, hv⟩ := C.nonempty i
      exact Finset.disjoint_left.mp hjLeft hv (hiLeft hv)
    have hjFree : j ∈ C.freeIndices := (C.mem_freeIndices j).mpr (hjLeft.mono_right hRoots)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hji, hjFree, ?_⟩
    rintro ⟨x, hx, y, hy, hxy⟩
    have hxNotRight : x ∉ T.right := fun h => Finset.disjoint_left.mp hiRight hx h
    have hyNotLeft : y ∉ T.left := fun h => Finset.disjoint_left.mp hjLeft hy h
    have hyRight := (T.mem_left_or_right y).resolve_left hyNotLeft
    exact T.no_cross x (hiLeft hx) hxNotRight y hyRight hyNotLeft hxy
  exact not_lt_of_ge ((Finset.card_le_card hSubset).trans (hC.1 i)) hAvoid

/-- A component of a restricted input that avoids the separator is
closed even under the original input's edges. This is the component
claim used when the input family is restricted to the far side. -/
theorem right_component_closed (T : Separation G) (C : Finset V)
    (K : ((G.induce (T.right : Set V)).induce
      (liftFinset (T.right : Set V) C : Set (T.right : Set V))).ConnectedComponent)
    (hAvoid : ∀ w ∈ K.supp, w.val.val ∉ T.separator) :
    ∀ (x y : (C : Set V)),
      (∃ w ∈ K.supp, w.val.val = x.val) → (G.induce (C : Set V)).Adj x y →
      ∃ w ∈ K.supp, w.val.val = y.val := by
  intro x y hx hxy
  obtain ⟨w, hwK, hwx⟩ := hx
  have hxRight : x.val ∈ T.right := hwx ▸ w.val.property
  have hxNotLeft : x.val ∉ T.left := by
    intro hxL
    exact hAvoid w hwK (Finset.mem_inter.mpr ⟨by rwa [hwx], w.val.property⟩)
  have hyRight : y.val ∈ T.right := by
    by_contra hyNot
    have hyLeft := (T.mem_left_or_right y.val).resolve_right hyNot
    exact T.no_cross y.val hyLeft hyNot x.val hxRight hxNotLeft hxy.symm
  let y₀ : (liftFinset (T.right : Set V) C : Set (T.right : Set V)) :=
    ⟨⟨y.val, hyRight⟩, (mem_liftFinset _ _ _).mpr y.property⟩
  have hwy : ((G.induce (T.right : Set V)).induce
      (liftFinset (T.right : Set V) C : Set (T.right : Set V))).Adj w y₀ := by
    change G.Adj w.val.val y.val
    rwa [hwx]
  exact ⟨y₀, K.mem_supp_of_adj_mem_supp hwK hwy, rfl⟩

assert_no_sorry InputFamily.meets_right
assert_no_sorry right_component_closed
#print axioms right_component_closed
end HadwigerConstant.RootedHosts
