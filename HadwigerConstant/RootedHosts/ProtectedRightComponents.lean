import HadwigerConstant.RootedHosts.ProtectedSeparationTools
import HadwigerConstant.RootedHosts.ProtectedComponents

/-!
# Components of a protected input after restriction to the far side

A new component avoiding the separator cannot leave the far side along
an old input edge. If the old input was connected, the whole input is
retained. If every old component met an original root, such a new
component is impossible. This proves the full component preservation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace HadwigerConstant.RootedHosts
open Graph History
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private lemma reachable_closed {W : Type u} {J : SimpleGraph W} (S : Set W)
    (hStep : ∀ x ∈ S, ∀ y, J.Adj x y → y ∈ S) {x y : W}
    (hReach : J.Reachable x y) (hx : x ∈ S) : y ∈ S := by
  obtain ⟨p⟩ := hReach
  induction p with
  | nil => exact hx
  | @cons x z y h p ih => exact ih (hStep x hx z h)

theorem right_component_entire (T : Separation G) (R C : Finset V)
    (hR : R ⊆ T.left) (hC : (G.induce (C : Set V)).Connected ∨ RootAttached G R C)
    (K : ((G.induce (T.right : Set V)).induce
      (liftFinset (T.right : Set V) C : Set (T.right : Set V))).ConnectedComponent)
    (hAvoid : ∀ w ∈ K.supp, w.val.val ∉ T.separator) :
    (C : Set V) ⊆ (T.right : Set V) ∧ (G.induce (C : Set V)).Connected := by
  let S : Set (C : Set V) := {x | ∃ w ∈ K.supp, w.val.val = x.val}
  have hStep : ∀ x ∈ S, ∀ y, (G.induce (C : Set V)).Adj x y → y ∈ S :=
    fun x hx y hxy => right_component_closed T C K hAvoid x y hx hxy
  obtain ⟨w, hw⟩ := K.nonempty_supp
  let x : (C : Set V) := ⟨w.val.val, (mem_liftFinset _ _ w.val).mp w.property⟩
  have hx : x ∈ S := ⟨w, hw, rfl⟩
  rcases hC with hc | hr
  · refine ⟨?_, hc⟩
    intro v hv
    obtain ⟨w', _hw', hwv⟩ := reachable_closed S hStep (hc.preconnected x ⟨v, hv⟩) hx
    have he : w'.val.val = v := hwv
    rw [← he]
    exact w'.val.property
  · obtain ⟨r, hrR, hReach⟩ := hr x
    obtain ⟨w', hw', hwr⟩ := reachable_closed S hStep hReach hx
    have hwLeft : w'.val.val ∈ T.left := by rw [hwr]; exact hR hrR
    exact (hAvoid w' hw' (Finset.mem_inter.mpr ⟨hwLeft, w'.val.property⟩)).elim

private theorem connected_right_lift (T : Separation G) (C : Finset V)
    (hCB : (C : Set V) ⊆ (T.right : Set V)) (hc : (G.induce (C : Set V)).Connected) :
    ((G.induce (T.right : Set V)).induce
      (liftFinset (T.right : Set V) C : Set (T.right : Set V))).Connected := by
  let f : G.induce (C : Set V) →g ((G.induce (T.right : Set V)).induce
      (liftFinset (T.right : Set V) C : Set (T.right : Set V))) :=
    { toFun := fun x => ⟨⟨x.val, hCB x.property⟩, (mem_liftFinset _ _ _).mpr x.property⟩
      map_rel' := fun h => h }
  apply hc.map f
  intro x
  exact ⟨⟨x.val.val, (mem_liftFinset _ _ x.val).mp x.property⟩, rfl⟩

/-- The graph induced on C∩B satisfies condition(i), with the separator
as its root set. No whole-input retention is assumed. -/
theorem right_input_components (T : Separation G) (R C : Finset V)
    (hR : R ⊆ T.left) (hC : (G.induce (C : Set V)).Connected ∨ RootAttached G R C) :
    ((G.induce (T.right : Set V)).induce
      (liftFinset (T.right : Set V) C : Set (T.right : Set V))).Connected ∨
      RootAttached (G.induce (T.right : Set V))
        (liftFinset (T.right : Set V) T.separator) (liftFinset (T.right : Set V) C) := by
  by_cases hc : ((G.induce (T.right : Set V)).induce
      (liftFinset (T.right : Set V) C : Set (T.right : Set V))).Connected
  · exact Or.inl hc
  · apply Or.inr
    apply rootAttached_iff_components.mpr
    intro K
    by_contra hNone
    push Not at hNone
    have hAvoid : ∀ w ∈ K.supp, w.val.val ∉ T.separator := by
      intro w hw hSep
      exact hNone w hw ((mem_liftFinset _ _ w.val).mpr hSep)
    obtain ⟨hCB, hConnected⟩ := right_component_entire T R C hR hC K hAvoid
    exact hc (connected_right_lift T C hCB hConnected)

assert_no_sorry right_component_entire
assert_no_sorry right_input_components
#print axioms right_input_components
end HadwigerConstant.RootedHosts
