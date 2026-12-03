import HadwigerConstant.Linkage.DegreeCriterion.AuxiliaryUpdates
import HadwigerConstant.Linkage.DegreeCriterion.CommonCenters
import HadwigerConstant.Linkage.FlipFootprint

/-! # Actual common-centre and auxiliary exchanges in KKY Lemma3.2 -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.DegreeCriterion.Configuration
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
variable {ends : Fin k → Bool → V} {U : Finset (Fin k)}

/-- Reroute one actual resolved triple through the old auxiliary vertex,
and assign its old centre to that auxiliary position. -/
theorem exists_center_exchange (C : Configuration G ends U) (a : U × Bool)
    (j : Fin k) (p : GraphPath G) (hp : C.linkage.route j = some p) (hplen : p.length = 2)
    (hleft : G.Adj (C.aux a) (ends j false)) (hright : G.Adj (C.aux a) (ends j true)) :
    ∃ D : Configuration G ends U, D.aux = Function.update C.aux a (p.walk.getVert 1) := by
  have hl : G.Adj (C.aux a) (p.walk.getVert 0) := by
    rw [SimpleGraph.Walk.getVert_zero, C.linkage.start j p hp]
    exact hleft
  have hr : G.Adj (C.aux a) (p.walk.getVert (0 + 2)) := by
    have hh : p.walk.getVert 2 = ends j true := by
      rw [← hplen]
      change p.walk.getVert p.walk.length = ends j true
      rw [SimpleGraph.Walk.getVert_length, C.linkage.finish j p hp]
    rw [show 0 + 2 = 2 by rfl, hh]
    exact hright
  have ha : 0 + 2 ≤ p.length := by omega
  let K := ThomasWollan.Partial.flip C.minimum j p hp (C.aux a) (C.aux_outside a) 0 ha hl hr
  let y := p.walk.getVert 1
  have hyOld : y ∈ C.linkage.vertices := Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, ThomasWollan.Partial.position_mem_branch j p hp 1⟩
  have hsets : K.vertices = insert (C.aux a) (C.linkage.vertices.erase y) :=
    ThomasWollan.Partial.flip_vertices C.minimum j p hp (C.aux a) (C.aux_outside a) 0 ha hl hr
  have hjU : j ∉ U := by
    intro hj
    have hn := (C.unresolved j).mpr hj
    rw [hp] at hn
    cases hn
  have hKsome : K.route j = some (ThomasWollan.Partial.flippedPath C.minimum j p hp (C.aux a) (C.aux_outside a) 0 ha hl hr) := by
    change Function.update C.linkage.route j _ j = _
    exact Function.update_self _ _ _
  have hUnresolved (i : Fin k) : K.route i = none ↔ i ∈ U := by
    by_cases hij : i = j
    · subst i
      rw [hKsome]
      simp only [reduceCtorEq, hjU]
    · rw [ThomasWollan.Partial.flip_route_other C.minimum j p hp (C.aux a) (C.aux_outside a) 0 ha hl hr i hij]
      exact C.unresolved i
  have hAuxInj : Function.Injective (Function.update C.aux a y) :=
    aux_update_injective C a y (fun b he => C.aux_outside b (he.symm ▸ hyOld))
  have hAuxOutside (b : U × Bool) : Function.update C.aux a y b ∉ K.vertices := by
    by_cases hba : b = a
    · subst b
      rw [Function.update_self, hsets]
      intro h
      rcases Finset.mem_insert.mp h with hyv | hyErase
      · exact C.aux_outside a (hyv ▸ hyOld)
      · exact Finset.notMem_erase y C.linkage.vertices hyErase
    · rw [Function.update_of_ne hba, hsets]
      intro h
      rcases Finset.mem_insert.mp h with haux | hOld
      · exact hba (C.aux_injective haux)
      · exact C.aux_outside b (Finset.mem_of_mem_erase hOld)
  refine ⟨⟨K, ThomasWollan.Partial.flip_minimum C.minimum j p hp (C.aux a) (C.aux_outside a) 0 ha hl hr,
    hUnresolved, Function.update C.aux a y, hAuxInj, hAuxOutside⟩, rfl⟩

/-- Source Lemma3.2 Case1. A neighbour of the bad endpoint that is an
actual resolved centre forces one of that triple's ends to miss the
bad auxiliary vertex. -/
lemma EndpointMaximum.resolved_center_misses_aux {C : Configuration G ends U} (hC : C.EndpointMaximum)
    (a : U × Bool) (hbad : ¬ G.Adj (ends a.1.val a.2) (C.aux a))
    (j : Fin k) (p : GraphPath G) (hp : C.linkage.route j = some p) (hplen : p.length = 2)
    (hnewA : G.Adj (ends a.1.val a.2) (p.walk.getVert 1)) :
    ¬ (G.Adj (C.aux a) (ends j false) ∧ G.Adj (C.aux a) (ends j true)) := by
  rintro ⟨hl, hr⟩
  obtain ⟨D, hDaux⟩ := exists_center_exchange C a j p hp hplen hl hr
  have hstrict : C.endpointScore < D.endpointScore := by
    apply HadwigerConstant.Combinatorics.strict_filter_count
    · intro b hb
      by_cases hba : b = a
      · subst b
        exact (hbad hb).elim
      · simpa only [hDaux, Function.update_of_ne hba] using hb
    · refine ⟨a, hbad, ?_⟩
      simpa only [hDaux, Function.update_self] using hnewA
  exact not_lt_of_ge (hC D) hstrict

end HadwigerConstant.Linkage.DegreeCriterion.Configuration
