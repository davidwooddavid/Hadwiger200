import HadwigerConstant.RootedHosts.ProtectedComponents
import HadwigerConstant.RootedHosts.ProtectedEdgeMonotonicity
import HadwigerConstant.Paths.Systems

/-!
# Deleting every edge with both ends in the roots

A minimum path to a root contains no other root. Therefore deleting
root-root edges preserves the property that every component meets a
root. This proves the full input preservation used in10.1's edge
minimality argument.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace HadwigerConstant.RootedHosts
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {k ell : ℕ} {roots : Fin k → V}

noncomputable def clearRootEdges (G : SimpleGraph V) (R : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ (x ∈ R ∧ y ∈ R)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hR => h.2 ⟨hR.2, hR.1⟩⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

lemma clearRootEdges_le (R : Finset V) : clearRootEdges G R ≤ G := fun _ _ h => h.1

theorem RootAttached.clear_root_edges {R C : Finset V} (hC : RootAttached G R C) :
    RootAttached (clearRootEdges G R) R C := by
  intro v
  obtain ⟨r, hrR, ⟨walk⟩⟩ := hC v
  let candidate : PathSystem (G.induce (C : Set V)) {v} {w | w.val ∈ R} 1 :=
    { path := fun _ => GraphPath.ofWalk walk
      start_mem := fun _ => Set.mem_singleton _
      finish_mem := fun _ => hrR
      disjoint := by intro i j hij; exact (hij (Subsingleton.elim _ _)).elim }
  obtain ⟨Q, hQ⟩ := PathSystem.exists_minimum ⟨candidate⟩
  let p := Q.path 0
  have hpStart : p.start = v := Set.mem_singleton_iff.mp (Q.start_mem 0)
  have hpRoot : p.finish.val ∈ R := Q.finish_mem 0
  let f : ((G.induce (C : Set V)).induce p.vertices) →g
      (clearRootEdges G R).induce (C : Set V) :=
    { toFun := fun x => x.val
      map_rel' := by
        intro x y hxy
        refine ⟨hxy, ?_⟩
        rintro ⟨hxR, hyR⟩
        have hx := hQ.finish_unique Q 0 x.val x.property hxR
        have hy := hQ.finish_unique Q 0 y.val y.property hyR
        exact hxy.ne (Subtype.ext (hx.trans hy.symm)) }
  have hReach := (p.connected_vertices.preconnected
    ⟨p.start, p.start_mem⟩ ⟨p.finish, p.finish_mem⟩).map f
  refine ⟨p.finish, hpRoot, ?_⟩
  change ((clearRootEdges G R).induce (C : Set V)).Reachable p.start p.finish at hReach
  rwa [hpStart] at hReach

theorem connected_clear_root_edges {R C : Finset V}
    (hC : (G.induce (C : Set V)).Connected) (hCR : Disjoint C R) :
    ((clearRootEdges G R).induce (C : Set V)).Connected := by
  have heq : (clearRootEdges G R).induce (C : Set V) = G.induce (C : Set V) := by
    ext x y
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fun hR => Finset.disjoint_left.mp hCR x.property hR.1⟩
  rw [heq]
  exact hC

noncomputable def InputFamily.clear_root_edges (C : InputFamily G roots ell) :
    InputFamily (clearRootEdges G (rootSet roots)) roots ell where
  set := C.set
  nonempty := C.nonempty
  disjoint := C.disjoint
  components i := by
    rcases C.components i with hc | hr
    · by_cases hd : Disjoint (C.set i) (rootSet roots)
      · exact Or.inl (connected_clear_root_edges hc hd)
      · exact Or.inr ((rootAttached_of_connected hc hd).clear_root_edges)
    · exact Or.inr hr.clear_root_edges

assert_no_sorry clearRootEdges_le
assert_no_sorry RootAttached.clear_root_edges
assert_no_sorry connected_clear_root_edges
assert_no_sorry InputFamily.clear_root_edges
#print axioms RootAttached.clear_root_edges
end HadwigerConstant.RootedHosts
