import HadwigerConstant.Paths.Maps
import HadwigerConstant.Paths.Geodesic
import HadwigerConstant.Paths.MinCostDensity
import HadwigerConstant.Graph.SetContractionSingleton

/-!
# Retaining the actual paths chosen in an induced ambient graph

The history chooses its minimum systems in G-(F-W), rather than in G.
Injective inclusion preserves their vertices and paths. The ambient
induced graph has exactly the same adjacencies on those vertices, so
the exterior-neighbour and hereditary-density bounds transfer exactly.
-/

set_option autoImplicit false
namespace HadwigerConstant.History
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} (G : SimpleGraph V) (A : Set V)

def inclusionHom : G.induce A →g G where
  toFun := Subtype.val
  map_rel' h := h

def liftPath (p : GraphPath (G.induce A)) : GraphPath G :=
  p.mapInjective (inclusionHom G A) Subtype.val_injective

theorem liftPath_vertices (p : GraphPath (G.induce A)) :
    (liftPath G A p).vertices = Subtype.val '' p.vertices :=
  p.vertices_mapInjective (inclusionHom G A) Subtype.val_injective

theorem liftPath_inside (p : GraphPath (G.induce A)) : (liftPath G A p).vertices ⊆ A := by
  rw [liftPath_vertices]
  rintro v ⟨w, _, rfl⟩
  exact w.property

def liftSystem {S T : Set A} {q : ℕ} (Q : PathSystem (G.induce A) S T q) :
    PathSystem G (Subtype.val '' S) (Subtype.val '' T) q where
  path i := liftPath G A (Q.path i)
  start_mem i := ⟨(Q.path i).start, Q.start_mem i, rfl⟩
  finish_mem i := ⟨(Q.path i).finish, Q.finish_mem i, rfl⟩
  disjoint := by
    intro i j hij
    rw [liftPath_vertices, liftPath_vertices]
    apply Set.disjoint_left.mpr
    rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
    have he : x = y := Subtype.ext (hxv.trans hyv.symm)
    exact Set.disjoint_left.mp (Q.disjoint hij) hx (he ▸ hy)

theorem liftSystem_vertices {S T : Set A} {q : ℕ} (Q : PathSystem (G.induce A) S T q) :
    (liftSystem G A Q).vertices = Subtype.val '' Q.vertices := by
  ext v
  simp only [PathSystem.vertices, liftSystem, liftPath_vertices, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨i, w, hw, rfl⟩
    exact ⟨w, ⟨i, hw⟩, rfl⟩
  · rintro ⟨w, ⟨i, hw⟩, rfl⟩
    exact ⟨i, w, hw, rfl⟩

theorem neighborsOn_mem (p : GraphPath G) (v w : V) :
    w ∈ p.neighborsOn v ↔ w ∈ p.vertices ∧ G.Adj v w := by
  simp only [GraphPath.neighborsOn, Finset.mem_filter, List.mem_toFinset, GraphPath.vertices,
    Set.mem_setOf_eq]

theorem liftPath_neighborsOn (p : GraphPath (G.induce A)) (v : A) :
    (liftPath G A p).neighborsOn v.val = (p.neighborsOn v).image Subtype.val := by
  ext w
  simp only [neighborsOn_mem, liftPath_vertices, Set.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hvx⟩
    exact ⟨x, ⟨hx, hvx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩

theorem minimum_lifted_neighbors {S T : Set A} {q : ℕ} (Q : PathSystem (G.induce A) S T q)
    (hQ : Q.IsMinimum) (v : V) (hvA : v ∈ A) (hout : v ∉ (liftSystem G A Q).vertices)
    (i : Fin q) : (((liftSystem G A Q).path i).neighborsOn v).card ≤ 3 := by
  let x : A := ⟨v, hvA⟩
  have hx : x ∉ Q.vertices := by
    intro h
    apply hout
    rw [liftSystem_vertices]
    exact ⟨x, h, rfl⟩
  have hb := PathSystem.IsMinimum.neighborsOn_le_three Q hQ x hx i
  change ((liftPath G A (Q.path i)).neighborsOn x.val).card ≤ 3
  rw [liftPath_neighborsOn, Finset.card_image_of_injective _ Subtype.val_injective]
  exact hb

def flattenSubsetIso (S : Set V) (hSA : S ⊆ A) :
    ((G.induce A).induce {v : A | v.val ∈ S}) ≃g G.induce S where
  toEquiv :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, hSA v.property⟩, v.property⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  map_rel_iff' := Iff.rfl

variable [Fintype V]

theorem induced_density_transport (S : Set V) (hSA : S ⊆ A) (c : ℝ)
    (hbound : (edgeCount ((G.induce A).induce {v : A | v.val ∈ S}) : ℝ) ≤
      c * Fintype.card {v : A | v.val ∈ S}) :
    (edgeCount (G.induce S) : ℝ) ≤ c * Fintype.card S := by
  have he := edgeCount_iso (flattenSubsetIso G A S hSA)
  have hc := Fintype.card_congr (flattenSubsetIso G A S hSA).toEquiv
  rwa [he, hc] at hbound

theorem minimum_lifted_density {S T : Set A} {q : ℕ} (Q : PathSystem (G.induce A) S T q)
    (hQ : Q.IsMinimum) (hq : 1 ≤ q) (U : Set V) (hU : U ⊆ (liftSystem G A Q).vertices) :
    (edgeCount (G.induce U) : ℝ) ≤ ((3 * (q : ℝ) - 1) / 2) * Fintype.card U := by
  have hUA : U ⊆ A := by
    intro v hv
    obtain ⟨i, hi⟩ := hU hv
    exact liftPath_inside G A (Q.path i) hi
  have hsub : {v : A | v.val ∈ U} ⊆ Q.vertices := by
    intro v hv
    have h := hU hv
    rw [liftSystem_vertices] at h
    obtain ⟨w, hw, heq⟩ := h
    exact (Subtype.ext heq) ▸ hw
  exact induced_density_transport G A U hUA _ (MinCost.path_density Q hQ hq _ hsub)

assert_no_sorry liftPath_vertices
assert_no_sorry liftPath_inside
assert_no_sorry liftSystem_vertices
assert_no_sorry neighborsOn_mem
assert_no_sorry liftPath_neighborsOn
assert_no_sorry minimum_lifted_neighbors
assert_no_sorry induced_density_transport
assert_no_sorry minimum_lifted_density
#print axioms minimum_lifted_density
end HadwigerConstant.History
