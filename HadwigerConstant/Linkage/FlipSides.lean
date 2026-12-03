import HadwigerConstant.Linkage.FlipFootprint
import HadwigerConstant.Linkage.VertexSwapSides

/-! # Full side preservation and membership for the actual TW flip -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound}

/-- Source Claim4.6 for the actual constructed flip. No flipped linkage,
its minimum property, or its vertex footprint is assumed. -/
theorem IsMinimum.flip_sides (hL : L.IsMinimum) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (i : Fin k) (hi : L.route i = none)
    (j : Fin k) (p : GraphPath G) (hp : L.route j = some p)
    (v : V) (hv : v ∉ L.vertices) (a : ℕ) (ha : a + 2 ≤ p.length)
    (hleft : G.Adj v (p.walk.getVert a)) (_hmid : G.Adj v (p.walk.getVert (a + 1)))
    (hright : G.Adj v (p.walk.getVert (a + 2))) (b : Bool) :
    let K := flip hL j p hp v hv a ha hleft hright
    let u := p.walk.getVert (a + 1)
    (K.side i b).erase u = (L.side i b).erase v ∧
      (u ∈ K.side i b ↔ ∃ y ∈ (L.side i b).erase v, G.Adj u y) := by
  let K := flip hL j p hp v hv a ha hleft hright
  let u := p.walk.getVert (a + 1)
  have hK : K.IsMinimum := flip_minimum hL j p hp v hv a ha hleft hright
  have hiK : K.route i = none := flip_unresolved hL j p hp v hv a ha hleft hright i hi
  have hu : u ∈ L.vertices := by
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [branch_some j p hp]
    exact List.mem_toFinset.mpr (p.walk.getVert_mem_support (a + 1))
  have hsets : K.vertices = insert v (L.vertices.erase u) := flip_vertices hL j p hp v hv a ha hleft hright
  exact ⟨sides_swap_identity hL hK hbound hinj horder hdegree i hi hiK u v hu hv hsets b,
    side_swap_membership hL hK hbound hinj horder hdegree i hi hiK u v hu hv hsets b⟩

end HadwigerConstant.Linkage.ThomasWollan.Partial
