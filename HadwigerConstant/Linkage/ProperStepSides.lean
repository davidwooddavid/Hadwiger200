import HadwigerConstant.Linkage.Related

/-! # Exact fixed opposite sides under proper flips -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial.ProperStep
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k} {b : Bool}

/-- A proper flip leaves the opposite side literally unchanged, which
is the key side condition in the commutation argument of TW Claim4.8. -/
theorem opposite_side_eq (h : ProperStep i b L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (c : Bool) (hcb : c ≠ b) : K.side i c = L.side i c := by
  cases h with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper =>
    let K := flip hL j p hp v hv a ha hl hr
    let u := p.walk.getVert (a + 1)
    have hK : K.IsMinimum := flip_minimum hL j p hp v hv a ha hl hr
    have hiK : K.route i = none := flip_unresolved hL j p hp v hv a ha hl hr i hi
    have huS : u ∈ K.side i b :=
      (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr b).2.mpr hproper
    have hsame : (K.side i c).erase u = (L.side i c).erase v :=
      (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr c).1
    have huNot : u ∉ K.side i c := fun h =>
      Finset.disjoint_left.mp (hK.side_disjoint_of_ne hbound i hiK (fun he => hcb he.symm)) huS h
    have hvNot : v ∉ L.side i c := fun h =>
      Finset.disjoint_left.mp (hL.side_disjoint_of_ne hbound i hi (fun he => hcb he.symm)) hvS h
    rw [Finset.erase_eq_of_notMem huNot, Finset.erase_eq_of_notMem hvNot] at hsame
    exact hsame

/-- The actual removed and inserted vertices lie in the same proper side,
while the opposite side is fixed by the preceding theorem. -/
theorem side_footprint (h : ProperStep i b L K) (hbound : 5 ≤ bound)
    (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v) :
    ∃ u v : V, u ∈ L.vertices ∧ v ∉ L.vertices ∧
      K.vertices = insert v (L.vertices.erase u) ∧ v ∈ L.side i b ∧ u ∈ K.side i b := by
  cases h with
  | intro hL hi j p hp v hv a ha hl hm hr hvS hproper =>
    refine ⟨p.walk.getVert (a + 1), v, ?_, hv, flip_vertices hL j p hp v hv a ha hl hr, hvS, ?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [branch_some j p hp]
      exact List.mem_toFinset.mpr (p.walk.getVert_mem_support (a + 1))
    · exact (hL.flip_sides hbound hinj horder hdegree i hi j p hp v hv a ha hl hm hr b).2.mpr hproper

end HadwigerConstant.Linkage.ThomasWollan.Partial.ProperStep
