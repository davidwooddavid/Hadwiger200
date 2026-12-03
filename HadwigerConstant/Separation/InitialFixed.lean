import HadwigerConstant.Separation.InitialSystem

/-!
# The fixed-root interpretation of the retained one-vertex paths

The zero members are exactly the original roots in the initial region.
All positive members avoid those fixed roots. Thus keeping zero members
and taking empty fixed set retains exactly the footprint of the paper's
fixed-root convention, and gives the same shortened positive family.
-/

set_option autoImplicit false
namespace HadwigerConstant.Separation.MinimumInitialSystem
open Graph History Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a : ℕ} {H : Finset V} {roots : Fin a → V}
variable (Q : MinimumInitialSystem G H roots)

omit [Fintype V] in
theorem length_zero_iff_start_in_region (i : Fin a) :
    (Q.global.path i).length = 0 ↔ (Q.global.path i).start ∈ H := by
  constructor
  · intro h
    have he := (Q.global.path i).walk.eq_of_length_eq_zero h
    rw [he]
    exact (mem_liftFinset _ _ _).mp (Q.system.finish_mem i)
  · intro h
    have he := Q.minimum.finish_unique Q.system i (Q.system.path i).start
      (Q.system.path i).start_mem ((mem_liftFinset _ _ _).mpr h)
    have heGlobal : (Q.global.path i).start = (Q.global.path i).finish := congrArg Subtype.val he
    exact ((Q.global.path i).simple.nil_iff_eq.mpr heGlobal).length_eq_zero

omit [Fintype V] in
theorem root_in_region_iff_zero (i : Fin a) :
    roots i ∈ H ↔ (Q.global.path (Q.rootIndex i)).length = 0 := by
  rw [Q.length_zero_iff_start_in_region, Q.rootIndex_start]

omit [Fintype V] in
theorem zero_path_vertices (i : Fin a) (hi : (Q.global.path i).length = 0) :
    (Q.global.path i).vertices = {(Q.global.path i).start} := by
  have hnil := (Q.global.path i).walk.length_eq_zero_iff.mp hi
  have hs := SimpleGraph.Walk.nil_iff_support_eq.mp hnil
  ext v
  change v ∈ (Q.global.path i).walk.support ↔ v ∈ ({(Q.global.path i).start} : Set V)
  rw [hs]
  simp

omit [Fintype V] in
theorem positive_path_avoids_fixed_roots (i : Fin a) (hi : 0 < (Q.global.path i).length)
    (v : V) (hv : v ∈ (Q.global.path i).vertices) (hvR : v ∈ Set.range roots) (hvH : v ∈ H) : False := by
  change v ∈ (liftPath G (((∅ : Finset V) : Set V)ᶜ) (Q.system.path i)).vertices at hv
  rw [liftPath_vertices] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have he := Q.minimum.start_unique Q.system i w hw hvR
  have hstartH : (Q.global.path i).start ∈ H := by
    change (Q.system.path i).start.val ∈ H
    rw [← he]
    exact hvH
  have hzero := (Q.length_zero_iff_start_in_region i).mpr hstartH
  omega

/-- Removing exactly the zero members leaves the paper's fixed-root
footprint, with no extra vertices or changed positive path. -/
theorem footprint_decomposition : (Q.footprint : Set V) =
    (Set.range roots ∩ (H : Set V)) ∪
      {v | ∃ i : Fin a, 0 < (Q.global.path i).length ∧ v ∈ (Q.global.path i).vertices} := by
  ext v
  constructor
  · intro hv
    obtain ⟨i, hi⟩ := (MinCost.mem_systemVertices Q.global v).mp hv
    by_cases hzero : (Q.global.path i).length = 0
    · rw [Q.zero_path_vertices i hzero] at hi
      have he : v = (Q.global.path i).start := Set.mem_singleton_iff.mp hi
      refine Or.inl ⟨?_, ?_⟩
      · rw [he, Q.startLabel_spec i]
        exact ⟨Q.startLabel i, rfl⟩
      · rw [he]
        exact (Q.length_zero_iff_start_in_region i).mp hzero
    · exact Or.inr ⟨i, by omega, hi⟩
  · rintro (⟨⟨i, rfl⟩, _hvH⟩ | ⟨i, _hi, hv⟩)
    · apply (MinCost.mem_systemVertices Q.global _).mpr
      refine ⟨Q.rootIndex i, ?_⟩
      rw [← Q.rootIndex_start i]
      exact (Q.global.path _).start_mem
    · exact (MinCost.mem_systemVertices Q.global v).mpr ⟨i, hv⟩

assert_no_sorry length_zero_iff_start_in_region
assert_no_sorry root_in_region_iff_zero
assert_no_sorry zero_path_vertices
assert_no_sorry positive_path_avoids_fixed_roots
assert_no_sorry footprint_decomposition
#print axioms footprint_decomposition
end HadwigerConstant.Separation.MinimumInitialSystem
