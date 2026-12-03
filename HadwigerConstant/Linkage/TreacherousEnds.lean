import HadwigerConstant.Linkage.Treacherous

/-! # Actual treacherous vertices are not prescribed terminals -/
set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L : Partial G ends bound} {i : Fin k}

lemma Treacherous.not_end {u v : V} (htr : L.Treacherous i u v) (j : Fin k) (b : Bool) : u ≠ ends j b := by
  intro hue
  obtain ⟨l, p, hp, a, ha, hu, hv, hadj, hl, hr, huniq⟩ := htr
  have huB : u ∈ L.branch l := by
    rw [branch_some l p hp, hu]
    exact List.mem_toFinset.mpr (p.walk.getVert_mem_support _)
  have huBj : u ∈ L.branch j := hue.symm ▸ L.endpoint_mem_branch j b
  have hlj : l = j := by
    by_contra hlj
    exact Finset.disjoint_left.mp (L.disjoint hlj) huB huBj
  subst j
  cases b
  · have hpos : p.walk.getVert (a + 1) = p.walk.getVert 0 := by
      rw [← hu, hue, SimpleGraph.Walk.getVert_zero, L.start l p hp]
    have hidx : a + 1 = 0 := p.simple.getVert_injOn (by change a + 1 ≤ p.length; omega)
      (by change 0 ≤ p.length; omega) hpos
    omega
  · have hpos : p.walk.getVert (a + 1) = p.walk.getVert p.length := by
      rw [← hu, hue]
      change ends l true = p.walk.getVert p.walk.length
      rw [SimpleGraph.Walk.getVert_length, L.finish l p hp]
    have hidx : a + 1 = p.length := p.simple.getVert_injOn (by change a + 1 ≤ p.length; omega)
      (by change p.length ≤ p.length; rfl) hpos
    omega

end HadwigerConstant.Linkage.ThomasWollan.Partial
