import HadwigerConstant.RootedHosts.ProtectedDefinitions
import HadwigerConstant.Knitting.EdgeMonotonicity

/-! # Lifting the same protected sets when graph edges are restored -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u
variable {V : Type u} {G H : SimpleGraph V} {k ell Δ r : ℕ} {roots : Fin k → V}

lemma RootAttached.mono_edges {R C : Finset V} (h : RootAttached G R C) (hGH : G ≤ H) :
    RootAttached H R C := by
  intro v
  obtain ⟨w, hwR, hvw⟩ := h v
  let f : G.induce (C : Set V) →g H.induce (C : Set V) :=
    { toFun := id, map_rel' := fun h => hGH h }
  exact ⟨w, hwR, hvw.map f⟩

noncomputable def ProtectedOutput.mono_edges {C : Fin ell → Finset V}
    (D : ProtectedOutput (G := G) roots C Δ r) (hGH : G ≤ H) :
    ProtectedOutput (G := H) roots C Δ r where
  model := D.model.mono_host hGH
  rooted := D.rooted
  source := D.source
  contains := D.contains
  avoids_roots := D.avoids_roots
  misses i := by
    have hSubset :
        (Finset.univ.filter fun h => ¬ AdjacentSets H (D.model.branch (.inl i)) (D.model.branch (.inr h))) ⊆
        (Finset.univ.filter fun h => ¬ AdjacentSets G (D.model.branch (.inl i)) (D.model.branch (.inr h))) := by
      intro h hh
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hAdj
      obtain ⟨x, hx, y, hy, hxy⟩ := hAdj
      exact (Finset.mem_filter.mp hh).2 ⟨x, hx, y, hy, hGH hxy⟩
    exact (Finset.card_le_card hSubset).trans (D.misses i)

assert_no_sorry RootAttached.mono_edges
assert_no_sorry ProtectedOutput.mono_edges
end HadwigerConstant.RootedHosts
