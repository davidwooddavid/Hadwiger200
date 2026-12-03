import HadwigerConstant.ReedSeymour.OddPathEggAttach

/-!
# The exact weighted odd induced-path absorption

This is the subproof of Reed--Seymour Claim(1). The path has even vertex
count. Its heavier alternating class avoids the contact at the first or
last vertex, so one of the two neighbouring eggs absorbs the full path.
All vertex sets, stable yolks and weight identities are literal.
-/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Paths Graph
open scoped Classical BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

noncomputable def neighbourContact (G : SimpleGraph V) (X A : Finset V) : Finset V :=
  X.filter (fun v => ∃ a ∈ A, G.Adj v a)

theorem pathVertexSet_coe (p : GraphPath G) : (pathVertexSet p : Set V) = p.vertices := by
  ext v
  simp only [pathVertexSet, Finset.mem_coe, List.mem_toFinset, GraphPath.vertices, Set.mem_setOf_eq]

theorem odd_induced_path_absorption (w : V → ℝ) {X A B : Finset V}
    (hA : IsEgg G w A) (hB : IsEgg G w B)
    (hXA : Disjoint X A) (hXB : Disjoint X B)
    (p : GraphPath G)
    (hP : IsInducedConnector G X (neighbourContact G X A) (neighbourContact G X B) p)
    (hOdd : Odd p.length) :
    IsEgg G w (A ∪ pathVertexSet p) ∨ IsEgg G w (B ∪ pathVertexSet p) := by
  have hT : (G.induce (pathVertexSet p : Set V)).Connected := by
    rw [pathVertexSet_coe]
    exact p.connected_vertices
  have hTX : pathVertexSet p ⊆ X := by
    intro v hv
    exact hP.within (List.mem_toFinset.mp hv)
  have hAT : Disjoint A (pathVertexSet p) := hXA.symm.mono (Finset.Subset.refl _) hTX
  have hBT : Disjoint B (pathVertexSet p) := hXB.symm.mono (Finset.Subset.refl _) hTX
  have hNoA : ∀ x ∈ A, ∀ y ∈ pathParityClass p 1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hyP : y ∈ p.vertices := List.mem_toFinset.mp (pathParityClass_subset p 1 hy)
    have hyN : y ∈ neighbourContact G X A :=
      Finset.mem_filter.mpr ⟨hP.within hyP, x, hx, hxy.symm⟩
    have he := hP.start_unique y hyP hyN
    exact pathParityClass_one_avoids_start p (he ▸ hy)
  have hNoB : ∀ x ∈ B, ∀ y ∈ pathParityClass p 0, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hyP : y ∈ p.vertices := List.mem_toFinset.mp (pathParityClass_subset p 0 hy)
    have hyN : y ∈ neighbourContact G X B :=
      Finset.mem_filter.mpr ⟨hP.within hyP, x, hx, hxy.symm⟩
    have he := hP.finish_unique y hyP hyN
    exact pathParityClass_zero_avoids_finish p hOdd (he ▸ hy)
  have hEdgeA : ∃ a ∈ A, ∃ t ∈ pathVertexSet p, G.Adj a t := by
    obtain ⟨a, ha, hpa⟩ := (Finset.mem_filter.mp hP.start_mem).2
    exact ⟨a, ha, p.start, List.mem_toFinset.mpr p.walk.start_mem_support, hpa.symm⟩
  have hEdgeB : ∃ b ∈ B, ∃ t ∈ pathVertexSet p, G.Adj b t := by
    obtain ⟨b, hb, hpb⟩ := (Finset.mem_filter.mp hP.finish_mem).2
    exact ⟨b, hb, p.finish, List.mem_toFinset.mpr p.walk.end_mem_support, hpb.symm⟩
  have hsum := pathParityClasses_weight p w
  by_cases hle : vertexWeight w (pathParityClass p 0) ≤ vertexWeight w (pathParityClass p 1)
  · exact Or.inl (egg_attach_stable_half w hA hT hAT (pathParityClass_subset p 1)
      (pathParityClass_independent p hP.chordless 1) (by linarith) hNoA hEdgeA)
  · exact Or.inr (egg_attach_stable_half w hB hT hBT (pathParityClass_subset p 0)
      (pathParityClass_independent p hP.chordless 0) (by linarith) hNoB hEdgeB)

end HadwigerConstant.ReedSeymour
