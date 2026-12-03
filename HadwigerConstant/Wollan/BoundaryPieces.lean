import HadwigerConstant.ReedSeymour.InducedComponents
import HadwigerConstant.Graph.ConnectedUnions

/-!
# Actual connected pieces with one marked boundary vertex each

In Wollan Lemma3.2, each old model branch is split into connected pieces
at its boundary vertices. Components outside the boundary are assigned
to an adjacent boundary vertex. The pieces keep their actual vertices.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph ReedSeymour
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {S B : Finset V}

noncomputable def boundaryPiece (Q : Finpartition (S \ B)) (owner : Q.parts → B)
    (b : B) : Finset V :=
  insert b.val ((Finset.univ.filter (fun C => owner C = b)).biUnion (fun C => C.val))

theorem mem_boundaryPiece (Q : Finpartition (S \ B)) (owner : Q.parts → B)
    (b : B) (v : V) : v ∈ boundaryPiece Q owner b ↔
      v = b.val ∨ ∃ C : Q.parts, owner C = b ∧ v ∈ C.val := by
  simp only [boundaryPiece, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]

theorem boundaryPiece_subset (hBS : B ⊆ S) (Q : Finpartition (S \ B))
    (owner : Q.parts → B) (b : B) : boundaryPiece Q owner b ⊆ S := by
  intro v hv
  rcases (mem_boundaryPiece Q owner b v).mp hv with rfl | ⟨C, _, hvC⟩
  · exact hBS b.property
  · exact (Finset.mem_sdiff.mp (Q.subset C.property hvC)).1

theorem boundaryPiece_boundary (Q : Finpartition (S \ B)) (owner : Q.parts → B)
    (b : B) {v : V} (hv : v ∈ boundaryPiece Q owner b) (hvB : v ∈ B) : v = b.val := by
  rcases (mem_boundaryPiece Q owner b v).mp hv with he | ⟨C, _, hvC⟩
  · exact he
  · exact ((Finset.mem_sdiff.mp (Q.subset C.property hvC)).2 hvB).elim

theorem boundaryPiece_cover (Q : Finpartition (S \ B)) (owner : Q.parts → B)
    {v : V} (hv : v ∈ S) : ∃ b : B, v ∈ boundaryPiece Q owner b := by
  by_cases hvB : v ∈ B
  · exact ⟨⟨v, hvB⟩, (mem_boundaryPiece Q owner _ _).mpr (Or.inl rfl)⟩
  · obtain ⟨C, hC, hvC⟩ := Q.exists_mem (Finset.mem_sdiff.mpr ⟨hv, hvB⟩)
    exact ⟨owner ⟨C, hC⟩, (mem_boundaryPiece Q owner _ _).mpr
      (Or.inr ⟨⟨C, hC⟩, rfl, hvC⟩)⟩

theorem boundaryPiece_disjoint (Q : Finpartition (S \ B)) (owner : Q.parts → B) :
    Pairwise (fun b c => Disjoint (boundaryPiece Q owner b) (boundaryPiece Q owner c)) := by
  intro b c hbc
  apply Finset.disjoint_left.mpr
  intro v hvb hvc
  by_cases hvB : v ∈ B
  · exact hbc (Subtype.ext ((boundaryPiece_boundary Q owner b hvb hvB).symm.trans
      (boundaryPiece_boundary Q owner c hvc hvB)))
  · have getC (d : B) (hvd : v ∈ boundaryPiece Q owner d) :
        ∃ C : Q.parts, owner C = d ∧ v ∈ C.val := by
      rcases (mem_boundaryPiece Q owner d v).mp hvd with he | h
      · exact (hvB (he.symm ▸ d.property)).elim
      · exact h
    obtain ⟨C, hCb, hvC⟩ := getC b hvb
    obtain ⟨D, hDc, hvD⟩ := getC c hvc
    have he : C = D := Subtype.ext (Q.eq_of_mem_parts C.property D.property hvC hvD)
    exact hbc (hCb.symm.trans ((congrArg owner he).trans hDc))

theorem boundaryPiece_connected (Q : Finpartition (S \ B)) (owner : Q.parts → B)
    (hQ : ConnectedParts G Q)
    (hEdge : ∀ C : Q.parts, ∃ v ∈ C.val, G.Adj (owner C).val v) (b : B) :
    (G.induce (boundaryPiece Q owner b : Set V)).Connected := by
  have hb : b.val ∈ boundaryPiece Q owner b := (mem_boundaryPiece Q owner _ _).mpr (Or.inl rfl)
  apply G.induce_connected_of_patches b.val hb
  intro v hv
  rcases (mem_boundaryPiece Q owner b v).mp hv with rfl | ⟨C, hCb, hvC⟩
  · refine ⟨{b.val}, ?_, Set.mem_singleton _, Set.mem_singleton _, ?_⟩
    · intro x hx
      exact (Set.mem_singleton_iff.mp hx) ▸ hb
    · exact SimpleGraph.Reachable.refl _
  · obtain ⟨z, hzC, hbz⟩ := hEdge C
    rw [hCb] at hbz
    let T : Set V := {b.val} ∪ (C.val : Set V)
    have hT : (G.induce T).Connected :=
      SimpleGraph.connected_induce_union ((singletonCliqueModel G b.val).connected 0).preconnected
        (hQ C).preconnected (Set.mem_singleton _) hzC hbz
    have hsub : T ⊆ (boundaryPiece Q owner b : Set V) := by
      intro x hx
      rcases hx with hx | hx
      · exact (mem_boundaryPiece Q owner b x).mpr (Or.inl (Set.mem_singleton_iff.mp hx))
      · exact (mem_boundaryPiece Q owner b x).mpr (Or.inr ⟨C, hCb, hx⟩)
    exact ⟨T, hsub, Or.inl (Set.mem_singleton _), Or.inr hvC, hT.preconnected _ _⟩

end HadwigerConstant.Wollan
