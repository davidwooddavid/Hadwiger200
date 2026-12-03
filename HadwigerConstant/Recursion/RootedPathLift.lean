import HadwigerConstant.Graph.GroupPorts
import HadwigerConstant.Paths.Systems

/-! # Extending an actual rooted minor along disjoint paths into an induced piece -/

set_option autoImplicit false
namespace HadwigerConstant.Recursion
open Graph Paths
open scoped Classical
universe u v
variable {V : Type u} {I : Type v} {G : SimpleGraph V} {K : SimpleGraph I} {A : Set V}

/-- Every original minor edge survives because both endpoint branches
are retained whole when the corresponding incoming paths are appended. -/
noncomputable def attach_root_paths (M : MinorModel (G.induce A) K) (path : I → GraphPath G)
    (hfinish : ∀ i, (path i).finish ∈ A)
    (hEnd : ∀ i, (⟨(path i).finish, hfinish i⟩ : A) ∈ M.branch i)
    (hStrict : ∀ i v, v ∈ (path i).vertices → v ∈ A → v = (path i).finish)
    (hDisjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices) : MinorModel G K := by
  let inside (i : I) : Set V := Subtype.val '' M.branch i
  have hInsideA (i) : inside i ⊆ A := by rintro v ⟨w, _hw, rfl⟩; exact w.property
  have hInsideD : Pairwise fun i j => Disjoint (inside i) (inside j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
    have he : x = y := Subtype.ext (hxv.trans hyv.symm)
    subst y
    exact Set.disjoint_left.mp (M.disjoint hij) hx hy
  have hEndInside (i) : (path i).finish ∈ inside i := ⟨_, hEnd i, rfl⟩
  have hCross (i j : I) (hij : i ≠ j) : Disjoint (path i).vertices (inside j) := by
    apply Set.disjoint_left.mpr
    intro v hvP hvJ
    have he := hStrict i v hvP (hInsideA j hvJ)
    exact Set.disjoint_left.mp (hInsideD hij) (hEndInside i) (he ▸ hvJ)
  refine
    { branch := fun i => inside i ∪ (path i).vertices
      connected := fun i => SimpleGraph.induce_union_connected
        (connected_induce_subtype_image (M.connected i)).preconnected
        (path i).connected_vertices.preconnected ⟨_, hEndInside i, (path i).finish_mem⟩
      disjoint := ?_
      adjacent := ?_ }
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hvI hvJ
    rcases hvI with hvI | hvI
    · rcases hvJ with hvJ | hvJ
      · exact Set.disjoint_left.mp (hInsideD hij) hvI hvJ
      · exact Set.disjoint_left.mp (hCross j i hij.symm) hvJ hvI
    · rcases hvJ with hvJ | hvJ
      · exact Set.disjoint_left.mp (hCross i j hij) hvI hvJ
      · exact Set.disjoint_left.mp (hDisjoint hij) hvI hvJ
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent i j hij
    exact ⟨x.val, Or.inl ⟨x, hx, rfl⟩, y.val, Or.inl ⟨y, hy, rfl⟩, hxy⟩

lemma attach_root_paths_rooted (M : MinorModel (G.induce A) K) (path : I → GraphPath G)
    (hfinish : ∀ i, (path i).finish ∈ A)
    (hEnd : ∀ i, (⟨(path i).finish, hfinish i⟩ : A) ∈ M.branch i)
    (hStrict : ∀ i v, v ∈ (path i).vertices → v ∈ A → v = (path i).finish)
    (hDisjoint : Pairwise fun i j => Disjoint (path i).vertices (path j).vertices) :
    (attach_root_paths M path hfinish hEnd hStrict hDisjoint).RootedAt (fun i => (path i).start) :=
  fun i => Or.inr (path i).start_mem

assert_no_sorry attach_root_paths
assert_no_sorry attach_root_paths_rooted
#print axioms attach_root_paths
end HadwigerConstant.Recursion
