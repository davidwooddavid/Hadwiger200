import HadwigerConstant.Knitting.Definitions
import HadwigerConstant.Knitting.Contained
import HadwigerConstant.Graph.GroupPorts
import HadwigerConstant.Graph.ConnectedUnions
import HadwigerConstant.Paths.Systems

/-!
# Transport of terminal realisations along disjoint paths

This is the connected-set construction in Section4's transport observation.
The paths start at the original terminals and meet the destination piece
only at their ends. A realisation of the transported groups inside that
piece is extended by the corresponding paths. The full disjointness proof
includes intersections between path interiors and destination branches.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths
open scoped Classical
universe u v
variable {V : Type u} [DecidableEq V] {I : Type v} {G : SimpleGraph V}
variable {S : Finset V} {K : Set V}

/-- The terminal groups obtained by transporting each original terminal
along its own path to the piece. -/
noncomputable def transportedGroups (groups : I → Finset S) (path : S → GraphPath G)
    (hfinish : ∀ x, (path x).finish ∈ K) : I → Finset K :=
  fun i => (groups i).image (fun x => ⟨(path x).finish, hfinish x⟩)

/-- Disjoint paths have distinct endpoints, so transport preserves group sizes. -/
lemma transportedGroups_card (groups : I → Finset S) (path : S → GraphPath G)
    (hfinish : ∀ x, (path x).finish ∈ K)
    (hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices) (i : I) :
    (transportedGroups groups path hfinish i).card = (groups i).card := by
  apply Finset.card_image_of_injective
  intro x y heq
  by_contra hne
  have hv : (path x).finish = (path y).finish := congrArg Subtype.val heq
  apply Set.disjoint_left.mp (hdisjoint hne) (path x).finish_mem
  rw [hv]
  exact (path y).finish_mem

/-- A realisation inside the destination piece transports back along the paths. -/
theorem transport_realisation_contained (groups : I → Finset S) (path : S → GraphPath G)
    (hstart : ∀ x, (path x).start = x.val)
    (hfinish : ∀ x, (path x).finish ∈ K)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices)
    (R : TerminalRealisation (G.induce K) (transportedGroups groups path hfinish)) :
    Nonempty (ContainedRealisation G (K ∪ {v | ∃ x : S, v ∈ (path x).vertices})
      (fun i => (groups i).image Subtype.val)) := by
  let inside (i : I) : Set V := Subtype.val '' R.model.branch i
  have hinK (i : I) : inside i ⊆ K := by rintro v ⟨x, _, rfl⟩; exact x.property
  have hinConnected (i : I) : (G.induce (inside i)).Connected :=
    connected_induce_subtype_image (R.model.connected i)
  have hinDisjoint : Pairwise fun i j => Disjoint (inside i) (inside j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro v ⟨x, hx, hxeq⟩ ⟨y, hy, hyeq⟩
    have hxy : x = y := Subtype.ext (hxeq.trans hyeq.symm)
    subst y
    exact Set.disjoint_left.mp (R.model.disjoint hij) hx hy
  have hend (i : I) (x : S) (hx : x ∈ groups i) : (path x).finish ∈ inside i := by
    exact ⟨⟨(path x).finish, hfinish x⟩,
      R.contains i (Finset.mem_image.mpr ⟨x, hx, rfl⟩), rfl⟩
  have hgroupdisjoint : Pairwise fun i j => Disjoint (groups i) (groups j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact Set.disjoint_left.mp (hinDisjoint hij) (hend i x hxi) (hend j x hxj)
  let branch (i : I) : Set V := inside i ∪ {v | ∃ x ∈ groups i, v ∈ (path x).vertices}
  have hinsidepath (i j : I) (hij : i ≠ j) (x : S) (hx : x ∈ groups j) :
      Disjoint (inside i) (path x).vertices := by
    apply Set.disjoint_left.mpr
    intro v hvi hvp
    have heq := hstrict x v hvp (hinK i hvi)
    rw [heq] at hvi
    exact Set.disjoint_left.mp (hinDisjoint hij) hvi (hend j x hx)
  refine ⟨
    { model :=
        { branch := branch
          connected := ?_
          disjoint := ?_
          adjacent := by intro i j h; exact h.elim }
      contains := ?_
      within := ?_ }⟩
  · intro i
    have hc := connected_union_attached (inside i)
      (fun x : groups i => (path x.val).vertices) (hinConnected i)
      (fun x => (path x.val).connected_vertices)
      (fun x => ⟨(path x.val).finish, hend i x.val x.property, (path x.val).finish_mem⟩)
    have heq : branch i = inside i ∪ {v | ∃ x : groups i, v ∈ (path x.val).vertices} := by
      ext v
      simp only [branch, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (hv | ⟨x, hx, hv⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨⟨x, hx⟩, hv⟩
      · rintro (hv | ⟨x, hv⟩)
        · exact Or.inl hv
        · exact Or.inr ⟨x.val, x.property, hv⟩
    rw [heq]
    exact hc

  · intro i j hij
    apply Set.disjoint_left.mpr
    intro v hvi hvj
    rcases hvi with hvi | ⟨x, hx, hvx⟩
    · rcases hvj with hvj | ⟨y, hy, hvy⟩
      · exact Set.disjoint_left.mp (hinDisjoint hij) hvi hvj
      · exact Set.disjoint_left.mp (hinsidepath i j hij y hy) hvi hvy
    · rcases hvj with hvj | ⟨y, hy, hvy⟩
      · exact Set.disjoint_left.mp (hinsidepath j i hij.symm x hx) hvj hvx
      · have hxy : x ≠ y := by
          intro hxy
          subst y
          exact Finset.disjoint_left.mp (hgroupdisjoint hij) hx hy
        exact Set.disjoint_left.mp (hdisjoint hxy) hvx hvy
  · intro i v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact Or.inr ⟨x, hx, hstart x ▸ (path x).start_mem⟩

  · intro i v hv
    rcases hv with hv | ⟨x, _, hv⟩
    · exact Or.inl (hinK i hv)
    · exact Or.inr ⟨x, hv⟩

/-- Forgetting the explicit union containment gives the original transport
interface used by the universal-piece argument. -/
theorem transport_realisation (groups : I → Finset S) (path : S → GraphPath G)
    (hstart : ∀ x, (path x).start = x.val)
    (hfinish : ∀ x, (path x).finish ∈ K)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise fun x y => Disjoint (path x).vertices (path y).vertices)
    (R : TerminalRealisation (G.induce K) (transportedGroups groups path hfinish)) :
    Nonempty (TerminalRealisation G (fun i => (groups i).image Subtype.val)) := by
  obtain ⟨R⟩ := transport_realisation_contained groups path hstart hfinish hstrict hdisjoint R
  exact ⟨R.toTerminalRealisation⟩

end HadwigerConstant.Knitting
