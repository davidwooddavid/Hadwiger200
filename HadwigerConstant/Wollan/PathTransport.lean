import HadwigerConstant.Wollan.ContainedTargets
import HadwigerConstant.Wollan.IndexedLabelling
import HadwigerConstant.Graph.ConnectedUnions
import HadwigerConstant.Paths.Systems

/-!
# Transporting arbitrary partial rooted targets along actual paths

Wollan's equal-order rigidity case and universal-subgraph argument use
disjoint paths that meet the rigid piece only at their ends. Prescribed
target labels are extended to all roots in that piece and then the paths
are attached to the corresponding actual model branches.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Paths
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W]
  {G : SimpleGraph V} {F : SimpleGraph W} {X Y : Finset V} {K L : Set V}

theorem targetGoodWithin_of_paths (hY : Y.card ≤ Fintype.card W)
    (hgood : TargetGoodWithin G K Y F) (path : X → GraphPath G)
    (hstart : ∀ x, (path x).start = x.val)
    (hfinish : ∀ x, (path x).finish ∈ Y)
    (hstrict : ∀ x v, v ∈ (path x).vertices → v ∈ K → v = (path x).finish)
    (hdisjoint : Pairwise (fun x y => Disjoint (path x).vertices (path y).vertices))
    (hKL : K ⊆ L) (hpaths : ∀ x, (path x).vertices ⊆ L) :
    TargetGoodWithin G L X F := by
  let e : X ↪ Y :=
    { toFun x := ⟨(path x).finish, hfinish x⟩
      inj' := by
        intro x y he
        by_contra hne
        have hval := congrArg Subtype.val he
        change (path x).finish = (path y).finish at hval
        exact Set.disjoint_left.mp (hdisjoint hne) (path x).finish_mem
          (by rw [hval]; exact (path y).finish_mem) }
  intro pi
  have hcard : Fintype.card Y ≤ Fintype.card W := by simpa only [Fintype.card_coe] using hY
  obtain ⟨phi, hphi⟩ := exists_embedding_extending_indexed hcard e pi
  obtain ⟨U, hrU, hU⟩ := hgood phi
  let N : MinorModel G (F.comap pi) :=
    { branch x := U.branch (e x)
      connected x := U.connected (e x)
      disjoint := fun _ _ hne => U.disjoint (fun he => hne (e.injective he))
      adjacent := by
        intro x y hxy
        apply U.adjacent (e x) (e y)
        change F.Adj (phi (e x)) (phi (e y))
        rw [hphi x, hphi y]
        exact hxy }
  have hEnd (x : X) : (path x).finish ∈ N.branch x := hrU (e x)
  have hNK (x : X) : N.branch x ⊆ K := hU (e x)
  have hCross (x y : X) (hxy : x ≠ y) : Disjoint (N.branch x) (path y).vertices := by
    apply Set.disjoint_left.mpr
    intro v hvN hvP
    have he := hstrict y v hvP (hNK x hvN)
    exact Set.disjoint_left.mp (N.disjoint hxy) (he ▸ hvN) (hEnd y)
  refine ⟨{
    branch x := N.branch x ∪ (path x).vertices
    connected x := SimpleGraph.induce_union_connected (N.connected x).preconnected
      (path x).connected_vertices.preconnected ⟨(path x).finish, hEnd x, (path x).finish_mem⟩
    disjoint := ?_
    adjacent := ?_ }, ?_, ?_⟩
  · intro x y hxy
    apply Set.disjoint_left.mpr
    intro v hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Set.disjoint_left.mp (N.disjoint hxy) hx hy
    · exact Set.disjoint_left.mp (hCross x y hxy) hx hy
    · exact Set.disjoint_left.mp (hCross y x hxy.symm) hy hx
    · exact Set.disjoint_left.mp (hdisjoint hxy) hx hy
  · intro x y hxy
    obtain ⟨a, ha, b, hb, hab⟩ := N.adjacent x y hxy
    exact ⟨a, Or.inl ha, b, Or.inl hb, hab⟩
  · intro x
    exact Or.inr (hstart x ▸ (path x).start_mem)
  · intro x v hv
    rcases hv with hv | hv
    · exact hKL (hNK x hv)
    · exact hpaths x hv

end HadwigerConstant.Wollan
