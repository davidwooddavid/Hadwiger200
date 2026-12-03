import HadwigerConstant.Knitting.UniversalObstruction
import HadwigerConstant.Knitting.ContainedGoodTransport
import HadwigerConstant.Knitting.InducedPaths

/-!
# Transport from induced near-side paths into a rigid far side

In the equal-order case of Section4, the old separator is the target
set inside G[A]. Lifting retains each actual path and root name. A
lifted path meets B only in its final separator vertex, because every
one of its vertices lies in A. Goodness is therefore transported
inside the specified enlarged far side.
-/

set_option autoImplicit false
namespace HadwigerConstant.Knitting

open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The exact path transport used for both the full-packing contradiction
and the final minimum-cut tails in the equal-order rigid case. -/
theorem goodWithin_of_rigid_induced_system (R : Separation G) {a s : ℕ}
    (hs : 1 ≤ s) (hR : Rigid R a s) (S : Finset (R.left : Set V))
    (Q : PathSystem (G.induce (R.left : Set V)) (S : Set (R.left : Set V))
      ((R.separator.subtype (fun v => v ∈ (R.left : Set V))) : Set (R.left : Set V)) S.card)
    (hstrict : ∀ i v, v ∈ (Q.path i).vertices →
      v ∈ R.separator.subtype (fun v => v ∈ (R.left : Set V)) → v = (Q.path i).finish)
    (L : Set V) (hBL : (R.right : Set V) ⊆ L)
    (hpaths : ∀ i, (liftInducedPath (Q.path i)).vertices ⊆ L) :
    GoodWithin G L (S.image Subtype.val) a s := by
  have hgoodB : GoodWithin G (R.right : Set V) R.separator a s :=
    goodWithin_of_induced R.separator (fun _ h => (Finset.mem_inter.mp h).2) hs hR
  obtain ⟨index, _, hstart, hdisjoint⟩ := lift_induced_path_family S _ Q
  let path (x : S.image Subtype.val) := liftInducedPath (Q.path (index x))
  have hfinishX (x : S.image Subtype.val) : (path x).finish ∈ R.separator :=
    Finset.mem_subtype.mp (Q.finish_mem (index x))
  have hfinish (x : S.image Subtype.val) : (path x).finish ∈ (R.right : Set V) :=
    (Finset.mem_inter.mp (hfinishX x)).2
  have hstrict' (x : S.image Subtype.val) (v : V)
      (hv : v ∈ (path x).vertices) (hvB : v ∈ (R.right : Set V)) :
      v = (path x).finish := by
    obtain ⟨w, hw, hwv⟩ := (liftInducedPath_vertices (Q.path (index x))) ▸ hv
    have hwB : w.val ∈ R.right := hwv ▸ hvB
    have hwX : w ∈ R.separator.subtype (fun v => v ∈ (R.left : Set V)) :=
      Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨w.property, hwB⟩)
    have heq := hstrict (index x) w hw hwX
    exact hwv.symm.trans (congrArg Subtype.val heq)
  exact goodWithin_of_paths_to_good_piece hs hgoodB path hstart hfinish hfinishX
    hstrict' hdisjoint hBL (fun x => hpaths (index x))

end HadwigerConstant.Knitting
