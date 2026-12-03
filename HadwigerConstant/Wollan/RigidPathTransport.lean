import HadwigerConstant.Wollan.Rigidity
import HadwigerConstant.Wollan.PathTransport
import HadwigerConstant.Knitting.InducedPaths

/-!
# Actual near-side paths into an arbitrary rigid far side

This is the path transport in Wollan's equal-order rigidity argument.
The lifted path interiors avoid the old far side. All branch sets stay
within the specified enlarged far side, retaining original root names.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph Paths Knitting
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [DecidableEq V] [Fintype W]
  {G : SimpleGraph V} {F : SimpleGraph W}

theorem targetGoodWithin_of_rigid_induced_system (R : Separation G)
    (hcard : R.order ≤ Fintype.card W) (hR : Rigid F R) (S : Finset (R.left : Set V))
    (Q : PathSystem (G.induce (R.left : Set V)) (S : Set (R.left : Set V))
      ((R.separator.subtype (fun v => v ∈ (R.left : Set V))) : Set (R.left : Set V)) S.card)
    (hstrict : ∀ i v, v ∈ (Q.path i).vertices →
      v ∈ R.separator.subtype (fun v => v ∈ (R.left : Set V)) → v = (Q.path i).finish)
    (L : Set V) (hBL : (R.right : Set V) ⊆ L)
    (hpaths : ∀ i, (liftInducedPath (Q.path i)).vertices ⊆ L) :
    TargetGoodWithin G L (S.image Subtype.val) F := by
  have hgoodB : TargetGoodWithin G (R.right : Set V) R.separator F := Rigid.within F hR
  obtain ⟨index, _, hstart, hdisjoint⟩ := lift_induced_path_family S _ Q
  let path (x : S.image Subtype.val) := liftInducedPath (Q.path (index x))
  have hfinishX (x : S.image Subtype.val) : (path x).finish ∈ R.separator :=
    Finset.mem_subtype.mp (Q.finish_mem (index x))
  have hstrict' (x : S.image Subtype.val) (v : V)
      (hv : v ∈ (path x).vertices) (hvB : v ∈ (R.right : Set V)) :
      v = (path x).finish := by
    obtain ⟨w, hw, hwv⟩ := (liftInducedPath_vertices (Q.path (index x))) ▸ hv
    have hwB : w.val ∈ R.right := hwv ▸ hvB
    have hwX : w ∈ R.separator.subtype (fun v => v ∈ (R.left : Set V)) :=
      Finset.mem_subtype.mpr (Finset.mem_inter.mpr ⟨w.property, hwB⟩)
    have heq := hstrict (index x) w hw hwX
    exact hwv.symm.trans (congrArg Subtype.val heq)
  exact targetGoodWithin_of_paths hcard hgoodB path hstart hfinishX
    hstrict' hdisjoint hBL (fun x => hpaths (index x))

end HadwigerConstant.Wollan
