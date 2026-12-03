import HadwigerConstant.Graph.Woven
import HadwigerConstant.Knitting.EdgeMonotonicity
import HadwigerConstant.Paths.Maps

/-!
# Preserving wovenness when edges are added

Section8 passes extracted subgraphs to their induced supergraphs on the
same vertices. The actual clique branches and linkage supports remain
unchanged under this passage, including every permitted root/path overlap.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G H : SimpleGraph V}

/-- Adding edges preserves the full rooted-clique/linkage intersection
condition, using exactly the original branches and paths. -/
theorem Woven.mono_edges {a b : ℕ} (hW : Woven G a b) (hGH : G ≤ H) : Woven H a b := by
  intro R hR p hp ends hd
  obtain ⟨W⟩ := hW R hR p hp ends hd
  let f : G →g H := { toFun := id, map_rel' := fun h => hGH h }
  let path (i : Fin p) := (W.linkage.path i).mapInjective f Function.injective_id
  have hsupport (i : Fin p) : (path i).vertices = (W.linkage.path i).vertices := by
    rw [Paths.GraphPath.vertices_mapInjective]
    exact Set.image_id _
  let Q : Linkage H ends :=
    { path := path
      start_eq := W.linkage.start_eq
      finish_eq := W.linkage.finish_eq
      disjoint := by intro i j hij; rw [hsupport, hsupport]; exact W.linkage.disjoint hij }
  refine ⟨{
    model := W.model.mono_host hGH
    rooted := W.rooted
    linkage := Q
    intersection := ?_ }⟩
  intro i v hv hmodel
  apply W.intersection i v _ hmodel
  change v ∈ (path i).vertices at hv
  rw [hsupport i] at hv
  exact hv

end HadwigerConstant.Graph
