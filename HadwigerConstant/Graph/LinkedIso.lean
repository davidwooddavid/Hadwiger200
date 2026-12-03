import HadwigerConstant.Graph.Linkedness
import HadwigerConstant.Paths.Maps

/-! # Actual isomorphism transport of prescribed linkages -/
set_option autoImplicit false
namespace HadwigerConstant.Graph
open Paths
universe u v
variable {V : Type u} {W : Type v} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

lemma Linked.iso {k : ℕ} (h : Linked G k) (e : G ≃g H) : Linked H k := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact h.1, ?_⟩
  intro ends hinj
  let oldEnds : Fin k → Bool → V := fun j b => e.symm (ends j b)
  have hold : Function.Injective (Function.uncurry oldEnds) := by
    intro a b hab
    exact hinj (e.symm.injective hab)
  obtain ⟨Q⟩ := h.2 oldEnds hold
  refine ⟨⟨fun j => (Q.path j).mapInjective e.toHom e.injective, ?_, ?_, ?_⟩⟩
  · intro j
    change e ((Q.path j).start) = ends j false
    rw [Q.start_eq]
    exact e.apply_symm_apply _
  · intro j
    change e ((Q.path j).finish) = ends j true
    rw [Q.finish_eq]
    exact e.apply_symm_apply _
  · intro j l hjl
    apply Set.disjoint_left.mpr
    intro w hwj hwl
    rw [GraphPath.vertices_mapInjective] at hwj hwl
    obtain ⟨x, hx, hxw⟩ := hwj
    obtain ⟨y, hy, hyw⟩ := hwl
    have hxy : x = y := e.injective (hxw.trans hyw.symm)
    exact Set.disjoint_left.mp (Q.disjoint hjl) hx (hxy.symm ▸ hy)

end HadwigerConstant.Graph
