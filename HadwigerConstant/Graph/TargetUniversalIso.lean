import HadwigerConstant.Graph.TargetUniversal
import HadwigerConstant.Graph.MinorModelImage

/-! # Universality under an actual graph isomorphism

Nested induced neighbourhoods are flattened back to original vertex
names before applying Wollan's universal-subgraph obstruction.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph
universe u v w
variable {V : Type u} {U : Type v} {W : Type w}
  [Fintype V] [Fintype U] [Fintype W]
  {G : SimpleGraph V} {H : SimpleGraph U} {F : SimpleGraph W}

/-- Universality is independent of the finite enumeration of host vertices. -/
theorem TargetUniversal.change_fintype {f₁ f₂ : Fintype V}
    (h : @TargetUniversal V W f₁ inferInstance G F) :
    @TargetUniversal V W f₂ inferInstance G F := by
  cases Subsingleton.elim f₁ f₂
  exact h

theorem TargetUniversal.iso (h : TargetUniversal G F) (e : G ≃g H) :
    TargetUniversal H F := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact h.1, ?_⟩
  intro r hr
  obtain ⟨M, hM⟩ := h.2 (fun i => e.symm (r i)) (e.symm.injective.comp hr)
  refine ⟨M.mapInjective e.toHom e.injective, ?_⟩
  intro i
  rw [MinorModel.branch_mapInjective]
  exact ⟨e.symm (r i), hM i, e.apply_symm_apply (r i)⟩

end HadwigerConstant.Graph
