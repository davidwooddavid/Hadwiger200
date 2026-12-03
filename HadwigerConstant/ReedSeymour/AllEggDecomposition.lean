import HadwigerConstant.ReedSeymour.MaximumConnectors
import HadwigerConstant.ReedSeymour.TransversalBipartite
import HadwigerConstant.ReedSeymour.RefinementEggs

/-! # The full weighted all-egg decomposition of Reed and Seymour -/

set_option autoImplicit false
namespace HadwigerConstant.ReedSeymour
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Source(1.5), retaining the actual connected partition, its simplicial
elimination and a literal stable yolk in every piece. The same finite proof
works directly for nonnegative real weights. -/
theorem all_egg_decomposition : AllEggDecompositionStatement G := by
  intro w _hw
  obtain ⟨P, hP, hmax⟩ := exists_maximum_egg_decomposition (G := G) w
  refine ⟨P, hP.2.1, ?_⟩
  intro X
  by_contra hXegg
  let N := neighbourContacts (G := G) P X.val
  have hEven : EvenConnectors G X.val N :=
    maximum_egg_even_connectors w P hP hmax X.property hXegg
  have hTrans : ConnectedTransversal (G := G) N X.val := by
    refine ⟨hP.1 X, ?_⟩
    intro i
    obtain ⟨v, hv, a, ha, hva⟩ := i.property.2
    exact ⟨v, hv, Finset.mem_filter.mpr ⟨hv, a, ha, hva⟩⟩
  obtain ⟨U, hUX, hUegg, hMeet⟩ := exists_egg_transversal hTrans hEven w
  have hUne : U.Nonempty := by
    obtain ⟨v⟩ := hUegg.connected.nonempty
    exact ⟨v.val, v.property⟩
  have hHit : ∀ Y ∈ P.parts, Y ≠ X.val → PartsTouch G X.val Y → PartsTouch G U Y := by
    intro Y hY hYX ht
    let i : NeighbourPart (G := G) P X.val := ⟨⟨Y, hY⟩, hYX, ht⟩
    obtain ⟨v, hvU, hvN⟩ := hMeet i
    obtain ⟨a, ha, hva⟩ := (Finset.mem_filter.mp hvN).2
    exact ⟨v, hvU, a, ha, hva⟩
  exact maximum_egg_no_transversal w P hP hmax X.property hUX hUne hXegg hUegg hHit

end HadwigerConstant.ReedSeymour
