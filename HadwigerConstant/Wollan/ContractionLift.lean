import HadwigerConstant.Wollan.ModelLift
import HadwigerConstant.Graph.EdgeContraction

/-!
# Preserving every partial target through a nonroot contraction

The actual adjacent-pair contraction model retains every root name.
Thus contracting an edge with a deleted nonroot cannot repair a bad pair.
-/

set_option autoImplicit false
namespace HadwigerConstant.Wollan
open Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V]
  {G : SimpleGraph V} {F : SimpleGraph W}

theorem targetGood_of_contraction {u v : V} (huv : G.Adj u v) (X : Finset V) (hv : v ∉ X)
    (h : TargetGood (contractEdge G u v) (X.subtype (fun w => w ≠ v)) F) : TargetGood G X F := by
  let e : {w : V // w ≠ v} ↪ V := Function.Embedding.subtype (fun w => w ≠ v)
  have he : (X.subtype (fun w => w ≠ v)).image e = X := by
    ext x
    simp only [Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hx
      exact ⟨⟨x, fun heq => hv (heq ▸ hx)⟩, hx, rfl⟩
  have hlift := h.lift_model (contractionModel G huv) e (contractionModel_rooted G huv)
  simpa only [he] using hlift

end HadwigerConstant.Wollan
