import Mathlib

/-! Exact ranks in an increasing finite enumeration, used for the
non-jump landmark identity in Nguyen's Claim4.7. -/

set_option autoImplicit false
namespace HadwigerConstant.Nguyen
open scoped Classical

/-- Exactly r elements of a finite set precede its r-th increasing member. -/
theorem card_before_orderEmb (S : Finset ℕ) (r : Fin S.card) :
    (S.filter (fun x => x < S.orderEmbOfFin rfl r)).card = r.val := by
  classical
  let a := S.orderEmbOfFin rfl
  let f (j : Fin r.val) : ℕ := a ⟨j.val, lt_trans j.isLt r.isLt⟩
  have hf : Function.Injective f := by
    intro i j heq
    have h := a.injective heq
    exact Fin.ext (congrArg (fun z : Fin S.card => z.val) h)
  have himage : Finset.univ.image f = S.filter (fun x => x < a r) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl _, a.strictMono (show (⟨j.val, lt_trans j.isLt r.isLt⟩ : Fin S.card) < r from j.isLt)⟩
    · rintro ⟨hx, hxr⟩
      let j := (S.orderIsoOfFin rfl).symm ⟨x, hx⟩
      have haj : a j = x := congrArg (fun y : S => y.val) ((S.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)
      have hjr : j < r := a.lt_iff_lt.mp (by rwa [haj])
      refine ⟨⟨j.val, hjr⟩, ?_⟩
      exact haj
  change (S.filter (fun x => x < a r)).card = r.val
  rw [← himage, Finset.card_image_of_injective _ hf]
  simp

end HadwigerConstant.Nguyen
