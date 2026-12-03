import HadwigerConstant.Linkage.TreacherousPersistence

/-! # Treachery along actual protected-vertex flip sequences, TW Claim4.16 -/

set_option autoImplicit false
namespace HadwigerConstant.Linkage.ThomasWollan.Partial
open Graph Paths
open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k bound : ℕ}
variable {ends : Fin k → Bool → V} {L K : Partial G ends bound} {i : Fin k}

lemma ProperStep.preserve_treacherous {b : Bool} (hstep : ProperStep i b L K)
    (hL : L.IsOptimal i) (hsmall : (L.side i false).card ≤ (L.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    {u v : V} (htr : L.Treacherous i u v) (hvK : v ∉ K.vertices) : K.Treacherous i u v := by
  cases hstep with
  | intro hLmin hi j p hp w hw a ha hl hm hr hwS hproper =>
    have hwv : w ≠ v := by
      intro heq
      apply hvK
      rw [flip_vertices]
      exact Finset.mem_insert.mpr (Or.inl heq.symm)
    exact htr.after_flip hL hsmall hbound hinj horder hdegree j p hp w hw hwv a ha hl hm hr

/-- Full TW Claim4.16. The unique T-side neighbour stays fixed throughout
any actual related sequence that protects that neighbour. -/
theorem ModuloRelated.treacherous {v u : V} (h : ModuloRelated i {v} L K)
    (hL : L.IsOptimal i) (hsmall : (L.side i false).card ≤ (L.side i true).card)
    (hbound : 5 ≤ bound) (hinj : Function.Injective (Function.uncurry ends))
    (horder : Fintype.card V ≤ 10 * k) (hdegree : ∀ v, 5 * k ≤ G.degree v)
    (htr : L.Treacherous i u v) : K.Treacherous i u v := by
  induction h with
  | refl => exact htr
  | @tail A B hLA hstep ih =>
    have hA : A.IsOptimal i := (ModuloRelated.forget hLA).optimal hL hbound hinj horder hdegree
    have hsmallA : (A.side i false).card ≤ (A.side i true).card := by
      rw [(ModuloRelated.forget hLA).side_cards hbound hinj horder hdegree false,
        (ModuloRelated.forget hLA).side_cards hbound hinj horder hdegree true]
      exact hsmall
    have hvB : v ∉ B.vertices := fun hv =>
      Finset.disjoint_left.mp hstep.2.2 (Finset.mem_singleton_self v) hv
    rcases hstep.1 with hstep | hstep
    · exact hstep.preserve_treacherous hA hsmallA hbound hinj horder hdegree ih hvB
    · exact hstep.preserve_treacherous hA hsmallA hbound hinj horder hdegree ih hvB

end HadwigerConstant.Linkage.ThomasWollan.Partial
