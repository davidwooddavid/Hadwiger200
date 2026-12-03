import HadwigerConstant.Knitting.Isomorphism

/-! # Moving the actual linked piece from a strict shore into its shore -/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph Knitting
open scoped Classical
universe u
variable {V : Type u} {G : SimpleGraph V} {A B : Set V}

/-- The inclusion keeps the original vertex name at both subtype levels. -/
def inducedInclusion (hAB : A ⊆ B) : A → B := fun x => ⟨x.val, hAB x.property⟩

lemma inducedInclusion_injective (hAB : A ⊆ B) : Function.Injective (inducedInclusion hAB) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : B => z.val) h)

/-- The nested graph on J and its image under the shore inclusion are
isomorphic by the identity on original vertices. -/
noncomputable def nestedInclusionIso (hAB : A ⊆ B) (J : Set A) :
    ((G.induce A).induce J) ≃g ((G.induce B).induce (inducedInclusion hAB '' J)) := by
  let f (x : J) : (inducedInclusion hAB '' J) :=
    ⟨inducedInclusion hAB x.val, x.val, x.property, rfl⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact inducedInclusion_injective hAB (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx, he⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  exact { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := Iff.rfl }

theorem universal_inclusion [Fintype V] [DecidableEq V] (hAB : A ⊆ B) (J : Set A)
    {m a s : ℕ} (hJ : Universal ((G.induce A).induce J) m a s) :
    Universal ((G.induce B).induce (inducedInclusion hAB '' J)) m a s :=
  hJ.map_iso (nestedInclusionIso hAB J)

end HadwigerConstant.CriticalConnectivity
