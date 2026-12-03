import HadwigerConstant.RootedHosts.ProtectedDefinitions
import HadwigerConstant.Graph.WeakImageConnectivity

/-! # Root attachment under a quotient that may collapse edges -/

set_option autoImplicit false
namespace HadwigerConstant.RootedHosts
open Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

lemma rootSet_image {k : ℕ} (roots : Fin k → V) (f : V → W) :
    rootSet (fun i => f (roots i)) = (rootSet roots).image f := by
  ext w
  simp only [mem_rootSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨roots i, ⟨i, rfl⟩, hi⟩
  · rintro ⟨x, ⟨i, hi⟩, hfx⟩
    exact ⟨i, (congrArg f hi).trans hfx⟩

lemma RootAttached.weak_image {R C : Finset V} (h : RootAttached G R C)
    (f : V → W) (hf : ∀ {x y}, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y)) :
    RootAttached H (R.image f) (C.image f) := by
  intro v
  obtain ⟨a, ha, hav⟩ := Finset.mem_image.mp v.property
  obtain ⟨r, hrR, har⟩ := h ⟨a, ha⟩
  let F : ↥(C : Set V) → ↥(C.image f : Set W) :=
    fun x => ⟨f x.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  have hF : ∀ {x y : (C : Set V)}, (G.induce (C : Set V)).Adj x y →
      F x = F y ∨ (H.induce (C.image f : Set W)).Adj (F x) (F y) := by
    intro x y hxy
    rcases hf hxy with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr he
  refine ⟨F r, Finset.mem_image.mpr ⟨r.val, hrR, rfl⟩, ?_⟩
  have he : F ⟨a, ha⟩ = v := Subtype.ext hav
  exact he ▸ reachable_weak_image F hF har

assert_no_sorry rootSet_image
assert_no_sorry RootAttached.weak_image
#print axioms RootAttached.weak_image
end HadwigerConstant.RootedHosts
