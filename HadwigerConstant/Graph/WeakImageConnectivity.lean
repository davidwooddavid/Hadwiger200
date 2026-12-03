import HadwigerConstant.Graph.GroupPorts

/-! # Connected images when edges may collapse to vertices -/

set_option autoImplicit false
namespace HadwigerConstant.Graph
open scoped Classical
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A weak graph map sends a walk to reachability, including collapsed edges. -/
lemma reachable_weak_image (f : V → W)
    (hf : ∀ {x y}, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {a b : V} (hab : G.Reachable a b) : H.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p ih =>
    rcases hf hab with he | he
    · simpa only [he] using ih
    · exact he.reachable.trans ih

/-- A nonempty connected set stays connected under a map that can collapse
edges. This is the precise quotient operation used in edge contraction. -/
lemma connected_weak_image (f : V → W)
    (hf : ∀ {x y}, G.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {S : Set V} (hS : (G.induce S).Connected) :
    (H.induce (f '' S)).Connected := by
  let F : S → (f '' S) := fun x => ⟨f x.val, x.val, x.property, rfl⟩
  have hF : ∀ {x y : S}, (G.induce S).Adj x y →
      F x = F y ∨ (H.induce (f '' S)).Adj (F x) (F y) := by
    intro x y hxy
    rcases hf hxy with he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr he
  refine { preconnected := ?_, nonempty := ?_ }
  · intro x y
    obtain ⟨a, ha, hax⟩ := x.property
    obtain ⟨b, hb, hby⟩ := y.property
    have h := reachable_weak_image F hF (hS.preconnected ⟨a, ha⟩ ⟨b, hb⟩)
    have hx : F ⟨a, ha⟩ = x := Subtype.ext hax
    have hy : F ⟨b, hb⟩ = y := Subtype.ext hby
    simpa only [hx, hy] using h
  · obtain ⟨a⟩ := hS.nonempty
    exact ⟨F a⟩

assert_no_sorry reachable_weak_image
assert_no_sorry connected_weak_image
#print axioms connected_weak_image
end HadwigerConstant.Graph
