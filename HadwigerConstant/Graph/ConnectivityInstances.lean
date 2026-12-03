import HadwigerConstant.Graph.VertexConnectivity

/-!
# Connectivity on full induced graphs and finite vertex enumerations

The whole-graph host in Lemma10.5 is represented by an induced graph on
the full vertex set in the relative-augmentation interface. These
adapters keep the deletion condition unchanged under that representation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
/-- Different enumerations of the same finite vertices give the same
vertex-connectivity property. -/
lemma VertexConnected.change_fintype {f₁ f₂ : Fintype V} {k : ℕ}
    (h : @VertexConnected V f₁ G k) : @VertexConnected V f₂ G k := by
  cases Subsingleton.elim f₁ f₂
  exact h

variable [Fintype V]

/-- Connectivity of the literal graph induced by the full vertex set. -/
theorem VertexConnected.induce_univ {k : ℕ} (hG : VertexConnected G k) :
    VertexConnected (G.induce Set.univ) k := by
  constructor
  · simpa only [Fintype.card_congr (Equiv.Set.univ V)] using hG.1
  · intro Z hZ
    let D : Finset V := Z.image Subtype.val
    have hD : D.card < k := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective]
      exact hZ
    let f : G.induce {v | v ∉ D} →g (G.induce Set.univ).induce {v | v ∉ Z} :=
      { toFun := fun x => ⟨⟨x.val, Set.mem_univ _⟩, by
          intro hx
          exact x.property (Finset.mem_image.mpr ⟨⟨x.val, Set.mem_univ _⟩, hx, rfl⟩)⟩
        map_rel' := fun h => h }
    apply (hG.2 D hD).map f
    intro x
    have hxD : x.val.val ∉ D := by
      intro hx
      obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp hx
      exact x.property ((Subtype.ext heq : y = x.val) ▸ hy)
    exact ⟨⟨x.val.val, hxD⟩, rfl⟩

end HadwigerConstant.Graph
