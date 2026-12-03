import HadwigerConstant.Graph.SeparationDecomposition
import HadwigerConstant.Graph.CliqueBlowup

/-!
# Separations and highly connected subgraphs of clique blow-ups

Paper `sg:localisation` descends a highly connected extracted subgraph through
the decomposition tree. The maps here are injective graph homomorphisms, so
the extracted subgraph need not be induced. Separators are pulled back to the
actual extracted vertex type, and every cardinality comparison is proved.
-/

namespace HadwigerConstant.Graph.Separation

open scoped Classical

noncomputable section

universe u v

variable {V : Type u} {U : Type v} [Fintype V] [Fintype U]
  [DecidableEq V] [DecidableEq U] {G : SimpleGraph V} {H : SimpleGraph U}

/-- Pull back a separator along the subgraph inclusion used in `sg:localisation`. -/
def comapHom (T : Separation G) (f : H →g G) : Separation H where
  left := Finset.univ.filter (fun x => f x ∈ T.left)
  right := Finset.univ.filter (fun x => f x ∈ T.right)
  cover := by
    ext x
    simpa only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      using T.mem_left_or_right (f x)
  no_cross := by
    intro x hx hxr y hy hyl hxy
    have hxl : f x ∈ T.left := (Finset.mem_filter.mp hx).2
    have hyr : f y ∈ T.right := (Finset.mem_filter.mp hy).2
    have hxn : f x ∉ T.right := by simpa using hxr
    have hyn : f y ∉ T.left := by simpa using hyl
    exact T.no_cross (f x) hxl hxn (f y) hyr hyn (f.map_rel hxy)

/-- Separator membership under the actual subgraph pullback in `sg:localisation`. -/
theorem mem_comapHom_separator (T : Separation G) (f : H →g G) (x : U) :
    x ∈ (T.comapHom f).separator ↔ f x ∈ T.separator := by
  simp [separator, comapHom]

/-- The cardinality of a pulled-back separator is bounded by any set containing
its injective image, as used for restricted blow-up separators in `sg:localisation`. -/
theorem comapHom_order_le_card (T : Separation G) (f : H →g G)
    (hf : Function.Injective f) (B : Finset V)
    (hB : ∀ x, f x ∈ T.separator → f x ∈ B) : (T.comapHom f).order ≤ B.card := by
  rw [order, ← Finset.card_image_of_injective _ hf]
  apply Finset.card_le_card
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact hB x ((T.mem_comapHom_separator f x).mp hx)

/-- A separator smaller than the vertex connectivity has all vertices on one
side, as used for each descent step in paper `sg:localisation`. -/
theorem one_side_of_order_lt (T : Separation G) (κ : ℕ)
    (hG : VertexConnected G κ) (hsmall : T.order < κ) :
    (∀ x, x ∈ T.left) ∨ (∀ x, x ∈ T.right) := by
  by_cases hleft : ∀ x, x ∈ T.left
  · exact Or.inl hleft
  · right
    push Not at hleft
    obtain ⟨x, hxl⟩ := hleft
    have hxr : x ∈ T.right := (T.mem_left_or_right x).resolve_left hxl
    intro y
    by_contra hyr
    have hyl : y ∈ T.left := (T.mem_left_or_right y).resolve_right hyr
    have hnontrivial : T.Nontrivial :=
      ⟨⟨y, Finset.mem_sdiff.mpr ⟨hyl, hyr⟩⟩, ⟨x, Finset.mem_sdiff.mpr ⟨hxr, hxl⟩⟩⟩
    exact (T.order_ge_of_vertexConnected hG hnontrivial).not_gt hsmall

/-- The actual blown-up separation in paper `sg:localisation`. -/
def blowup (T : Separation G) (m : ℕ) : Separation (cliqueBlowup G m) where
  left := T.left ×ˢ Finset.univ
  right := T.right ×ˢ Finset.univ
  cover := by
    ext x
    simpa only [Finset.mem_union, Finset.mem_product, Finset.mem_univ, and_true, iff_true]
      using T.mem_left_or_right x.1
  no_cross := by
    intro x hx hxr y hy hyl hxy
    have hxl : x.1 ∈ T.left := (Finset.mem_product.mp hx).1
    have hyr : y.1 ∈ T.right := (Finset.mem_product.mp hy).1
    have hxn : x.1 ∉ T.right := by simpa using hxr
    have hyn : y.1 ∉ T.left := by simpa using hyl
    rcases hxy with h | ⟨h, _⟩
    · exact T.no_cross x.1 hxl hxn y.1 hyr hyn h
    · exact hxn (h ▸ hyr)

/-- Blowing up multiplies the separator order by the copy count in `sg:localisation`. -/
theorem blowup_separator (T : Separation G) (m : ℕ) :
    (T.blowup m).separator = T.separator ×ˢ Finset.univ := by
  ext x
  simp [separator, blowup]

/-- Exact separator order of the blow-up in paper `sg:localisation`. -/
theorem blowup_order (T : Separation G) (m : ℕ) : (T.blowup m).order = T.order * m := by
  rw [order, blowup_separator, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  rfl

end

end HadwigerConstant.Graph.Separation
