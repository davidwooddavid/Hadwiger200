import HadwigerConstant.Graph.IncidentEdges
import HadwigerConstant.Graph.Separation

/-!
# Incident counts inside an induced far side

In Section4, no edge incident with a far vertex escapes its side of a
separation. Passing to that induced graph therefore preserves rho exactly.
The proofs below retain the actual edge correspondence, including edges
internal to the far set, which are counted once.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- If every neighbour of Y stays in B, mapping induced incident edges to
ambient edges gives exactly the edges incident with the image of Y. -/
lemma map_incidentEdges_induce_closed {B : Set V} [DecidablePred (· ∈ B)] [Fintype B]
    (Y : Finset B) (hclosed : ∀ x ∈ Y, ∀ v, G.Adj x.val v → v ∈ B) :
    (incidentEdges (G.induce B) Y).map (Function.Embedding.subtype (· ∈ B)).sym2Map =
      incidentEdges G (Y.image Subtype.val) := by
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    rcases e' with ⟨⟨x, y⟩⟩
    obtain ⟨hxy, hx | hy⟩ := (mem_incidentEdges_pair (G.induce B) Y x y).mp he'
    · exact (mem_incidentEdges_pair G _ _ _).mpr
        ⟨hxy, Or.inl (Finset.mem_image.mpr ⟨x, hx, rfl⟩)⟩
    · exact (mem_incidentEdges_pair G _ _ _).mpr
        ⟨hxy, Or.inr (Finset.mem_image.mpr ⟨y, hy, rfl⟩)⟩
  · rintro ⟨⟨x, y⟩⟩ he
    obtain ⟨hxy, hx | hy⟩ := (mem_incidentEdges_pair G _ _ _).mp he
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
      let y' : B := ⟨y, hclosed x' hx' y hxy⟩
      exact Finset.mem_map.mpr ⟨s(x', y'), (mem_incidentEdges_pair _ _ _ _).mpr
        ⟨hxy, Or.inl hx'⟩, rfl⟩
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
      let x' : B := ⟨x, hclosed y' hy' x hxy.symm⟩
      exact Finset.mem_map.mpr ⟨s(x', y'), (mem_incidentEdges_pair _ _ _ _).mpr
        ⟨hxy, Or.inr hy'⟩, rfl⟩

lemma rho_induce_closed {B : Set V} [DecidablePred (· ∈ B)] [Fintype B] (Y : Finset B)
    (hclosed : ∀ x ∈ Y, ∀ v, G.Adj x.val v → v ∈ B) :
    rho (G.induce B) Y = rho G (Y.image Subtype.val) := by
  have h := congrArg Finset.card (map_incidentEdges_induce_closed G Y hclosed)
  simpa only [Finset.card_map, rho] using h

/-- Every neighbour of a far vertex is still in the far side. -/
lemma Separation.neighbour_mem_right (T : Separation G) {x y : V}
    (hx : x ∈ T.right \ T.left) (hxy : G.Adj x y) : y ∈ T.right := by
  by_contra hy
  have hyl : y ∈ T.left := (T.mem_left_or_right y).resolve_right hy
  exact T.no_cross y hyl hy x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2 hxy.symm

/-- The literal rho equality used when a violating far side becomes the
new rooted induced graph. -/
lemma Separation.rho_induced_far (T : Separation G) :
    rho (G.induce (T.right : Set V))
      ((T.right \ T.left).subtype (fun v => v ∈ (T.right : Set V))) =
      rho G (T.right \ T.left) := by
  have hcount := rho_induce_closed G (B := (T.right : Set V))
    ((T.right \ T.left).subtype (fun v => v ∈ (T.right : Set V)))
    (fun x hx v h => T.neighbour_mem_right G (Finset.mem_subtype.mp hx) h)
  have himage : (((T.right \ T.left).subtype (fun v => v ∈ (T.right : Set V))).image
      Subtype.val) = T.right \ T.left := by
    ext v
    simp only [Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hv
      exact ⟨⟨v, (Finset.mem_sdiff.mp hv).1⟩, hv, rfl⟩
  simpa only [himage] using hcount

end HadwigerConstant.Graph
