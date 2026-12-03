import HadwigerConstant.Graph.EdgeContraction
import HadwigerConstant.Graph.Separation

/-!
# Literal separations lifted through one edge contraction

The contraction argument in Section4 replaces the contracted vertex by
both original ends on every side containing it. These finite preimages
preserve nontriviality and roots, and add one separator vertex exactly
when the contracted vertex belongs to the separator.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Expansion of a finite contracted vertex set to its complete original fibres. -/
noncomputable def expandContractSet (u v : V) (hne : u ≠ v)
    (S : Finset {w : V // w ≠ v}) : Finset V :=
  Finset.univ.filter (fun w => contractionMap u v hne w ∈ S)

@[simp] lemma mem_expandContractSet (u v : V) (hne : u ≠ v)
    (S : Finset {w : V // w ≠ v}) (w : V) :
    w ∈ expandContractSet u v hne S ↔ contractionMap u v hne w ∈ S := by
  simp [expandContractSet]

/-- Expansion adds exactly the deleted endpoint when the retained contracted
vertex is in the set. Every other vertex has its original name. -/
lemma expandContractSet_eq (u v : V) (hne : u ≠ v) (S : Finset {w : V // w ≠ v}) :
    expandContractSet u v hne S =
      if (⟨u, hne⟩ : {w : V // w ≠ v}) ∈ S then insert v (S.image Subtype.val)
        else S.image Subtype.val := by
  have hv : v ∉ S.image Subtype.val := by
    rintro h
    obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
    exact x.property heq
  ext w
  by_cases hw : w = v
  · subst w
    by_cases hu : (⟨u, hne⟩ : {w : V // w ≠ v}) ∈ S
    · simp [hu]
    · simp [hu, hv]
  · have himage : w ∈ S.image Subtype.val ↔ (⟨w, hw⟩ : {x : V // x ≠ v}) ∈ S := by
      constructor
      · intro h
        obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
        exact (Subtype.ext heq : x = ⟨w, hw⟩) ▸ hx
      · intro h
        exact Finset.mem_image.mpr ⟨⟨w, hw⟩, h, rfl⟩
    by_cases hu : (⟨u, hne⟩ : {x : V // x ≠ v}) ∈ S <;>
      simp [hu, hw, himage]

/-- Exact expansion cardinality, including the additional separator endpoint. -/
lemma expandContractSet_card (u v : V) (hne : u ≠ v) (S : Finset {w : V // w ≠ v}) :
    (expandContractSet u v hne S).card = S.card +
      if (⟨u, hne⟩ : {w : V // w ≠ v}) ∈ S then 1 else 0 := by
  have hv : v ∉ S.image Subtype.val := by
    rintro h
    obtain ⟨x, _, heq⟩ := Finset.mem_image.mp h
    exact x.property heq
  rw [expandContractSet_eq]
  split_ifs <;> simp [Finset.card_insert_of_notMem hv, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Finite fibre expansion preserves the separator intersection. -/
lemma expandContractSet_inter (u v : V) (hne : u ≠ v) (S T : Finset {w : V // w ≠ v}) :
    expandContractSet u v hne (S ∩ T) = expandContractSet u v hne S ∩ expandContractSet u v hne T := by
  ext w
  simp

/-- Finite fibre expansion preserves the strict far set. -/
lemma expandContractSet_sdiff (u v : V) (hne : u ≠ v) (S T : Finset {w : V // w ≠ v}) :
    expandContractSet u v hne (S \ T) = expandContractSet u v hne S \ expandContractSet u v hne T := by
  ext w
  simp

omit [Fintype V] in
/-- Every original edge maps to a contracted edge unless it collapses
to the single contracted vertex. -/
lemma contractionMap_adj_or_eq {u v x y : V} (huv : G.Adj u v) (hxy : G.Adj x y) :
    contractionMap u v huv.ne x = contractionMap u v huv.ne y ∨
      (contractEdge G u v).Adj (contractionMap u v huv.ne x) (contractionMap u v huv.ne y) := by
  by_cases heq : contractionMap u v huv.ne x = contractionMap u v huv.ne y
  · exact Or.inl heq
  right
  refine ⟨heq, ?_⟩
  by_cases hx : x = v
  · subst x
    have hy : y ≠ v := hxy.ne.symm
    rw [contractionMap_at_deleted, contractionMap_of_ne u v huv.ne hy]
    exact Or.inr (Or.inl ⟨rfl, hxy⟩)
  · by_cases hy : y = v
    · subst y
      rw [contractionMap_of_ne u v huv.ne hx, contractionMap_at_deleted]
      exact Or.inr (Or.inr ⟨rfl, hxy⟩)
    · rw [contractionMap_of_ne u v huv.ne hx, contractionMap_of_ne u v huv.ne hy]
      exact Or.inl hxy

/-- The literal separation obtained by uncontracting the retained vertex on both sides. -/
noncomputable def liftContractionSeparation {u v : V} (huv : G.Adj u v)
    (T : Separation (contractEdge G u v)) : Separation G where
  left := expandContractSet u v huv.ne T.left
  right := expandContractSet u v huv.ne T.right
  cover := by
    ext w
    simp only [Finset.mem_union, mem_expandContractSet, Finset.mem_univ, iff_true]
    exact T.mem_left_or_right _
  no_cross := by
    intro x hx hxr y hy hyl hxy
    simp only [mem_expandContractSet] at hx hxr hy hyl
    rcases contractionMap_adj_or_eq huv hxy with heq | hedge
    · exact hxr (heq ▸ hy)
    · exact T.no_cross _ hx hxr _ hy hyl hedge

lemma liftContractionSeparation_separator {u v : V} (huv : G.Adj u v)
    (T : Separation (contractEdge G u v)) :
    (liftContractionSeparation huv T).separator = expandContractSet u v huv.ne T.separator :=
  (expandContractSet_inter u v huv.ne T.left T.right).symm

lemma liftContractionSeparation_far {u v : V} (huv : G.Adj u v)
    (T : Separation (contractEdge G u v)) :
    (liftContractionSeparation huv T).right \ (liftContractionSeparation huv T).left =
      expandContractSet u v huv.ne (T.right \ T.left) :=
  (expandContractSet_sdiff u v huv.ne T.right T.left).symm

/-- The lifted separation is nontrivial on its original vertices. -/
lemma liftContractionSeparation_nontrivial {u v : V} (huv : G.Adj u v)
    (T : Separation (contractEdge G u v)) (hT : T.Nontrivial) :
    (liftContractionSeparation huv T).Nontrivial := by
  constructor
  · obtain ⟨x, hx⟩ := hT.1
    obtain ⟨hxl, hxr⟩ := Finset.mem_sdiff.mp hx
    refine ⟨x.val, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩ <;>
      simpa only [liftContractionSeparation, mem_expandContractSet,
        contractionMap_of_ne u v huv.ne x.property] using ‹_›
  · obtain ⟨x, hx⟩ := hT.2
    obtain ⟨hxr, hxl⟩ := Finset.mem_sdiff.mp hx
    refine ⟨x.val, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩ <;>
      simpa only [liftContractionSeparation, mem_expandContractSet,
        contractionMap_of_ne u v huv.ne x.property] using ‹_›

/-- Roots keep their original names and remain on the lifted near side. -/
lemma liftContractionSeparation_rooted {u v : V} (huv : G.Adj u v)
    (roots : Finset V) (hv : v ∉ roots) (T : Separation (contractEdge G u v))
    (hrooted : roots.subtype (fun w => w ≠ v) ⊆ T.left) :
    roots ⊆ (liftContractionSeparation huv T).left := by
  intro x hx
  have hxv : x ≠ v := fun he => hv (he ▸ hx)
  have hret := hrooted (Finset.mem_subtype.mpr hx : (⟨x, hxv⟩ : {w : V // w ≠ v}) ∈ _)
  simpa only [liftContractionSeparation, mem_expandContractSet,
    contractionMap_of_ne u v huv.ne hxv] using hret

/-- The explicit minor-model branch union is precisely the complete
finite fibre expansion used by the lifted separation. -/
lemma contractionModel_expand {u v : V} (huv : G.Adj u v)
    (S : Finset {w : V // w ≠ v}) :
    (contractionModel G huv).expand (S : Set {w : V // w ≠ v}) =
      (expandContractSet u v huv.ne S : Set V) := by
  ext x
  constructor
  · rintro ⟨w, hw, hbranch⟩
    have hw' : w ∈ S := hw
    apply (mem_expandContractSet u v huv.ne S x).mpr
    rcases hbranch with hxw | ⟨hwu, hxv⟩
    · rw [hxw, contractionMap_of_ne u v huv.ne w.property]
      exact hw'
    · rw [hxv, contractionMap_at_deleted]
      have heq : (⟨u, huv.ne⟩ : {z : V // z ≠ v}) = w := by
        apply Subtype.ext
        exact hwu.symm
      rw [heq]
      exact hw'
  · intro hx
    exact ⟨contractionMap u v huv.ne x, (mem_expandContractSet u v huv.ne S x).mp hx,
      mem_branch_contractionMap u v huv.ne x⟩

/-- The exact separator order after uncontracting the retained vertex. -/
lemma liftContractionSeparation_order {u v : V} (huv : G.Adj u v)
    (T : Separation (contractEdge G u v)) :
    (liftContractionSeparation huv T).order = T.order +
      if (⟨u, huv.ne⟩ : {w : V // w ≠ v}) ∈ T.separator then 1 else 0 := by
  rw [Separation.order, liftContractionSeparation_separator, expandContractSet_card]
  rfl

end HadwigerConstant.Graph
