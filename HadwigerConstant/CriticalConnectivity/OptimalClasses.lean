import HadwigerConstant.Graph.RealParameters

/-! # The independent cut classes with complete quotient

An optimal colouring provides exactly the independent, nonempty,
pairwise touching classes used in Kawarabayashi's separator proof.
The touching property is proved by the literal two-colour merge.
-/
set_option autoImplicit false
namespace HadwigerConstant.CriticalConnectivity
open Graph
open scoped Classical
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma optimal_colouring_surjective (c : G.Coloring (Fin (chromaticNumberNat G))) :
    Function.Surjective c := by
  have he : G.chromaticNumber = (chromaticNumberNat G : ℕ∞) := (coe_chromaticNumberNat G).symm
  apply (SimpleGraph.chromaticNumber_eq_card_iff_forall_surjective c.colorable).mp ?_ c
  simpa only [Fintype.card_fin] using he

/-- If two used colours had no edge between their classes, their actual
merge would colour the graph with one fewer colour. -/
theorem optimal_classes_touch (c : G.Coloring (Fin (chromaticNumberNat G)))
    (a b : Fin (chromaticNumberNat G)) (hab : a ≠ b) :
    ∃ x y : V, c x = a ∧ c y = b ∧ G.Adj x y := by
  by_contra hn
  have hnot : ∀ x y, c x = a → c y = b → ¬ G.Adj x y := by
    intro x y hxa hyb hadj
    exact hn ⟨x, y, hxa, hyb, hadj⟩
  let W := {j : Fin (chromaticNumberNat G) // j ≠ b}
  let f (x : V) : W := if hx : c x = b then ⟨a, hab⟩ else ⟨c x, hx⟩
  have hvalid : ∀ {x y : V}, G.Adj x y → f x ≠ f y := by
    intro x y hxy he
    have he' := congrArg Subtype.val he
    by_cases hx : c x = b
    · by_cases hy : c y = b
      · exact c.valid hxy (hx.trans hy.symm)
      · have hya : c y = a := by simpa only [f, dif_pos hx, dif_neg hy] using he'.symm
        exact hnot y x hya hx hxy.symm
    · by_cases hy : c y = b
      · have hxa : c x = a := by simpa only [f, dif_neg hx, dif_pos hy] using he'
        exact hnot x y hxa hy hxy
      · apply c.valid hxy
        simpa only [f, dif_neg hx, dif_neg hy] using he'
  let d : G.Coloring W := SimpleGraph.Coloring.mk f hvalid
  have hbound : chromaticNumberNat G ≤ Fintype.card W :=
    chromaticNumberNat_le_iff_colorable.mpr d.colorable
  have hnotSurj : ¬ Function.Surjective (Subtype.val : W → Fin (chromaticNumberNat G)) := by
    intro h
    obtain ⟨j, hj⟩ := h b
    exact j.property hj
  have hless := Fintype.card_lt_of_injective_not_surjective
    (Subtype.val : W → Fin (chromaticNumberNat G)) Subtype.val_injective hnotSurj
  simp only [Fintype.card_fin] at hless
  have hless' : Fintype.card W < chromaticNumberNat G := by
    convert hless using 1
  exact not_lt_of_ge hbound hless' 

end HadwigerConstant.CriticalConnectivity
