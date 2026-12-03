import HadwigerConstant.Graph.Massed
import HadwigerConstant.Graph.SeparationInduce
import HadwigerConstant.Graph.InducedIncidentEdges

/-!
# Inclusion-minimal violating far sides are massed

Section4 repeatedly chooses a separation violating the second mass
condition with an inclusion-minimal far side. Minimal cardinality suffices
and is stronger. The inner separation is lifted with the exact boundary
and incident-count equalities, so it would give a smaller violation.
-/

set_option autoImplicit false
namespace HadwigerConstant.Graph

open scoped Classical
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A literal violation of the rooted second mass condition. -/
def ViolatesMass (G : SimpleGraph V) (roots : Finset V) (mass : ℝ)
    (T : Separation G) : Prop :=
  T.Nontrivial ∧ roots ⊆ T.left ∧ T.order < roots.card ∧
    mass * (T.right \ T.left).card < (rho G (T.right \ T.left) : ℝ)

/-- The least far-side cardinality supplies the inclusion-minimal choice
used throughout the massed-counterexample argument. -/
theorem exists_minimal_mass_violation (roots : Finset V) (mass : ℝ)
    (hex : ∃ T : Separation G, ViolatesMass G roots mass T) :
    ∃ T : Separation G, ViolatesMass G roots mass T ∧
      ∀ U : Separation G, ViolatesMass G roots mass U → T.right.card ≤ U.right.card := by
  have h : ∃ n, ∃ T : Separation G, ViolatesMass G roots mass T ∧ T.right.card = n := by
    obtain ⟨T, hT⟩ := hex
    exact ⟨T.right.card, T, hT, rfl⟩
  obtain ⟨T, hT, heq⟩ := Nat.find_spec h
  exact ⟨T, hT, fun U hU => heq ▸ Nat.find_min' h ⟨U, hU, rfl⟩⟩

lemma Separation.boundary_subtype_card (T : Separation G) :
    (T.separator.subtype (fun v => v ∈ (T.right : Set V))).card = T.order := by
  rw [Finset.card_subtype]
  change (T.separator.filter (fun v => v ∈ (T.right : Set V))).card = T.separator.card
  apply congrArg Finset.card
  exact Finset.filter_eq_self.mpr (fun _ h => (Finset.mem_inter.mp h).2)

lemma Separation.compl_boundary_subtype (T : Separation G) :
    (T.separator.subtype (fun v => v ∈ (T.right : Set V)))ᶜ =
      (T.right \ T.left).subtype (fun v => v ∈ (T.right : Set V)) := by
  ext v
  simp only [Finset.mem_compl, Finset.mem_subtype, Separation.separator,
    Finset.mem_inter, Finset.mem_sdiff]
  have hv := v.property
  tauto

/-- Every inclusion-minimal violation produces an actual massed induced
pair rooted at its separator, as asserted at each extraction in Section4. -/
theorem massed_of_minimal_violation (roots : Finset V) (mass : ℝ)
    (T : Separation G) (hT : ViolatesMass G roots mass T)
    (hmin : ∀ U : Separation G, ViolatesMass G roots mass U → T.right.card ≤ U.right.card) :
    Massed (G.induce (T.right : Set V))
      (T.separator.subtype (fun v => v ∈ (T.right : Set V))) mass := by
  let B : Set V := T.right
  let boundary : Finset B := T.separator.subtype (fun v => v ∈ B)
  have hcardfar : ((T.right \ T.left).subtype (fun v => v ∈ B)).card =
      (T.right \ T.left).card := by
    rw [Finset.card_subtype]
    apply congrArg Finset.card
    exact Finset.filter_eq_self.mpr (fun _ h => (Finset.mem_sdiff.mp h).1)
  constructor
  · rw [T.compl_boundary_subtype, T.rho_induced_far, hcardfar]
    exact hT.2.2.2
  · intro U hU hroots horder
    by_contra hbound
    have hviol : mass * (U.right \ U.left).card <
        (rho (G.induce (T.right : Set V)) (U.right \ U.left) : ℝ) := lt_of_not_ge hbound
    have hsep : T.separator ⊆ U.left.image Subtype.val := by
      intro v hv
      let v' : B := ⟨v, (Finset.mem_inter.mp hv).2⟩
      exact Finset.mem_image.mpr ⟨v', hroots (Finset.mem_subtype.mpr hv), rfl⟩
    let L := T.liftRight U hsep
    have hL : ViolatesMass G roots mass L := by
      refine ⟨T.liftRight_nontrivial U hsep hU, ?_, ?_, ?_⟩
      · intro v hv
        exact Finset.mem_union_left _ (hT.2.1 hv)
      · rw [T.liftRight_order U hsep]
        have hboundary : U.order < T.order := by
          simpa only [T.boundary_subtype_card] using horder
        exact hboundary.trans hT.2.2.1
      · have hclosed : ∀ x ∈ U.right \ U.left, ∀ v, G.Adj x.val v → v ∈ B := by
          intro x hx v hxv
          apply T.neighbour_mem_right _ _ hxv
          refine Finset.mem_sdiff.mpr ⟨x.property, ?_⟩
          intro hxleft
          have hxb : x ∈ boundary := Finset.mem_subtype.mpr
            (Finset.mem_inter.mpr ⟨hxleft, x.property⟩)
          exact (Finset.mem_sdiff.mp hx).2 (hroots hxb)
        have heq := rho_induce_closed G (B := B) (U.right \ U.left) hclosed
        have hcard : ((U.right \ U.left).image Subtype.val).card = (U.right \ U.left).card :=
          Finset.card_image_of_injective _ Subtype.val_injective
        change mass * (L.right \ L.left).card < (rho G (L.right \ L.left) : ℝ)
        rw [T.liftRight_far U hsep, hcard, ← heq]
        exact hviol
    have hle := hmin L hL
    have hlt := T.liftRight_right_card_lt U hsep hU
    exact not_lt_of_ge hle hlt

end HadwigerConstant.Graph
