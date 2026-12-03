import HadwigerConstant.Paths.MinCostAssignment

/-!
# Directed Hall cuts with prescribed source choices

This finite Hall construction allows a separate permitted start set for
every source. It is the assignment form of the fixed-Z supplies and the
a freely chosen C starts in paper `path:relative-augmentation`.
The graph-specific cut inequality remains an explicit input here.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.RelativeAssignment

open MinCost
open scoped Classical

universe u v
variable {V : Type u} {I : Type v} [Fintype V]

def Allowed (transition : V → V → Prop) (starts : I → Set V) (T : Finset V) :
    (V ⊕ I) → (V ⊕ ↥T) → Prop
  | .inl x, .inl y => x = y ∨ transition x y
  | .inl x, .inr t => x = t.val
  | .inr i, .inl y => y ∈ starts i
  | .inr _, .inr _ => False

noncomputable def targets (transition : V → V → Prop) (starts : I → Set V) (T : Finset V)
    (x : V ⊕ I) : Finset (V ⊕ ↥T) := Finset.univ.filter (Allowed transition starts T x)

noncomputable def image (transition : V → V → Prop) (starts : I → Set V) (T : Finset V)
    (U : Finset (V ⊕ I)) : Finset (V ⊕ ↥T) := U.biUnion (targets transition starts T)

noncomputable def cut (transition : V → V → Prop) (starts : I → Set V) (T : Finset V)
    (U : Finset (V ⊕ I)) : Finset V :=
  ((image transition starts T U).toLeft \ U.toLeft) ∪
    (image transition starts T U).toRight.image Subtype.val

variable {transition : V → V → Prop} {starts : I → Set V} {T : Finset V}

theorem original_subset_image (U : Finset (V ⊕ I)) :
    U.toLeft ⊆ (image transition starts T U).toLeft := by
  intro x hx
  exact Finset.mem_toLeft.mpr (Finset.mem_biUnion.mpr
    ⟨.inl x, Finset.mem_toLeft.mp hx, by simp [targets, Allowed]⟩)

theorem transition_mem_image (U : Finset (V ⊕ I)) {x y : V}
    (hx : x ∈ U.toLeft) (hxy : transition x y) :
    y ∈ (image transition starts T U).toLeft := by
  exact Finset.mem_toLeft.mpr (Finset.mem_biUnion.mpr
    ⟨.inl x, Finset.mem_toLeft.mp hx, by simp [targets, Allowed, hxy]⟩)

theorem source_mem_image (U : Finset (V ⊕ I)) {i : I} (hi : i ∈ U.toRight)
    {x : V} (hx : x ∈ starts i) : x ∈ (image transition starts T U).toLeft := by
  exact Finset.mem_toLeft.mpr (Finset.mem_biUnion.mpr
    ⟨.inr i, Finset.mem_toRight.mp hi, by simp [targets, Allowed, hx]⟩)

theorem sink_mem_image (U : Finset (V ⊕ I)) {t : V} (ht : t ∈ U.toLeft) (htT : t ∈ T) :
    t ∈ (image transition starts T U).toRight.image Subtype.val := by
  refine Finset.mem_image.mpr ⟨⟨t, htT⟩, ?_, rfl⟩
  exact Finset.mem_toRight.mpr (Finset.mem_biUnion.mpr
    ⟨.inl t, Finset.mem_toLeft.mp ht, by simp [targets, Allowed]⟩)

theorem sink_image_subset (U : Finset (V ⊕ I)) :
    (image transition starts T U).toRight.image Subtype.val ⊆ U.toLeft := by
  intro t ht
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x, hx, hb⟩ := Finset.mem_biUnion.mp (Finset.mem_toRight.mp hb)
  cases x with
  | inl v =>
      have heq : v = b.val := by simpa [targets, Allowed] using hb
      simpa [heq] using Finset.mem_toLeft.mpr hx
  | inr i => simp [targets, Allowed] at hb

/-- The finite Hall deficit is exactly the capacity of the associated vertex cut. -/
theorem cut_card_identity (U : Finset (V ⊕ I)) :
    U.toLeft.card + (cut transition starts T U).card = (image transition starts T U).card := by
  have hs := original_subset_image (transition := transition) (starts := starts) (T := T) U
  have ht := sink_image_subset (transition := transition) (starts := starts) (T := T) U
  have hd : Disjoint ((image transition starts T U).toLeft \ U.toLeft)
      ((image transition starts T U).toRight.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (ht hy)
  have hc := Finset.card_le_card hs
  have hsum := (image transition starts T U).card_toLeft_add_card_toRight
  rw [cut, Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hs,
    Finset.card_image_of_injective _ Subtype.val_injective]
  omega

theorem cut_source_closed (U : Finset (V ⊕ I)) :
    ∀ i ∈ U.toRight, ∀ x ∈ starts i, x ∉ cut transition starts T U → x ∈ U.toLeft := by
  intro i hi x hx hnot
  by_contra hxX
  exact hnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨source_mem_image U hi hx, hxX⟩))

theorem cut_transition_closed (U : Finset (V ⊕ I)) :
    ∀ x ∈ U.toLeft, ∀ y, transition x y → y ∉ cut transition starts T U → y ∈ U.toLeft := by
  intro x hx y hxy hnot
  by_contra hyX
  exact hnot (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
    ⟨transition_mem_image U hx hxy, hyX⟩))

theorem cut_target_closed (U : Finset (V ⊕ I)) :
    ∀ t ∈ T, t ∈ U.toLeft → t ∈ cut transition starts T U := by
  intro t ht htX
  exact Finset.mem_union_right _ (sink_mem_image U htX ht)

variable [Fintype I]

/-- A genuine directed-cut bound proves existence of the source-constrained assignment. -/
theorem exists_assignment_of_cut_bound
    (hcut : ∀ (X D : Finset V) (J : Finset I),
      (∀ i ∈ J, ∀ x ∈ starts i, x ∉ D → x ∈ X) →
      (∀ x ∈ X, ∀ y, transition x y → y ∉ D → y ∈ X) →
      (∀ t ∈ T, t ∈ X → t ∈ D) → J.card ≤ D.card) :
    Nonempty (Assignment (Allowed transition starts T)) := by
  have hhall : ∀ U : Finset (V ⊕ I), U.card ≤ (U.biUnion (targets transition starts T)).card := by
    intro U
    have hc := hcut U.toLeft (cut transition starts T U) U.toRight
      (cut_source_closed U) (cut_transition_closed U) (cut_target_closed U)
    have hsum := U.card_toLeft_add_card_toRight
    have hcard := cut_card_identity (transition := transition) (starts := starts) (T := T) U
    change U.card ≤ (image transition starts T U).card
    omega
  obtain ⟨f, hf, hall⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (targets transition starts T)).mp hhall
  exact ⟨⟨f, hf, fun x => (Finset.mem_filter.mp (hall x)).2⟩⟩

assert_no_sorry exists_assignment_of_cut_bound
#print axioms exists_assignment_of_cut_bound

end HadwigerConstant.Paths.RelativeAssignment
