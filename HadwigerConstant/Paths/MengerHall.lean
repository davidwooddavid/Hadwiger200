import HadwigerConstant.Paths.Menger
import Mathlib.Combinatorics.Hall.Finite

/-!
# The finite Hall certificate for vertex Menger

We use left vertices V⊕Fin j and right vertices V⊕B. Original vertices
may match their own copy, a neighbour's copy, or their own sink copy.
Each extra source may match an A vertex. A Hall deficiency yields an
actual vertex separator, so the deletion hypothesis proves Hall's condition.

The remaining step, extraction of disjoint paths from this injection, is
not assumed or asserted as a theorem in this module.
-/

set_option autoImplicit false

namespace HadwigerConstant.Paths.Menger.Hall

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

section
variable (G) (A B : Finset V) (j : ℕ)

/-- The identity edges represent unused vertices, not loops of the input graph. -/
def Allowed : (V ⊕ Fin j) → (V ⊕ ↥B) → Prop
  | .inl v, .inl w => v = w ∨ G.Adj v w
  | .inl v, .inr b => v = b.val
  | .inr _, .inl w => w ∈ A
  | .inr _, .inr _ => False

noncomputable def targets (x : V ⊕ Fin j) : Finset (V ⊕ ↥B) := by
  classical
  exact Finset.univ.filter (Allowed G A B j x)

omit [DecidableEq V] in
@[simp] theorem mem_targets (x : V ⊕ Fin j) (y : V ⊕ ↥B) :
    y ∈ targets G A B j x ↔ Allowed G A B j x y := by
  classical
  simp [targets]

noncomputable def image (U : Finset (V ⊕ Fin j)) : Finset (V ⊕ ↥B) := by
  classical
  exact U.biUnion (targets G A B j)

/-- The first part is an outgoing boundary. The second part consists of sink vertices. -/
noncomputable def cut (U : Finset (V ⊕ Fin j)) : Finset V := by
  classical
  exact ((image G A B j U).toLeft \ U.toLeft) ∪
    (image G A B j U).toRight.image Subtype.val

end

variable {A B : Finset V} {j : ℕ}

theorem original_subset_image (U : Finset (V ⊕ Fin j)) :
    U.toLeft ⊆ (image G A B j U).toLeft := by
  classical
  intro v hv
  apply Finset.mem_toLeft.mpr
  apply Finset.mem_biUnion.mpr
  exact ⟨.inl v, Finset.mem_toLeft.mp hv, by simp [Allowed]⟩

theorem neighbour_mem_image (U : Finset (V ⊕ Fin j)) {v w : V}
    (hv : v ∈ U.toLeft) (hvw : G.Adj v w) :
    w ∈ (image G A B j U).toLeft := by
  classical
  apply Finset.mem_toLeft.mpr
  apply Finset.mem_biUnion.mpr
  exact ⟨.inl v, Finset.mem_toLeft.mp hv, by simp [Allowed, hvw]⟩

theorem source_mem_image (U : Finset (V ⊕ Fin j))
    (hsource : U.toRight.Nonempty) {a : V} (ha : a ∈ A) :
    a ∈ (image G A B j U).toLeft := by
  classical
  obtain ⟨i, hi⟩ := hsource
  apply Finset.mem_toLeft.mpr
  apply Finset.mem_biUnion.mpr
  exact ⟨.inr i, Finset.mem_toRight.mp hi, by simpa [Allowed] using ha⟩

theorem sink_mem_image (U : Finset (V ⊕ Fin j)) {b : V}
    (hb : b ∈ U.toLeft) (hbB : b ∈ B) :
    b ∈ (image G A B j U).toRight.image Subtype.val := by
  classical
  refine Finset.mem_image.mpr ⟨⟨b, hbB⟩, ?_, rfl⟩
  apply Finset.mem_toRight.mpr
  apply Finset.mem_biUnion.mpr
  exact ⟨.inl b, Finset.mem_toLeft.mp hb, by simp [Allowed]⟩

theorem sink_image_subset_original (U : Finset (V ⊕ Fin j)) :
    (image G A B j U).toRight.image Subtype.val ⊆ U.toLeft := by
  classical
  intro v hv
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x, hx, hb⟩ := Finset.mem_biUnion.mp (Finset.mem_toRight.mp hb)
  cases x with
  | inl w =>
      have he : w = b.val := by simpa [Allowed] using hb
      simpa [he] using Finset.mem_toLeft.mpr hx
  | inr i => simp [Allowed] at hb

/-- Exact cardinal identity between the Hall neighbourhood and its associated separator. -/
theorem cut_card_identity (U : Finset (V ⊕ Fin j)) :
    U.toLeft.card + (cut G A B j U).card = (image G A B j U).card := by
  classical
  have hsub := original_subset_image (G := G) (A := A) (B := B) U
  have hsink := sink_image_subset_original (G := G) (A := A) (B := B) U
  have hd : Disjoint ((image G A B j U).toLeft \ U.toLeft)
      ((image G A B j U).toRight.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro v hv hk
    exact (Finset.mem_sdiff.mp hv).2 (hsink hk)
  have hc := Finset.card_le_card hsub
  have hsum := (image G A B j U).card_toLeft_add_card_toRight
  unfold cut
  rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff_of_subset hsub,
    Finset.card_image_of_injective _ Subtype.val_injective]
  omega

omit [Fintype V] [DecidableEq V] in
/-- A walk avoiding the outgoing boundary of X stays in X. -/
theorem walk_stays_in {X Z : Finset V}
    (hclosed : ∀ v ∈ X, ∀ w, G.Adj v w → w ∉ Z → w ∈ X)
    {a b : V} (p : G.Walk a b) (ha : a ∈ X)
    (havoid : ∀ x ∈ p.support, x ∉ Z) : b ∈ X := by
  induction p with
  | nil => exact ha
  | @cons a w b haw p ih =>
      apply ih
      · exact hclosed a ha w haw (havoid w (by simp))
      · intro x hx
        exact havoid x (by simp [hx])

/-- With at least one extra source, the Hall boundary really separates A from B. -/
theorem cut_separates (U : Finset (V ⊕ Fin j)) (hsource : U.toRight.Nonempty) :
    Separates G (A : Set V) (B : Set V) (cut G A B j U) := by
  classical
  intro p hp
  by_contra hhit
  push Not at hhit
  have hclosed : ∀ v ∈ U.toLeft, ∀ w, G.Adj v w → w ∉ cut G A B j U → w ∈ U.toLeft := by
    intro v hv w hvw hw
    by_contra hwX
    apply hw
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
      ⟨neighbour_mem_image U hv hvw, hwX⟩)
  have ha : p.start ∈ U.toLeft := by
    have haN := source_mem_image (G := G) (B := B) U hsource hp.1
    by_contra haX
    exact hhit p.start p.start_mem (Finset.mem_union_left _
      (Finset.mem_sdiff.mpr ⟨haN, haX⟩))
  have hb : p.finish ∈ U.toLeft :=
    walk_stays_in hclosed p.walk ha (fun x hx => hhit x hx)
  exact hhit p.finish p.finish_mem (Finset.mem_union_right _
    (sink_mem_image U hb hp.2.1))

/-- The actual vertex-deletion hypothesis proves every finite Hall inequality. -/
theorem hall_condition (h : NoSmallSeparator G (A : Set V) (B : Set V) j)
    (U : Finset (V ⊕ Fin j)) : U.card ≤ (image G A B j U).card := by
  classical
  have hsum := U.card_toLeft_add_card_toRight
  have hI : U.toRight.card ≤ j := by
    simpa using Finset.card_le_univ U.toRight
  by_cases hsource : U.toRight.Nonempty
  · have hsep := cut_separates (G := G) (A := A) (B := B) U hsource
    have hjcut : j ≤ (cut G A B j U).card := by
      by_contra hsmall
      obtain ⟨p, hp, havoid⟩ := h (cut G A B j U) (Nat.lt_of_not_ge hsmall)
      obtain ⟨v, hv, hvcut⟩ := hsep p hp
      exact havoid v hv hvcut
    have hc := cut_card_identity (G := G) (A := A) (B := B) U
    omega
  · have hempty : U.toRight = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsource
    have hc := Finset.card_le_card (original_subset_image (G := G) (A := A) (B := B) U)
    have hle := (image G A B j U).card_toLeft_le
    simp only [hempty, Finset.card_empty] at hsum
    omega

/-- A proved finite Hall application. Disjoint-path extraction remains a separate obligation. -/
theorem exists_hall_injection (h : NoSmallSeparator G (A : Set V) (B : Set V) j) :
    ∃ f : (V ⊕ Fin j) → (V ⊕ ↥B), Function.Injective f ∧
      ∀ x, Allowed G A B j x (f x) := by
  classical
  obtain ⟨f, hfinj, hf⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (targets G A B j)).mp
      (hall_condition h)
  exact ⟨f, hfinj, fun x => (mem_targets G A B j x (f x)).mp (hf x)⟩

assert_no_sorry cut_separates
assert_no_sorry exists_hall_injection
#print axioms exists_hall_injection

end HadwigerConstant.Paths.Menger.Hall
