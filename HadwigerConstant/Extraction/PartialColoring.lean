import HadwigerConstant.Graph.Elementary
import Mathlib

/-!
# Precolouring extensions in the extraction template

These elementary constructions implement the greedy precolouring steps
of paper Lemma `del:template` (7.1). The vertex domain and palette stay
fixed while a finite set of coloured vertices grows.
-/

set_option autoImplicit false

namespace HadwigerConstant.Extraction

open Graph

universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  {G : SimpleGraph V} {L : V → Finset Color}

/-- Proper list precolouring on exactly the finite set used by the
template Lemma7.1. Values outside the set are irrelevant. -/
def IsPartialColoring (G : SimpleGraph V) (L : V → Finset Color)
    (A : Finset V) (f : V → Color) : Prop :=
  (∀ x ∈ A, f x ∈ L x) ∧
    ∀ x ∈ A, ∀ y ∈ A, G.Adj x y → f x ≠ f y

omit [DecidableEq V] [DecidableEq Color] in
/-- Restrict a list precolouring to fewer of its vertices. -/
theorem IsPartialColoring.restrict {A B : Finset V} {f : V → Color}
    (h : IsPartialColoring G L B f) (hAB : A ⊆ B) : IsPartialColoring G L A f :=
  ⟨fun x hx => h.1 x (hAB hx), fun x hx y hy => h.2 x (hAB hx) y (hAB hy)⟩

/-- One greedy precolouring step from Lemma7.1. The new colour avoids
all previously used colours, which suffices for properness. -/
theorem partial_insert {A : Finset V} {f : V → Color}
    (h : IsPartialColoring G L A f) (x : V) (hx : x ∉ A)
    (c : Color) (hcL : c ∈ L x) (hcA : c ∉ A.image f) :
    IsPartialColoring G L (insert x A) (Function.update f x c) ∧
      ∀ y ∈ A, Function.update f x c y = f y := by
  classical
  have hold (y : V) (hy : y ∈ A) : y ≠ x := by intro hyx; subst y; exact hx hy
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simpa using hcL
    · simpa [hold y hy] using h.1 y hy
  · intro y hy z hz hyz heq
    by_cases hyx : y = x
    · subst y
      by_cases hzx : z = x
      · subst z
        exact hyz.ne rfl
      · apply hcA
        refine Finset.mem_image.mpr ⟨z, ?_, ?_⟩
        · simpa [hzx] using hz
        · simpa [hzx] using heq.symm
    · by_cases hzx : z = x
      · subst z
        apply hcA
        refine Finset.mem_image.mpr ⟨y, ?_, ?_⟩
        · simpa [hyx] using hy
        · simpa [hyx] using heq
      · have hyA : y ∈ A := by simpa [hyx] using hy
        have hzA : z ∈ A := by simpa [hzx] using hz
        apply h.2 y hyA z hzA hyz
        simpa [hyx, hzx] using heq
  · intro y hy
    simp [hold y hy]

/-- The colour choice in a greedy template step, with finite forbidden
colours in addition to the already coloured vertices. -/
theorem extend_one {A : Finset V} {f : V → Color}
    (h : IsPartialColoring G L A f) (B : V → Finset Color) (x : V) (hx : x ∉ A)
    (hsize : (B x).card + A.card < (L x).card) :
    ∃ g : V → Color, IsPartialColoring G L (insert x A) g ∧
      (∀ y ∈ A, g y = f y) ∧ g x ∉ B x := by
  have hforbidden : (B x ∪ A.image f).card < (L x).card := by
    have hu := Finset.card_union_le (B x) (A.image f)
    have hi : (A.image f).card ≤ A.card := Finset.card_image_le
    omega
  obtain ⟨c, hcL, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hforbidden
  have hcB : c ∉ B x := fun h => hc (Finset.mem_union_left _ h)
  have hcA : c ∉ A.image f := fun h => hc (Finset.mem_union_right _ h)
  obtain ⟨hnew, hold⟩ := partial_insert h x hx c hcL hcA
  exact ⟨Function.update f x c, hnew, hold, by simpa using hcB⟩

/-- Greedily colour a finite prefix (or the heavy-forbidden vertices)
as in Lemma7.1. The inequality bounds every stage before its new vertex
is coloured. Existing precolours and all forbidden sets are respected. -/
theorem greedy_extension (A P : Finset V) (hAP : Disjoint A P) (f : V → Color)
    (h : IsPartialColoring G L A f) (B : V → Finset Color)
    (hsize : ∀ x ∈ P, (B x).card + A.card + P.card ≤ (L x).card) :
    ∃ g : V → Color, IsPartialColoring G L (A ∪ P) g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ P, g x ∉ B x := by
  classical
  revert hAP hsize
  induction P using Finset.induction_on with
  | empty => intro _ _; exact ⟨f, by simpa using h, by simp, by simp⟩
  | @insert x P hxP ih =>
      intro hAP hsize
      have hAPold : Disjoint A P := hAP.mono_right (Finset.subset_insert _ _)
      have hsold : ∀ y ∈ P, (B y).card + A.card + P.card ≤ (L y).card := by
        intro y hy
        have hs := hsize y (Finset.mem_insert_of_mem hy)
        rw [Finset.card_insert_of_notMem hxP] at hs
        omega
      obtain ⟨g, hg, hgf, hgB⟩ := ih hAPold hsold
      have hxA : x ∉ A := fun hxA => Finset.disjoint_left.mp hAP hxA (Finset.mem_insert_self _ _)
      have hxU : x ∉ A ∪ P := by simp [hxA, hxP]
      have hstep : (B x).card + (A ∪ P).card < (L x).card := by
        have hs := hsize x (Finset.mem_insert_self _ _)
        rw [Finset.card_insert_of_notMem hxP] at hs
        rw [Finset.card_union_of_disjoint hAPold]
        omega
      obtain ⟨g', hg', hgg, hg'B⟩ := extend_one hg B x hxU hstep
      refine ⟨g', ?_, ?_, ?_⟩
      · simpa [Finset.union_insert] using hg'
      · intro y hy
        exact (hgg y (Finset.mem_union_left _ hy)).trans (hgf y hy)
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hg'B
        · rw [hgg y (Finset.mem_union_right _ hy)]
          exact hgB y hy

/-- Colour the remaining vertices from reduced lists after a prefix
has been precoloured, as in the connected case of Lemma7.1. The reduced
lists avoid every forbidden colour and every colour on the prefix. -/
theorem complete_of_choosable (U A : Finset V) (f : V → Color)
    (h : IsPartialColoring G L A f) (B : V → Finset Color) (m : ℕ)
    (hchoosable : Choosable (G.induce (U : Set V)) m)
    (hsize : ∀ x ∈ U \ A, m + (B x).card + A.card ≤ (L x).card) :
    ∃ g : V → Color, IsPartialColoring G L U g ∧
      (∀ x ∈ A, g x = f x) ∧ ∀ x ∈ U \ A, g x ∉ B x := by
  classical
  let W : Set ↥U := {x | x.val ∉ A}
  let residual (x : W) : Finset Color := L x.val.val \ (B x.val.val ∪ A.image f)
  have hcard (x : W) : m ≤ (residual x).card := by
    have hx : x.val.val ∈ U \ A := Finset.mem_sdiff.mpr ⟨x.val.property, x.property⟩
    have hs := hsize x.val.val hx
    have hi : (A.image f).card ≤ A.card := Finset.card_image_le
    have hu := Finset.card_union_le (B x.val.val) (A.image f)
    have hbound : m + (B x.val.val ∪ A.image f).card ≤ (L x.val.val).card := by omega
    exact (Nat.le_sub_of_add_le hbound).trans (Finset.le_card_sdiff _ _)
  obtain ⟨c, hc⟩ := (hchoosable.induce W).listColorable residual hcard
  have hres (x : W) : c x ∈ L x.val.val ∧ c x ∉ B x.val.val ∪ A.image f :=
    Finset.mem_sdiff.mp (hc x)
  let g (x : V) : Color :=
    if hxA : x ∈ A then f x else if hxU : x ∈ U then c ⟨⟨x, hxU⟩, hxA⟩ else f x
  refine ⟨g, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hxU
    by_cases hxA : x ∈ A
    · simpa [g, hxA] using h.1 x hxA
    · simpa [g, hxA, hxU] using (hres ⟨⟨x, hxU⟩, hxA⟩).1
  · intro x hxU y hyU hxy heq
    by_cases hxA : x ∈ A
    · by_cases hyA : y ∈ A
      · apply h.2 x hxA y hyA hxy
        simpa [g, hxA, hyA] using heq
      · apply (hres ⟨⟨y, hyU⟩, hyA⟩).2
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨x, hxA, ?_⟩
        simpa [g, hxA, hyA, hyU] using heq
    · by_cases hyA : y ∈ A
      · apply (hres ⟨⟨x, hxU⟩, hxA⟩).2
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨y, hyA, ?_⟩
        simpa [g, hxA, hyA, hxU] using heq.symm
      · apply c.valid (show ((G.induce (U : Set V)).induce W).Adj
          ⟨⟨x, hxU⟩, hxA⟩ ⟨⟨y, hyU⟩, hyA⟩ from hxy)
        simpa [g, hxA, hyA, hxU, hyU] using heq
  · intro x hxA
    simp [g, hxA]
  · intro x hx
    obtain ⟨hxU, hxA⟩ := Finset.mem_sdiff.mp hx
    have hnot : c (⟨⟨x, hxU⟩, hxA⟩ : W) ∉ B x :=
      fun hb => (hres ⟨⟨x, hxU⟩, hxA⟩).2 (Finset.mem_union_left _ hb)
    simpa [g, hxA, hxU] using hnot

end HadwigerConstant.Extraction
