import HadwigerConstant.Probability.BernoulliProduct
import Mathlib

/-!
# Finite colour coordinates for a reservation

The lists in paper7.4 have an arbitrary colour palette, but their
finite union supplies the actual independent reservation coordinates.
These adapters preserve each list exactly and relate reserved list
sizes to the proved Bernoulli counts.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

open HadwigerConstant.Probability
open scoped Classical
universe u v
variable {Color : Type u} [DecidableEq Color]

/-- A finite list expressed in the finite union C of all actual colours. -/
def paletteList (C S : Finset Color) : Finset C := S.subtype (fun c => c ∈ C)

/-- Expressing a list in C preserves every actual colour. -/
theorem image_paletteList (C S : Finset Color) (hSC : S ⊆ C) :
    (paletteList C S).image Subtype.val = S := by
  ext c
  simp only [paletteList, Finset.mem_image, Finset.mem_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hc
    exact ⟨⟨c, hSC hc⟩, hc, rfl⟩

/-- The number of colours in every encoded list is unchanged. -/
theorem card_paletteList (C S : Finset Color) (hSC : S ⊆ C) :
    (paletteList C S).card = S.card := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, image_paletteList C S hSC]

/-- The actual finite set of reserved colours, chosen by one joint outcome. -/
def reservedPalette (C : Finset Color) (ω : C → Bool) : Finset Color :=
  (C.attach.filter (fun c => ω c = true)).image Subtype.val

/-- Reserved encoded lists and the original reserved list intersections
are exactly the same colour set. -/
theorem reserved_list_image (C S : Finset Color) (ω : C → Bool) :
    ((paletteList C S).filter (fun c => ω c = true)).image Subtype.val =
      S ∩ reservedPalette C ω := by
  ext c
  simp only [Finset.mem_image, Finset.mem_filter, paletteList, Finset.mem_subtype,
    reservedPalette, Finset.mem_inter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨x, ⟨hx, hω⟩, rfl⟩
    exact ⟨hx, x, hω, rfl⟩
  · rintro ⟨hc, x, hω, rfl⟩
    exact ⟨x, ⟨hc, hω⟩, rfl⟩

/-- The real Bernoulli count is precisely the cardinality of the
original list's intersection with the actual reserved palette. -/
theorem selectionCount_paletteList (C S : Finset Color) (ω : C → Bool) :
    selectionCount (paletteList C S) ω = ((S ∩ reservedPalette C ω).card : ℝ) := by
  unfold selectionCount
  rw [← reserved_list_image C S ω, Finset.card_image_of_injective _ Subtype.val_injective]

/-- Retained prefix lists of exactly U-k colours can be chosen after
forbidden colours are removed, as in paper7.4. -/
theorem exists_retained_lists {V : Type v} [DecidableEq V]
    (D : Finset V) (L B : V → Finset Color) (U k : ℕ)
    (hL : ∀ x ∈ D, (L x).card = U) (hB : ∀ x ∈ D, (B x).card < k) :
    ∃ retained : V → Finset Color, ∀ x ∈ D,
      retained x ⊆ L x \ B x ∧ (retained x).card = U - k := by
  classical
  have hex : ∀ x ∈ D, ∃ R ⊆ L x \ B x, R.card = U - k := by
    intro x hx
    apply Finset.exists_subset_card_eq
    have h := Finset.le_card_sdiff (B x) (L x)
    have hl := hL x hx
    have hb := hB x hx
    omega
  let retained (x : V) := if hx : x ∈ D then (hex x hx).choose else ∅
  refine ⟨retained, ?_⟩
  intro x hx
  simpa only [retained, dif_pos hx] using (hex x hx).choose_spec

end HadwigerConstant.Extraction
