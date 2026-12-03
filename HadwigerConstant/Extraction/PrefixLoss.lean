import HadwigerConstant.Extraction.SmallOrder
import HadwigerConstant.Graph.CliqueSubgraph

/-!
# Actual lost colours from a coloured prefix

Paper7.4 counts the colours in an outside list that are used on its
prefix neighbours. These finite sets count colours once even when
several neighbours receive the same colour. Reserved prefix colours
therefore lose at most the reserved colours in that outside list.
-/

set_option autoImplicit false
namespace HadwigerConstant.Extraction

open Graph
open scoped Classical
universe u v
variable {V : Type u} {Color : Type v} [DecidableEq V] [DecidableEq Color]
  (G : SimpleGraph V)

/-- The prefix neighbours, with their original induced-graph vertex names. -/
noncomputable def prefixNeighbourIndices (D : Finset V) (v : V) : Finset D :=
  D.attach.filter (fun x => G.Adj v x.val)

/-- The exact list colours lost at an outside vertex after a prefix colouring. -/
noncomputable def lostColours (D : Finset V) (L : V → Finset Color)
    (f : D → Color) (v : V) : Finset Color :=
  L v ∩ (prefixNeighbourIndices G D v).image f

/-- The induced prefix-neighbour indices count exactly the original neighbours. -/
theorem prefixNeighbourIndices_card (D : Finset V) (v : V) :
    (prefixNeighbourIndices G D v).card = (D.filter (fun x => G.Adj v x)).card := by
  classical
  have himage : (prefixNeighbourIndices G D v).image Subtype.val =
      D.filter (fun x => G.Adj v x) := by
    ext x
    simp only [Finset.mem_image, prefixNeighbourIndices, Finset.mem_filter, Finset.mem_attach,
      true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hxy⟩
      exact ⟨⟨x, hx⟩, hxy, rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himage]

/-- Every lost colour has a prefix neighbour that uses it. -/
theorem lostColours_card_le_neighbours (D : Finset V) (L : V → Finset Color)
    (f : D → Color) (v : V) :
    (lostColours G D L f v).card ≤ (D.filter (fun x => G.Adj v x)).card := by
  have h := (Finset.card_le_card (Finset.inter_subset_right :
    lostColours G D L f v ⊆ (prefixNeighbourIndices G D v).image f)).trans Finset.card_image_le
  exact h.trans_eq (prefixNeighbourIndices_card G D v)

/-- The universal j-colour loss bound used for the greedy prefix case. -/
theorem lostColours_card_le_prefix (D : Finset V) (L : V → Finset Color)
    (f : D → Color) (v : V) : (lostColours G D L f v).card ≤ D.card :=
  (lostColours_card_le_neighbours G D L f v).trans (Finset.card_filter_le _ _)

omit [DecidableEq V] in
/-- A reservation controls all losses in an outside list, including
repeated neighbour colours and colours outside that list. -/
theorem lostColours_card_le_reserved (D : Finset V) (L : V → Finset Color)
    (f : D → Color) (R : Finset Color) (hR : ∀ x : D, f x ∈ R) (v : V) :
    (lostColours G D L f v).card ≤ (L v ∩ R).card := by
  apply Finset.card_le_card
  intro c hc
  obtain ⟨hcL, hcN⟩ := Finset.mem_inter.mp hc
  obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp hcN
  exact Finset.mem_inter.mpr ⟨hcL, hxc ▸ hR x⟩

omit [DecidableEq V] in
/-- Lists large enough for a distinct-representative colouring give the
greedy-case prefix colouring in7.4, after forbidden colours are removed. -/
theorem prefix_coloring_greedy (D : Finset V) (L B : V → Finset Color) (U k : ℕ)
    (hL : ∀ x ∈ D, (L x).card = U) (hB : ∀ x ∈ D, (B x).card < k)
    (hsize : k + D.card ≤ U) :
    ∃ c : (G.induce (D : Set V)).Coloring Color,
      ∀ x : D, c x ∈ L x.val ∧ c x ∉ B x.val := by
  have hcard : ∀ x : D, Nat.card D ≤ (L x.val \ B x.val).card := by
    intro x
    have hl := hL x.val x.property
    have hb := hB x.val x.property
    have hd := Finset.le_card_sdiff (B x.val) (L x.val)
    have hD : Nat.card D = D.card := by simp [Nat.card_eq_fintype_card]
    omega
  obtain ⟨c, hc⟩ := (choosable_card (G.induce (D : Set V))).listColorable
    (fun x => L x.val \ B x.val) hcard
  exact ⟨c, fun x => Finset.mem_sdiff.mp (hc x)⟩

/-- The small-order lemma supplies a prefix colouring from the actual
reserved retained lists. The original forbidden colours remain excluded. -/
theorem prefix_coloring_reserved (D : Finset V) (L B : V → Finset Color)
    (retained : D → Finset Color) (h : ℕ) (hh : 2 ≤ h) (hno : ¬ HasCliqueMinor G h)
    (hsub : ∀ x : D, retained x ⊆ L x.val \ B x.val)
    (hsize : ∀ x : D, (D.card + h - 1) / 2 ≤ (retained x).card) :
    ∃ c : (G.induce (D : Set V)).Coloring Color,
      (∀ x : D, c x ∈ retained x) ∧ ∀ x : D, c x ∈ L x.val ∧ c x ∉ B x.val := by
  have hfree : (G.induce (D : Set V)).CliqueFree h :=
    cliqueFree_of_noCliqueMinor (noCliqueMinor_induce G (D : Set V) hno)
  have hchoose := choosable_of_cliqueFree (G.induce (D : Set V)) h hh hfree
  have hbound : ∀ x : D, (Fintype.card D + h - 1) / 2 ≤ (retained x).card := by
    simpa only [Fintype.card_coe] using hsize
  obtain ⟨c, hc⟩ := hchoose.listColorable retained hbound
  exact ⟨c, hc, fun x => Finset.mem_sdiff.mp (hsub x (hc x))⟩

end HadwigerConstant.Extraction
