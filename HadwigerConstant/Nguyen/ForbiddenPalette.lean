import HadwigerConstant.Nguyen.PaletteAssignment

/-!
# The actual allowed palettes of stable parts

Nguyen Claim4.7 subtracts the union of the actual forbidden sets from a
fixed free palette. Cardinalities of these unions are bounded by the sum
of the forbidden-set sizes, with all coincidences retained correctly.
-/

namespace HadwigerConstant.Nguyen

open scoped BigOperators Classical

noncomputable section

universe u v

variable {V : Type u} [DecidableEq V]

/-- Total forbidden-set weight of an actual vertex set. -/
def forbiddenWeight (F : V → Finset ℕ) (P : Finset V) : ℕ := ∑ x ∈ P, (F x).card

/-- The actual colours forbidden somewhere in a stable part. -/
def forbiddenUnion (F : V → Finset ℕ) (P : Finset V) : Finset ℕ := P.biUnion F

/-- The actual available colours common to every vertex of one part. -/
def allowedPalette (C : Finset ℕ) (F : V → Finset ℕ) (P : Finset V) : Finset ℕ :=
  C \ forbiddenUnion F P

omit [DecidableEq V] in
/-- Every allowed part colour lies in the free palette and avoids every
actual vertex's forbidden set. -/
theorem allowedPalette_mem {C : Finset ℕ} {F : V → Finset ℕ} {P : Finset V} {c : ℕ}
    (hc : c ∈ allowedPalette C F P) : c ∈ C ∧ ∀ x ∈ P, c ∉ F x := by
  obtain ⟨hcC, hcF⟩ := Finset.mem_sdiff.mp hc
  refine ⟨hcC, ?_⟩
  intro x hx hcx
  exact hcF (Finset.mem_biUnion.mpr ⟨x, hx, hcx⟩)

omit [DecidableEq V] in
/-- The forbidden union loses no more colours than the exact total weight. -/
theorem allowed_card_add_weight_ge (C : Finset ℕ) (F : V → Finset ℕ) (P : Finset V) :
    C.card ≤ (allowedPalette C F P).card + forbiddenWeight F P := by
  have hbase : C.card ≤ (C \ forbiddenUnion F P).card + (forbiddenUnion F P).card :=
    Finset.card_le_card_sdiff_add_card
  have hweight : (forbiddenUnion F P).card ≤ forbiddenWeight F P := Finset.card_biUnion_le
  exact hbase.trans (Nat.add_le_add_left hweight _)

omit [DecidableEq V] in
/-- A part whose forbidden weight is smaller than the free palette has an
actual available colour, even if many vertices share forbidden colours. -/
theorem allowedPalette_nonempty (C : Finset ℕ) (F : V → Finset ℕ) (P : Finset V)
    (hweight : forbiddenWeight F P < C.card) : (allowedPalette C F P).Nonempty := by
  apply Finset.card_pos.mp
  have h := allowed_card_add_weight_ge C F P
  omega

omit [DecidableEq V] in
/-- The inclusive landmark-block weight bound forces a shared available
colour through the exact union-cardinality estimates. -/
theorem sum_allowed_card_gt {I : Type v} [Fintype I]
    (C : Finset ℕ) (F : V → Finset ℕ) (Q : I → Finset V) (k : ℕ)
    (hI : 1 ≤ Fintype.card I) (hkC : k ≤ C.card)
    (hweight : (∑ i : I, forbiddenWeight F (Q i)) < (Fintype.card I - 1) * k) :
    C.card < ∑ i : I, (allowedPalette C F (Q i)).card := by
  have hsum := Finset.sum_le_sum (fun (i : I) (_ : i ∈ Finset.univ) => allowed_card_add_weight_ge C F (Q i))
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hscale := Nat.mul_le_mul_left (Fintype.card I - 1) hkC
  have hcount : Fintype.card I = (Fintype.card I - 1) + 1 := by omega
  nlinarith

omit [DecidableEq V] in
/-- The weighted block step of Nguyen Claim4.7 produces actual safe colours
on every part and an omitted part whose removal saves the required two. -/
theorem colour_weighted_block_except_one {I : Type v} [Fintype I] [DecidableEq I]
    (C : Finset ℕ) (F : V → Finset ℕ) (Q : I → Finset V) (k : ℕ)
    (hI : 3 ≤ Fintype.card I) (hkC : k ≤ C.card)
    (hparts : ∀ i, forbiddenWeight F (Q i) < k)
    (hweight : (∑ i : I, forbiddenWeight F (Q i)) < (Fintype.card I - 1) * k) :
    ∃ omitted : I, ∃ f : I → ℕ,
      (∀ i, f i ∈ C ∧ ∀ x ∈ Q i, f i ∉ F x) ∧
      ((Finset.univ.erase omitted).image f).card ≤ Fintype.card I - 2 := by
  let L := fun i => allowedPalette C F (Q i)
  have hLC (i : I) : L i ⊆ C := Finset.sdiff_subset
  have hL (i : I) : (L i).Nonempty := allowedPalette_nonempty C F (Q i) ((hparts i).trans_le hkC)
  have hsum : C.card < ∑ i : I, (L i).card := sum_allowed_card_gt C F Q k (by omega) hkC hweight
  obtain ⟨omitted, f, hf, hcard⟩ := colour_block_except_one C L hLC hL hI hsum
  exact ⟨omitted, f, fun i => allowedPalette_mem (hf i), hcard⟩

end

end HadwigerConstant.Nguyen
